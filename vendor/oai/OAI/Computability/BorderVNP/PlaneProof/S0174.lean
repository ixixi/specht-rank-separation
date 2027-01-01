module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0165
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0046
public import OAI.Computability.BorderVNP.PlaneProof.S0054
public import OAI.Computability.BorderVNP.PlaneProof.S0136
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0101
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0102

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessor

/-! # A single signed universal program for one processor

The program begins with the raw input alone. It initializes the local memory records,
loads the fixed parameters, extracts the physical handoff fields, and runs the signed
RAM block. On a successful endpoint check it closes the same record buffer and verifies
both sorting lanes that the public metadata assigns to the processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g d : ℕ}

/-- The processor endpoint sees the initializer's record buffer through its normal RAM ports. -/
def endpoint : Endpoint.Port r k d → Layout.Port r k d
  | .site p => site p
  | .incoming => .incoming
  | .outgoing => .outgoing
  | .width => .width
  | .tag => .tag
  | .pc => .pc
  | .tmp => .tmp
  | .payload => .payload

/-- Frame scratch and RAM ports are all distinct after the processor installation. -/
theorem endpoint_injective : Function.Injective (endpoint (r := r) (k := k) (d := d)) := by
  intro i j h
  cases i with
  | site i =>
    cases j with
    | site j => exact congrArg _ (site_injective h)
    | _ =>
      cases i <;> first | contradiction | (rename_i u; cases u <;> first | contradiction |
        (rename_i v; cases v <;> contradiction))
  | _ =>
    cases j <;> first | rfl | contradiction | (rename_i i; cases i <;> first | contradiction |
      (rename_i u; cases u <;> first | contradiction | (rename_i v; cases v <;> contradiction)))

/-- The source of the incoming frame at the given role. -/
abbrev incomingSource (first : Bool) := if first then FrameSource.literal else FrameSource.previous

/-- Every phase and every branch label is independent of the word width and input length. -/
inductive Label (P : TeamOpcode.Program p r k a) (Q : Type) (m g : ℕ) where
  | initialize (q : TeamTapeInput.Entry.program.State)
  | parameters (q : (TeamPublicStartup.program (k+8)).State)
  | measure (q : (frameMarks (r := r) (k := k) (d := m*g)).State)
  | first
  | last (first : Bool)
  | incoming (first last : Bool) (q : (takeFrame (r := r) (k := k) (d := m*g) (incomingSource first)).State)
  | outgoing (q : (takeFrame (r := r) (k := k) (d := m*g) .next).State)
  | block (q : Endpoint.Label P Q m g)
  | close (sign : Option Bool) (q : RecordBuffer.close.State)
  | sort (sign : Option Bool) (q : Option TeamTapeInputRoute.Verify.processor.State)
  | reject

noncomputable instance (P : TeamOpcode.Program p r k a) [Fintype Q] : Fintype (Label P Q m g) := derive_fintype% _

/-- Enter the shared predecessor decoder even on the first site, where the decoded
frame comes from the fixed literal. -/
def beginBlock {P : TeamOpcode.Program p r k a} (last : Bool) : Label P Q m g :=
  .block (.startup last (TeamLocalClock.Startup.entry p r))

/-- After ingress the last owner begins its block directly. Other owners read the outgoing link. -/
def afterReceive {P : TeamOpcode.Program p r k a} (last : Bool) : Label P Q m g :=
  if last then beginBlock true else .outgoing (takeFrame .next).body.entry

/-- A legitimate zero-weight path still executes the physical verifier to its terminal
label. At its accepting sorter row the universal coefficient receives zero. -/
def withWeight {K S : Type} (sg : Option Bool) (C : StackCode K S) : StackCode K S :=
  fun q => match C q with
  | .halt valid => .halt (valid && sg.isSome)
  | op => op

/-- Fixed finite table of the complete local processor. Every sign is read from the
path's actual endpoint result and carried to both physical sorting lanes. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    StackCode (Layout.Port r k (m*g)) (Label P Q m g)
  | .initialize q => (TeamTapeInput.Entry.program.body.code q).rename entry
      (fun z => z.elim (.parameters (TeamPublicStartup.program (k+8)).body.entry) .initialize)
  | .parameters q => ((TeamPublicStartup.program (k+8)).body.code q).rename publicPort
      (fun z => z.elim (.measure frameMarks.body.entry) .parameters)
  | .measure q => (frameMarks.body.code q).rename id (fun z => z.elim .first .measure)
  | .first => .pop metadata (fun b => b.elim .reject .last)
  | .last first => .pop metadata (fun b => b.elim .reject (fun last =>
      .incoming first last (takeFrame (incomingSource first)).body.entry))
  | .incoming first last q => ((takeFrame (incomingSource first)).body.code q).rename id
      (fun z => z.elim (afterReceive last) (.incoming first last))
  | .outgoing q => ((takeFrame FrameSource.next).body.code q).rename id
      (fun z => z.elim (beginBlock false) .outgoing)
  | .block (.done sg) => .goto (.close sg RecordBuffer.close.body.entry)
  | .block q => (Endpoint.code P lib q).rename endpoint .block
  | .close b q => (RecordBuffer.close.body.code q).rename buffer
      (fun z => z.elim (.sort b (some TeamTapeInputRoute.Verify.processor.body.entry)) (.close b))
  | .sort b q => (withWeight b TeamTapeInputRoute.Verify.processor.body.standalone q).rename Layout.Port.route (.sort b)
  | .reject => .halt false

/-- The only successful halts lie in the final sorter. Each retains the accumulated sign. -/
def negative {P : TeamOpcode.Program p r k a} : Label P Q m g → Bool
  | .sort b _ => b.getD false
  | _ => false

/-- The raw initialization routine always executes first. -/
def start {P : TeamOpcode.Program p r k a} : Label P Q m g := .initialize TeamTapeInput.Entry.program.body.entry

/-- Signed universal tape program carried by the physical literal itself. -/
noncomputable def machine [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    UniversalMachine.Program := TeamClocked.machine input 36 (code P lib) negative start

/-- The whole processor on its own prefix is physically clocked at the paper's
universal bound, even for a malformed register frame or sorting message. -/
theorem eventually_value [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ payload : List Bool,
      let raw := UniversalMachine.programPrefix (machine P lib) ++ payload
      raw.length = n → signedCount raw.get =
        TeamStack.paths (code P lib) negative (n^36) start (StackCompiler.labeledInput input raw) :=
  TeamClocked.eventually_prefix_value input 36 (by decide) (by decide) (code P lib) negative start

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionInputParser

/-! # Parsing the signed processor words into the actual RAM initialization rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n a : ℕ} {Edge : Type}

/-- Two self-delimiting compact binary public counts, for RAM input and interior routing. -/
def cutWidth (n : ℕ) : ℕ := 4 * Nat.clog 2 (n+1) + 2

/-- The fixed part of the literal tail contains the two real cut lengths. The rest of
the literal is free to hold site descriptions and other processor-specific advice. -/
def cutTail (n size inner : ℕ) (free : Fin a → Bool) : Fin (cutWidth n+a) → Bool :=
  let bits := TeamTapeInput.parameters (TeamTapeInput.digits n size) (TeamTapeInput.digits n inner)
    ++ List.ofFn free
  fun j => bits[j.val]'(by
    simpa [bits, cutWidth, TeamTapeInput.length_parameters] using j.isLt)

/-- Enumerating the pinned literal tail restores the exact length fields and free bits. -/
theorem ofFn_cutTail (n size inner : ℕ) (free : Fin a → Bool) :
    List.ofFn (cutTail n size inner free) =
      TeamTapeInput.parameters (TeamTapeInput.digits n size) (TeamTapeInput.digits n inner)
        ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_append, TeamTapeInput.length_parameters, List.length_ofFn]; rfl
  · intros; simp [cutTail]

/-- A signed-contraction layout with the real public program and compact input
lengths installed in every processor literal. -/
def tapeWiring (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n : ℕ)
    (fit : 2*((programPrefix p).length+(cutWidth n+a))+R*link+inner ≤ n) :
    Wiring R r (cutWidth n+a) d link inner n Edge where
  program := programPrefix p
  literal u j := cutTail n (2*((programPrefix p).length+(cutWidth n+a))+R*link) inner (free u j)
  interior := interior
  fits := fit

/-- On every assignment of the actual contraction wires, the finite tape parser extracts
precisely the processor row and interior bit stream, including the full program prefix
in the RAM data, within its linear clock. -/
theorem tapeWiring_parse (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n : ℕ)
    (fit : 2*((programPrefix p).length+(cutWidth n+a))+R*link+inner ≤ n)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (ibase hbase starbase : ℕ) :
    let G := tapeWiring p free interior d link n fit
    let fields := G.processorFields u pin ext ibase hbase starbase
    let route := List.ofFn (fun i => (interior j i).elim false int)
    let pad := List.replicate (n-(2*((programPrefix p).length+(cutWidth n+a))+R*link+inner)) false
    ∃ k ≤ 46*n+19, TeamTapeInput.program.Runs k
      (TeamTapeInput.initial (List.ofFn (G.word pin ext int u j)))
      (TeamTapeInput.loaded (programPrefix p)
        (List.ofFn (free u j) ++ (fields.exterior j).flatten ++ fields.pins j ++ route ++ pad)
        (fields.row j) route) := by
  intro G fields route pad
  let width := (programPrefix p).length+(cutWidth n+a)
  have he : (fields.exterior j).flatten.length = R*link := by
    simpa only [fields,G,Wiring.pinLayout,tapeWiring,Nat.add_sub_cancel] using fields.exterior_length j
  have hp : (fields.pins j).length = width := fields.pins_length j
  have hr : route.length = inner := List.length_ofFn
  have hs : width+(fields.exterior j).flatten.length+(fields.pins j).length+route.length ≤ n := by
    rw [he,hp,hr]
    dsimp [width] at *
    omega
  have hc : (programPrefix p).length+4*Nat.clog 2 (n+1)+2+(List.ofFn (free u j)).length = width := by
    simp [width,cutWidth,Nat.add_assoc]
  obtain ⟨_,_,k,hk,run⟩ := TeamTapeInput.run_layout p n width (List.ofFn (free u j)) (fields.pins j)
    route (fields.exterior j) hc hs
  have hdata : fields.row j = TeamTapeInput.inputData
      (programPrefix p ++ TeamTapeInput.parameters (TeamTapeInput.digits n (2*width+R*link))
          (TeamTapeInput.digits n inner) ++ List.ofFn (free u j)) (fields.exterior j) (fields.pins j) := by
    unfold ProcessorFields.row
    change TeamTapeInput.inputData (programPrefix p ++ List.ofFn (cutTail _ _ _ _)) _ _ = _
    rw [ofFn_cutTail, List.append_assoc]
  have hraw := G.word_processorFields u j pin ext int ibase hbase starbase
  change List.ofFn (G.word pin ext int u j) = fields.row j ++ route ++ pad at hraw
  rw [he,hp,hr,show width+R*link+width = 2*width+R*link by omega, ← hdata] at run
  exact ⟨k,hk,hraw ▸ run⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSiteStrings

/-!
# The private site-description suffix in the live literal

An original description bit is assigned a consecutive tail index. The packing
program's public range identifies the same team, processor and literal offset.
This establishes the actual RAM source for every bit of every site description.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open VPVNP.BurstRAM BorderVNP.RoutingISA

/-- All programmed bits preceding the reserved suffix can be selected independently.
Inside the suffix, concatenate the actual descriptions and zero the unused capacity. -/
def Layout.literalBit (d : Layout) (literalHead : ℕ → ℕ → ℕ → Bool)
    (strings : Fin d.entries → Fin d.description → Bool) (team processor offset : ℕ) : Bool :=
  let head := d.literal-d.literal/2
  let linear := (team*d.processors+processor)*(d.literal/2) + (offset-head)
  if offset < head then literalHead team processor offset
  else if h : linear / d.description < d.entries ∧ linear % d.description < d.description then
    strings ⟨linear/d.description,h.1⟩ ⟨linear%d.description,h.2⟩
  else false

/-- The first portion of the physical literal retains the supplied program and its public
parameters verbatim. -/
theorem Layout.literalBit_head (d : Layout) (literalHead : ℕ → ℕ → ℕ → Bool)
    (strings : Fin d.entries → Fin d.description → Bool) (team processor offset : ℕ)
    (h : offset < d.literal - d.literal/2) :
    d.literalBit literalHead strings team processor offset = literalHead team processor offset := by
  simp [literalBit,h]

private theorem tail_field_bounds (d : Layout) (pp : ℕ → ℕ × ℕ) (j k e : ℕ)
    (he : e < (d.privateRow pp j k).width) :
    d.literal - d.literal/2 ≤ (d.privateRow pp j k).offset+e ∧
      (d.privateRow pp j k).offset+e < d.literal := by
  let t := d.literal/2
  let pos := j*d.description
  let p := slice pos d.description t k
  let u := pos/t+k
  change e < p.2 at he
  have h := (mem_slice_iff pos d.description t k (p.1+e)).mp (show p.1 ≤ p.1+e ∧ p.1+e < p.1+p.2 from ⟨by omega,by omega⟩)
  change pos ≤ p.1+e ∧ _ ∧ u*t ≤ p.1+e ∧ p.1+e < u*t+t at h
  have hl : u*t ≤ p.1 := by simp [p,u,slice]
  change d.literal-t ≤ (d.literal-t+(p.1-u*t))+e ∧ _ < _
  change d.literal-t ≤ (d.literal-t+(p.1-u*t))+e ∧ (d.literal-t+(p.1-u*t))+e < d.literal
  have ht : t ≤ d.literal := Nat.div_le_self _ _
  omega

/-- Every original private bit has an actual delivery row with a valid processor source
field; the encoded live literal at that position is precisely the original string bit. -/
theorem Layout.private_literal_row (d : Layout) (pp lp : ℕ → ℕ × ℕ) (literalHead : ℕ → ℕ → ℕ → Bool)
    (strings : Fin d.entries → Fin d.description → Bool) (j : Fin d.entries) (b : Fin d.description)
    (hp : 0 < d.processors) (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2)) :
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.field = 0 ∧ r.team < d.teams ∧
      r.processor < d.processors ∧ r.offset+e < d.literal ∧
      r.cell = (pp j).1 ∧ r.slot+e = (pp j).2+b ∧
      d.literalBit literalHead strings r.team r.processor (r.offset+e) = strings j b := by
  obtain ⟨k,⟨e,he,hc,hslot,hsrc⟩,_⟩ := d.private_bit pp j ht short b
  let r := d.privateRow pp j k
  have hm : r ∈ d.directory pp lp := by
    obtain ⟨hindex,hrow⟩ := d.row_privateIndex pp lp j k
    exact (d.mem_directory_iff ..).mpr ⟨_,hindex,hrow,Nat.zero_lt_of_lt he⟩
  obtain ⟨hlo,hhi⟩ := tail_field_bounds d pp j k e he
  change d.literal-d.literal/2 ≤ r.offset+e at hlo
  change (r.team*d.processors+r.processor)*(d.literal/2)+(r.offset+e-(d.literal-d.literal/2)) = j.val*d.description+b.val at hsrc
  have hproc : r.processor < d.processors := Nat.mod_lt _ hp
  have hcap : j.val*d.description+b.val < d.teams*d.processors*(d.literal/2) :=
    ((Nat.add_lt_add_left b.isLt _).trans_le ((Nat.succ_mul _ _).symm ▸
      Nat.mul_le_mul_right d.description j.isLt)).trans_le fits
  have hteam : r.team < d.teams := by
    by_contra! no
    have h := (Nat.mul_le_mul_right d.processors no).trans (Nat.le_add_right _ r.processor)
    have hr := Nat.mul_le_mul_right (d.literal/2) h
    change (r.team*d.processors+r.processor)*(d.literal/2)+_ = j.val*d.description+b at hsrc
    omega
  refine ⟨r,hm,e,he,rfl,hteam,hproc,hhi,hc,hslot,?_⟩
  have hdiv : (j.val*d.description+b.val)/d.description = j.val := by
    rw [Nat.mul_comm j.val d.description, Nat.mul_add_div (Nat.zero_lt_of_lt b.isLt),Nat.div_eq_of_lt b.isLt,Nat.add_zero]
  have hmod : (j.val*d.description+b.val)%d.description = b.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt b.isLt]
  change d.literalBit literalHead strings r.team r.processor (r.offset+e) = _
  simp only [literalBit,ite_eq_right (Nat.not_lt_of_ge hlo),hsrc,hdiv,hmod,
    dite_eq_left (And.intro j.isLt b.isLt)]

/-- The real source word at each site-description delivery is the bit of the original
private network. The processor inputs may contain arbitrary code and public parameters
before the reserved tail. -/
theorem Layout.private_source_word {w : ℕ} (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (literalHead : ℕ → ℕ → ℕ → Bool) (strings : Fin d.entries → Fin d.description → Bool)
    (j : Fin d.entries) (b : Fin d.description) (hp : 0 < d.processors)
    (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (L : ℕ → Pins.Layout) (P : ∀ t, Pins.ProcessorFields (L t))
    (hlit : ∀ t, d.literal = (L t).literal) (hproc : ∀ t, d.processors = (L t).processors)
    (guess : ℕ → ℕ → Bool) (mem : ℕ → Memory w) (loaded : ∀ t, (P t).ContainsInput (mem t))
    (scratchI : ∀ t, (L t).processors*(L t).stride ≤ (L t).ibase)
    (scratchH : ∀ t, (L t).processors*(L t).stride ≤ (L t).hbase)
    (literals : ∀ t p, (P t).literal p =
      List.ofFn (fun i : Fin d.literal => d.literalBit literalHead strings t p.val i.val)) :
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.team < d.teams ∧ r.cell = (pp j).1 ∧
      r.slot+e = (pp j).2+b ∧
      Pins.preparedMemory (L r.team) (guess r.team) (mem r.team) (L r.team).count
        (r.sourceBase (L r.team)+e) = Fin.ofNat _ (strings j b).toNat := by
  obtain ⟨r,hm,e,he,hf,hteam,hp',ho,hc,hslot,hs⟩ :=
    d.private_literal_row pp lp literalHead strings j b hp ht short fits
  refine ⟨r,hm,e,he,hteam,hc,hslot,?_⟩
  have read := r.literal_source (L r.team) (P r.team) (guess r.team) (mem r.team)
    (loaded r.team) e hf (hproc r.team ▸ hp') (hlit r.team ▸ ho) (scratchI _) (scratchH _)
  rw [read,literals]
  simp [TeamTapeInputEmit.headerWord,ho,hs]

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryOutput

/-! # Scatter a shared Boolean geometry circuit's selected outputs

The interpreter checks the circuit's validity bit, gathers arbitrary wire
references, and packs each word in its allocated result array. Its linear cost
counts both indirect probes per gathered bit. All loops use native ISA guards.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyBits (WordsAt BitsAt outputMemory)

variable {w : ℕ}

/-- After gathering, move the persistent header words into the packing ABI. -/
def packOperands : Code := .block [
  .copy 50 32, .copy 51 33, .copy 52 34, .copy 53 35, .copy 63 38]

/-- Scan the advised outputs into the temporary array, then pack the result. -/
def scatter : Code :=
  .seq (.whileLt 41 37 gatherBody) (.seq packOperands DiagonalTallyBits.pack)

/-- The geometry instruction path rejects when its dereferenced validity bit is zero. -/
def code : Code := .seq loadOutput (.ifEq 36 38 scatter .reject)

/-- Exact number of ticks on a valid geometry output. -/
def ticks (count width : ℕ) : ℕ :=
  24 + (7*(count*width)+1 + (5 + DiagonalTallyBits.ticks count width) + 1)

/-- The entire deterministic output pass has linear word-and-bit cost. -/
theorem ticks_le (count width : ℕ) : ticks count width ≤ 15*count*(width+1)+39 := by
  have := DiagonalTallyBits.ticks_le count width
  unfold ticks
  nlinarith

private theorem bitsAt_of_get (m : Memory w) (p : ℕ) (bs : List Bool)
    (h : ∀ i : Fin bs.length, (m (p+i.val)).val = bs[i.val].toNat) : BitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨by simpa using h ⟨0,by simp⟩,ih (p+1) ?_⟩
    intro i
    simpa [Nat.add_assoc,Nat.add_comm 1] using h ⟨i.val+1,by simp⟩

/-- Coordinate reads of the flattened bit stream supply every consecutive output word. -/
theorem wordsAt_of_get (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ i : Fin xs.flatten.length, (m (p+i.val)).val = xs.flatten[i.val].toNat) :
    WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨bitsAt_of_get _ _ _ (fun i => ?_), ih (p+b.length) ?_⟩
    · simpa [List.getElem_append_left i.isLt] using h ⟨i.val,by simp; omega⟩
    · intro i
      simpa [Nat.add_assoc,List.getElem_append_right] using h ⟨b.length+i.val, by simpa only [List.flatten_cons,List.length_append,Nat.add_lt_add_iff_left] using i.isLt⟩

/-- The concrete memory image of the bit gather followed by the word stores. -/
def resultMemory (m : Memory w) (l : Layout) (xs : List (List Bool)) : Memory w :=
  outputMemory (putBits m l.temp xs.flatten) l.dest xs

/-- The decoded output word in the specified result array. -/
theorem resultMemory_word (m : Memory w) (l : Layout) (xs : List (List Bool))
    (i : Fin xs.length) : resultMemory m l xs (l.dest+i.val) = word w (VPVNP.TapeWord.value xs[i.val]) :=
  DiagonalTallyBits.outputMemory_word _ _ _ _ i.isLt

/-- Both writes have disjoint explicit footprints. -/
theorem resultMemory_outside (m : Memory w) (l : Layout) (xs : List (List Bool)) (a : ℕ)
    (h₁ : a < l.dest ∨ l.dest+xs.length ≤ a) (h₂ : a < l.temp ∨ l.temp+xs.flatten.length ≤ a) :
    resultMemory m l xs a = m a :=
  (DiagonalTallyBits.outputMemory_outside _ _ _ _ h₁).trans (putBits_outside _ _ _ _ h₂)

/-- Width, address, and non-overlap requirements for the two output loops. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  /-- Requested output bits fit one native word. -/
  width : l.width ≤ w
  /-- The source-list sentinel is a valid address. -/
  refsEnd : l.refs+1+l.count*l.width < 2^w
  /-- The temporary output stream precedes the address list. -/
  tempEnd : l.temp+l.count*l.width ≤ l.refs+1
  /-- The result-array sentinel is a valid address. -/
  destEnd : l.dest+l.count < 2^w
  /-- Packing leaves all unread bits intact. -/
  separated : l.temp+l.count*l.width ≤ l.dest ∨ l.dest+l.count ≤ l.temp

private theorem packOperands_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (valid : Bool)
    (hs : (l.gatherFrame valid).stable s) :
    ∃ z, Exact pub mac packOperands s m [] 5 z m ∧ z 50 = word w l.temp ∧
      z 51 = word w l.count ∧ z 52 = word w l.width ∧ z 53 = word w l.dest ∧ z 63 = 1 := by
  let e := effect false s m packOperands
  refine ⟨e.bank,⟨_,effect_runs pub mac false s m packOperands (by decide),?_⟩,?_⟩
  · simp [packOperands,Code.block,effect,TraceOK,tick]
  · simp [e,packOperands,Code.block,effect,Function.update]
    exact ⟨hs.1.1,hs.1.2.1,hs.1.2.2.1,hs.1.2.2.2.1,hs.2.1⟩

/-- A valid gate table supplies the actual source-address stream and the words
at those sources. The fixed machine produces exactly the packed array. -/
theorem code_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (validAddr : ℕ) (sources : List (ℕ × Bool)) (xs : List (List Bool))
    (hf : l.Fits w) (hframe : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (ha : validAddr < 2^w) (href : m l.refs = word w validAddr) (hv : m validAddr = wordBit w true)
    (hsrc : sourcesAt m (l.refs+1) sources)
    (hdis : ∀ t ∈ sources, t.1 < l.temp ∨ l.temp+l.count*l.width ≤ t.1)
    (hbits : sources.map Prod.snd = xs.flatten) (hcount : xs.length = l.count)
    (hwords : ∀ b ∈ xs, b.length = l.width) :
    ∃ z, Exact pub mac code s m [] (ticks l.count l.width) z (resultMemory m l xs) := by
  have limit := hf.refsEnd
  have sep := hf.tempEnd
  have dest := hf.destEnd
  have hw : 1 < 2^w := by omega
  have len (ys : List (List Bool)) (hy : ∀ b ∈ ys, b.length = l.width) :
      ys.flatten.length = ys.length*l.width := by
    induction ys with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
      rw [hy b (by simp),ih (fun t ht => hy t (by simp [ht])), Nat.add_comm]
  have hlen : sources.length = l.count*l.width := by
    simpa [len xs hwords,hcount] using congrArg List.length hbits
  obtain ⟨u,first,hu,h40,h41,h42⟩ :=
    loadOutput_runs pub mac s m l validAddr true hframe hb (by omega) ha href hv
  obtain ⟨t,gather,ht⟩ := gather_loop pub mac (l.gatherFrame true) u m l.temp (l.refs+1) 0 sources
    hu h40 h41 h42 (by simpa [Layout.gatherFrame] using hlen)
    (by change l.count*l.width < _; omega) hsrc (by omega) (by omega)
    (fun a ha => by simpa only [hlen] using hdis a ha)
  rw [hbits,hlen] at gather
  let mt := putBits m l.temp xs.flatten
  obtain ⟨p,install,hp₀,hp₁,hp₂,hp₃,hp₄⟩ := packOperands_runs pub mac t mt l true ht
  have bits : WordsAt mt l.temp xs := wordsAt_of_get _ _ _ fun i => by
    rw [show mt (l.temp+i.val) = _ from putBits_get m l.temp xs.flatten i,wordBit_val hw]
  obtain ⟨es,z,packed,tr,_,_,_⟩ := DiagonalTallyBits.pack_runs pub mac p mt xs
    (p := l.temp) (d := l.dest) (width := l.width)
    (hp₀ ▸ word_val _ _ (by omega)) (hp₃ ▸ word_val _ _ (by omega))
    (by rw [hp₁,word_val _ _ (by omega),hcount])
    (hp₂ ▸ word_val _ _ (hf.width.trans_lt (Nat.lt_pow_self (by decide))))
    (hp₄ ▸ word_val w 1 hw) hf.width hwords (by rw [hcount]; omega)
    (by rw [hcount]; exact dest) (by rw [hcount]; exact hf.separated) bits
  have packRun : Exact pub mac DiagonalTallyBits.pack p mt [] (DiagonalTallyBits.ticks l.count l.width) z
      (resultMemory m l xs) := ⟨es,packed,hcount ▸ tr⟩
  obtain ⟨fs,body,ticksBody⟩ := gather.seq (install.seq packRun)
  have ok : u 36 = u 38 := hu.1.2.2.2.2.1.trans hu.2.1.symm
  have branch : Exact pub mac (.ifEq 36 38 scatter .reject) u m []
      (7*(l.count*l.width)+1 + (5+DiagonalTallyBits.ticks l.count l.width)+1) z (resultMemory m l xs) :=
    ⟨_,.ifEq (by simpa only [ite_eq_left ok,scatter] using body),ticksBody.cons_tick⟩
  exact ⟨z,first.seq branch⟩

/-- A zero validity bit prevents any returning execution on any choice tape. -/
theorem invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (validAddr : ℕ) (hframe : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (hr : l.refs < 2^w) (ha : validAddr < 2^w) (href : m l.refs = word w validAddr)
    (hv : m validAddr = wordBit w false) {es z mz} : ¬ Runs pub mac code s m es z mz := by
  obtain ⟨u,⟨ds,first,_⟩,hu,_,_,_⟩ := loadOutput_runs pub mac s m l validAddr false hframe hb hr ha href hv
  have zero : u 36 = 0 := hu.1.2.2.2.2.1
  have ne : u 36 ≠ u 38 := by
    rw [zero,hu.2.1]
    intro h
    have hh := congrArg Fin.val h
    rw [show (1 : Word w).val = 1 from word_val w 1 (by omega)] at hh
    simp at hh
  intro r
  cases r with
  | atom h => cases h
  | seq a b =>
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) a
    cases b with
    | atom h => cases h
    | ifEq branch =>
      rw [ite_eq_right ne] at branch
      cases branch with
      | atom _ h => cases h

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMStagedCount

/-!
# The advised residue trace count on the delivered literal bits

The deterministic staging trace prefixes every accepting verifier trace
once. Splitting a returning path at the first verifier instruction recovers
both parts uniquely, including all previous-word probes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA

variable {w u v k : ℕ}

/-- Accepting native event histories for the entry reader including all of its staging code. -/
def StagedPaths (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {es : List (TeamRAM.Event w) //
    TeamRAM.execute (stagedReader.program.fetch pub mac) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es}

/-- Removing the uniquely executed staging prefix preserves every native path. -/
noncomputable def prefixEquiv {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (prep : Runs pub mac prepare s m es t mt) :
    Paths pub mac t mt ≃ StagedPaths pub mac s m := by
  let f (z : Paths pub mac t mt) : StagedPaths pub mac s m := ⟨es++z.val,by
    obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp z.property
    exact (show Runs pub mac stagedReader s m (es++z.val) q mq from .seq prep r).execute⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (List.append_cancel_left (congrArg Subtype.val he))
  · intro z
    obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := stagedReader) (by decide)).mp z.property
    obtain ⟨t',mt',pre,tail,he,hr,rest⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide) hr
    exact ⟨⟨tail,rest.execute⟩,Subtype.ext he.symm⟩

/-- The fully staged reader counts the Boolean verifier on its true query.
Only actually delivered individual literal bits and source words are required
in the initial memory. All ordinary scratch registers may be arbitrary. -/
theorem staged_count (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    (Nat.card (StagedPaths pub mac s m) : ℤ) =
      ∑ y : Fin v → Bool, if c.eval (Sum.elim x y) then (1 : ℤ) else 0 := by
  obtain ⟨z,mz,⟨_,prep,_⟩,ready,query,advice⟩ := prepare_runs pub mac s m base start dense src c x
    L hpub hframe hbits hsrc
  rw [← Nat.card_congr (prefixEquiv prep)]
  have hfit : (frame base (start+6) c).fits w := by
    refine ⟨L.valuation.trans (Nat.le_add_right _ _),?_⟩
    have := L.packed
    change start+6+3*k < _; omega
  exact native_count pub mac base (start+6) c x z mz hfit ready query advice

/-- Every accepted staged path has the exact clock, positive sign and
the same private binary choices as its verifier witness. -/
theorem staged_trace (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) (path : StagedPaths pub mac s m) :
    ∃ y : Fin v → Bool, c.eval (Sum.elim x y) = true ∧
      TraceOK path.val (List.ofFn y) (prepareTicks u k w + ticks k v) := by
  obtain ⟨z,mz,⟨ps,prep,tp⟩,ready,query,advice⟩ := prepare_runs pub mac s m base start dense src c x
    L hpub hframe hbits hsrc
  obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := stagedReader) (by decide)).mp path.property
  obtain ⟨z',mz',pre,tail,he,hr,rest⟩ := Runs.seq_iff.mp r
  obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide) hr
  have hfit : (frame base (start+6) c).fits w := by
    refine ⟨L.valuation.trans (Nat.le_add_right _ _),?_⟩
    have := L.packed
    change start+6+3*k < _; omega
  obtain ⟨y,hy,ht⟩ := reader_complete pub mac base (start+6) c x z mz hfit ready query advice rest.execute
  exact ⟨y,hy,he ▸ (tp.append ht)⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryAdvicePrepareGather

/-! # Reading the packed geometry header and gathering the input wires

The native gather dereferences the addresses following the gate records.
Its only writes are the constants and the query bits at the valuation base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA DiagonalResidueRAM

variable {w u k : ℕ}

private theorem constants_outside (m : Memory w) {base a : ℕ} (h : a<base ∨ base+2 ≤ a) :
    setConstants m base a = m a := by
  simp [setConstants,Function.update_of_ne (by omega : a ≠ base+1),Function.update_of_ne (by omega : a ≠ base)]

/-- Memory obtained by setting the two constant cells and gathering the public input. -/
def queryMemory (m : Memory w) (base : ℕ) (x : Fin u → Bool) : Memory w :=
  putBits (setConstants m base) (base+2) (List.ofFn x)

/-- Gathered cells realize the query and both constants, including an empty query. -/
theorem queryMemory_loaded (m : Memory w) (base : ℕ) (x : Fin u → Bool) :
    queryLoaded (queryMemory m base x) base x := by
  refine ⟨fun b => ?_,fun i => ?_⟩
  · rw [queryMemory, putBits_outside _ _ _ _ (.inl (by cases b <;> simp))]
    cases b <;> simp [setConstants,wordBit]
    rfl
  · simpa [queryMemory] using putBits_get (setConstants m base) (base+2) (List.ofFn x) ⟨i.val, by simp⟩

/-- The writes leave all cells outside the constant/query interval untouched. -/
theorem queryMemory_outside (m : Memory w) (base : ℕ) (x : Fin u → Bool) (a : ℕ)
    (h : a<base ∨ base+2+u ≤ a) : queryMemory m base x a = m a := by
  rw [queryMemory, putBits_outside _ _ _ _ (by simp; omega)]
  exact constants_outside _ (by omega)

/-- The six header probes and indirect input gathers preserve all gate records and the
output-reference suffix. This contract gives the complete post-gather memory. -/
theorem headerGather_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool)
    (hp : s 48 = word w start) (hone : s 63 = 1)
    (hv : gateBase base u 0 + k ≤ start) (hf : start+(6+3*k+u) < 2^w)
    (srcFit : ∀ i, src i < 2^w) (srcQuery : ∀ i, src i < base ∨ base+2+u ≤ src i)
    (hsrc : ∀ i, m (src i) = wordBit w (x i))
    (hwords : Words m start (payload w base start c src)) :
    ∃ z, Exact pub mac (.seq loadHeader gather) s m [] (12+(11+(7*u+1))) z (queryMemory m base x) ∧
      (frame base (start+6) c).loaded z := by
  let d := frame base (start+6) c
  have hbase : base+2+u ≤ start := by unfold gateBase at hv; omega
  obtain ⟨head,_,whereAt⟩ := payload_parts hwords
  obtain ⟨q,rh,hload⟩ := loadHeader_runs pub mac s m start d hp hone (by omega) head
  let e := effect false q m gatherSetup
  let m₁ := setConstants m base
  obtain ⟨hst,hc,hi,hip,hm,htr⟩ := gather_setup_effect d q m hload (by change base+1 < _; omega)
  have rs : Exact pub mac gatherSetup q m [] 11 e.bank m₁ := by
    have eqm : (effect false q m gatherSetup).mem = m₁ := hm
    exact ⟨e.trace,by simpa only [eqm,e] using effect_runs pub mac false q m gatherSetup (by decide),htr⟩
  let xs := pairs src x
  have hxs : xs.length = u := by simp [xs,pairs]
  have hb : xs.map Prod.snd = List.ofFn x := by simp [xs,pairs,List.map_ofFn,Function.comp_def]
  have sources : sourcesAt m₁ (start+6+3*k) xs := by
    apply sourcesAt_of_words
    · intro i
      have lt : i.val < u := by simpa [xs,pairs] using i.isLt
      rw [show m₁ (start+6+3*k+i.val) = m _ from constants_outside _ (.inr (by omega))]
      simpa [xs,pairs,List.map_ofFn] using whereAt ⟨i.val,lt⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      have hsep := srcQuery i
      exact ⟨srcFit i, (constants_outside m (by omega : src i < base ∨ base+2 ≤ src i)).trans (hsrc i)⟩
  obtain ⟨z,rl,hz⟩ := gather_loop pub mac d e.bank m₁ (base+2) (start+6+3*k) 0 xs hst hc hi hip
    (by simpa [d,frame] using hxs) (by change u < _; omega) sources
    (by rw [hxs]; omega) (by rw [hxs]; omega)
    (fun t ht => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht; have hh := srcQuery i; rw [hxs]; dsimp; omega)
  rw [hb,hxs] at rl
  exact ⟨z,rh.seq (rs.seq rl),hz.1⟩

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistencyInterior

/-! # Individual raw assignments of the team interior

All physical successor, sort-send and boundary bits of a locally replayed block trace
are tested on their real owners. The individual assignment passes exactly when it is
the native one and the trace uses true RAM memory at every guessed word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
open BurstRAM (Word Memory)
variable {w r k e : ℕ}

/-- The actual globally addressed physical sorting array of the emitted processor rows. -/
def array (e : ℕ) (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :=
  rowInput e (padRows (realRows input blocks))

private theorem occupied_perm (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (hi : ∀ j, 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ j, ∀ z ∈ rowFields input blocks j, ProbeFits z)
    (size : ∀ j, (realRows input blocks j).length ≤ 4*2^e) :
    ((chronology input blocks).flatMap TeamRecords.pair).Perm
      (occupied ((2+e)+Nat.clog 2 r) (array e input blocks)) := by
  have cap (v) : (padRows (realRows input blocks) v).length ≤ 4*2^e := by
    by_cases h : v.val < r
    · simpa [padRows,h] using size ⟨v.val,h⟩
    · simp [padRows,h]
  have decode (j) : (realRows input blocks j).map WordRecord.record =
      (rowFields input blocks j).flatMap TeamRecords.pair := by
    rw [realRows_eq_packRow _ _ j (hi j) (hf j),packRow_decode]
  rw [array,occupied_rowInput _ cap,flatten_padRows,List.map_flatten]
  have flat : ((List.ofFn (rowFields input blocks)).flatten.flatMap TeamRecords.pair) =
      ((List.ofFn (realRows input blocks)).map (List.map WordRecord.record)).flatten := by
    simp only [List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def,decode,List.flatten_flatten]
  rw [←flat]
  exact (chronology_perm input blocks).flatMap fun _ _ => .refl _

/-- The predicate tested at all real owners for the physically shared edges of one
team, including the possible second virtual block. -/
def OwnerChecks (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (links : Edge r k w e (w+1) → Bool) : Prop :=
  (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
    ∀ j, ownerValid hw hc (edgeEquiv links).2 (array e input blocks) (primary j) (secondary j)

/-- For an arbitrary assignment, the real owner checks determine *every* interior
bit and recover precisely the true native computation. The bounds are on the original
word clock and the actual inputs and emitted buffers. -/
theorem ownerChecks_iff_execute {S : Type*} (hr : 0 < r) (hw : 2 ≤ w+1)
    (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1)) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (links : Edge r k w e (w+1) → Bool)
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten)
    (time : 1+RAMBuckets.cost (fun z => z.action.extra) (List.ofFn blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w)
    (size : ∀ j, (realRows input blocks j).length ≤ 4*2^e) :
    OwnerChecks hw hc input blocks frames links ↔
      links = canonicalLinks hw frames (array e input blocks) ∧
      execute P s (inputMemory w input) ((List.ofFn blocks).flatten.map Event.choices) = some (List.ofFn blocks).flatten := by
  have positive : 0 < w := by omega
  obtain ⟨hm,ht⟩ := chronology_spec positive input blocks loc
  have perm := occupied_perm input blocks (row_input_size input header)
    (rowFields_fit input blocks loc time header) size
  rw [OwnerChecks,valid_links_iff hr hw hc frames _ hm ht perm links,
    chronology_eq_transcript_iff positive input blocks loc,execute_iff]
  tauto

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteInverse

/-! # Exact correspondence between local RAM chunks and physical close witnesses

The physical choice string may have arbitrary length and the recorded weight
may be zero. A genuine close uniquely determines the native event sequence,
architectural state, clock, sign and continuation PC. A range failure has a
different terminal label even when its coefficient is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamPrivateFragment TeamSiteChoices TeamSiteEvents SupplyRun
open BurstRAM (Word)
open TeamRAM (Event)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- The final local control either accepts or refuses the next whole instruction,
sending the unmodified live PC in the latter case. -/
def Closed (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (live : Option (Fin p)) : Prop :=
  (live = none ∧ exit P pub s c = .accepted) ∨
    (live = some s.pc ∧ exit P pub s c = .handoff s.pc)

private theorem terminal_accept {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : Fin a → Macro Q Γ m g} {fuel : ℕ} {s : TeamOpcode.State w p r} {c : Window w} {u : Supply}
    (h : Run P pub lib fuel s c u [] s c .accepted) : exit P pub s c = .accepted := by
  cases h; assumption

private theorem terminal_handoff {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : Fin a → Macro Q Γ m g} {fuel : ℕ} {s : TeamOpcode.State w p r} {c : Window w} {u : Supply}
    (h : Run P pub lib fuel s c u [] s c .handoff) : exit P pub s c = .handoff s.pc := by
  cases h; assumption

private theorem halts_of_outcome (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    {sg pc q v} (h : Outcome P lib sg pc q v) : ∃ b, Loop.code P lib q = .halt b := by
  cases v with
  | accepted | handoff => subst_vars; exact ⟨_,rfl⟩
  | reject => exact ⟨false,h.1⟩

/-- A stopped physical close determines the native chunk it executed, with identical
consumed bits, exact chronological records and the physically carried final clock.
No validity assumption on the proposed branch bits is needed. -/
theorem close_sound (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w) (rs : List (WordRecord (w+1)))
    (base : Stacks (Port r k (m*g))) (sg : Option Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (work : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) (bound : ∀ j vs, vs.length ≤ c.cap.val → (lib j).bounded fuel (vs : List (Word w)))
    (bits : List Bool) (weight : Option Bool) (live : Option (Fin p)) {n b}
    (actual : StackRuns (replay (Loop.code P lib)) n (.clock sg (.enter s.pc),bits) base (.close weight live,[]) b) :
    ∃ es last fin, Chunk (P.fetch pub (macros lib fuel)) s c es last fin ∧
      bits = chunkBits es ∧ weight = chunkSign sg es ∧ Closed P pub last fin live ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last ∧
      n ≤ Work.chunkBudget w m g fuel es + Work.closeBudget w := by
  let u := extend bits
  obtain ⟨es,last,fin,v,run⟩ := exists_run P pub lib fuel s c u safe bound
  obtain ⟨t,q,b',ht,model,out,good⟩ := run.replay P pub lib fuel sg rs base [] safe clock work space
  rw [List.append_nil] at model
  obtain ⟨acc,halt⟩ := halts_of_outcome P lib out
  obtain ⟨eq,time,label,bank⟩ := TeamSiteWitness.prefix_unique u (x := bits) (y := chunkBits es)
    (prefix_extend bits) run.prefix actual model (h₁ := rfl) halt
  subst q b' t
  have success : v ≠ .reject := by intro hv; subst v; exact out.2 weight live rfl
  obtain ⟨wr,cr⟩ := good success
  refine ⟨es,last,fin,run.chunk,eq,?_,?_,wr,cr,ht⟩
  · cases v with
    | accepted | handoff => exact (Loop.Label.close.inj out).1
    | reject => contradiction
  · cases v with
    | accepted => exact Or.inl ⟨(Loop.Label.close.inj out).2,terminal_accept run.stopped⟩
    | handoff => exact Or.inr ⟨(Loop.Label.close.inj out).2,terminal_handoff run.stopped⟩
    | reject => contradiction

/-- Conversely every complete guarded native chunk has its own exact physical close
witness at the specified weight, including a valid weight-zero chunk. -/
theorem close_complete (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) {s last : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)}
    (chunk : Chunk (P.fetch pub (macros lib fuel)) s c es last fin) (live : Option (Fin p))
    (closed : Closed P pub last fin live) (sg : Option Bool) (rs : List (WordRecord (w+1)))
    (base : Stacks (Port r k (m*g))) (suffix : List Bool) (safe : c.Safe)
    (clock : base ∘ Port.clock = c.bank pub s) (work : Work.Ready hw H rs base) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n b, n ≤ Work.chunkBudget w m g fuel es + Work.closeBudget w ∧
      StackRuns (replay (Loop.code P lib)) n (.clock sg (.enter s.pc),chunkBits es++suffix) base
        (.close (chunkSign sg es) live,suffix) b ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last := by
  let u := extend (chunkBits es)
  have hp : Prefix u (chunkBits es) := prefix_extend _
  rcases closed with ⟨rfl,endGuard⟩ | ⟨rfl,endGuard⟩
  · have run := of_chunk chunk hp (Run.accept endGuard)
    obtain ⟨t,q,b,ht,body,outcome,good⟩ := run.replay P pub lib fuel sg rs base suffix safe clock work space
    rw [show q = .close (chunkSign sg es) none from outcome] at body
    exact ⟨t,b,ht,body,good (by decide)⟩
  · have run := of_chunk chunk hp (Run.handoff endGuard)
    obtain ⟨t,q,b,ht,body,outcome,good⟩ := run.replay P pub lib fuel sg rs base suffix safe clock work space
    rw [show q = .close (chunkSign sg es) (some last.pc) from outcome] at body
    exact ⟨t,b,ht,body,good (by decide)⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistencyEndpointBounds

/-! # Bounds forced by each real processor's charged events

Every private read passes the burst cap before emitting. Every choice list in a private
call is the exact native run prefix, while a native branch takes one bit. These give the
burst and private-choice bounds needed to interpret physical histories as native paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape TeamRAM TeamSite TeamTapeHandoff
open BurstRAM (Word)
variable {Q Γ : Type} {w p r k a m g d : ℕ}

/-- An admitted chunk checked the true read length at every instruction. -/
theorem chunk_bursts {P : TeamOpcode.State w p r → Instr w (TeamOpcode.State w p r)}
    {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)} (run : Chunk P s c es z fin) :
    ∀ e ∈ es, e.action.extra ≤ c.cap.val := by
  induction run with
  | nil => simp
  | cons _ _ _ hb _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | ht
    · exact hb
    · exact ih _ ht

/-- The cap survives all genuine physical handoffs and is checked on every real event. -/
theorem endpoint_bursts {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : TeamOpcode.Macros w a}
    {H limit cap : Word w} {f : Frame w r} {rows : List (List (Event w))} {fs : List (Frame w r)}
    (h : EndpointRows P pub lib H limit cap f rows fs) :
    ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val := by
  induction rows generalizing f fs with
  | nil => simp
  | cons es rows ih =>
    cases fs with
    | nil => exact False.elim h
    | cons out fs =>
      intro e he
      rcases List.mem_append.mp he with head | tail
      · have one := h.1
        cases f with
        | accepted elapsed => obtain ⟨rfl,_,_⟩ := one; contradiction
        | live word regs elapsed =>
          obtain ⟨_,pc,z,fin,_,run,_⟩ := one
          exact chunk_bursts run e head
      · exact ih h.2 _ tail

private theorem native_choices {T : TeamPrivateTape.Table Q d} {n state tapes bits result u}
    (run : TeamPrivateFragment.Run T n state tapes bits result u) : bits.length ≤ n := by
  induction run with
  | stop => simp
  | one _ _ ih => omega
  | two _ _ _ ih => simpa using ih

private theorem at_exit (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (bank : BurstRAM.PrivateRAM.LogConfig w p r)
    (out : TeamOpcode.Exit p r a) (bs : List Bool) (vs : List (Word w))
    {st : TeamOpcode.State w p r} {sg : Sign}
    (go : (out.action (TeamSiteEvents.macros lib fuel) bank).advance bs vs = some (st,sg)) :
    bs.length ≤ max 1 (fuel-1) := by
  cases out with
  | sign b pc => cases bs <;> cases vs <;> first | contradiction | simp
  | native cb =>
    cases cb <;> cases bs with
    | nil => simp
    | cons b bs => cases bs <;> cases vs <;> first | exact le_max_left _ _ | contradiction
  | call j addr len pc =>
    change (if vs.length = (bank.reg len).val then
      ((lib j).eval fuel vs bs).map (fun x => ((⟨pc,bank.reg⟩ : TeamOpcode.State w p r),x)) else none) = some _ at go
    split at go <;> try contradiction
    obtain ⟨out,he,_⟩ := Option.map_eq_some_iff.mp go
    obtain ⟨n,hn,_,_,run,_⟩ := ((lib j).eval_iff ..).mp he
    exact (native_choices run).trans ((show n ≤ fuel-1 by omega).trans (le_max_right _ _))

/-- The actual native clock bounds the exact choice tape of every ordinary or private
instruction on every locally replayed path. -/
theorem local_choice_bounds_pred (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) {start : TeamOpcode.State w p r} {es : List (Event w)}
    (path : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) start es) :
    ∀ e ∈ es, e.choices.length ≤ max 1 (fuel-1) := by
  induction es generalizing start with
  | nil => simp
  | cons e es ih =>
    obtain ⟨_,next,go,rest⟩ := path
    intro f hf
    rcases List.mem_cons.mp hf with rfl | ht
    · rw [← TeamOpcode.prepare_action] at go
      exact at_exit lib fuel _ _ _ _ go
    · exact ih rest _ ht

/-- The same private-prefix bound expressed directly in the evaluator's fuel. -/
theorem local_choice_bounds (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) {start : TeamOpcode.State w p r} {es : List (Event w)}
    (path : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) start es) :
    ∀ e ∈ es, e.choices.length ≤ max 1 fuel :=
  fun e he => (local_choice_bounds_pred P pub lib fuel path e he).trans (by omega)

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteEndpointArray

/-! # Array form of independent physical processor endpoints

The finite array of shared outgoing frames is checked at each site's own input
and output. In row zero the input is the public frame; all other rows use the
immediately preceding output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP BurstRAM TeamTapeHandoff TeamSiteConsistency

variable {w p r k a teams : ℕ}

private theorem endpoint_indices (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (teams : ℕ) (first : Frame w r)
    (input out : Fin teams → Frame w r) (blocks : Fin teams → List (TeamRAM.Event w))
    (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val = i.val+1 → input j = out i) :
    EndpointRows P pub lib H limit cap first (List.ofFn blocks) (List.ofFn out) ↔
      ∀ j, EndpointRow P pub lib H limit cap (input j) (blocks j) (out j) := by
  induction teams generalizing first with
  | zero => simp [EndpointRows]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,EndpointRows,Fin.forall_fin_succ,head 0 rfl]
    apply and_congr_right
    intro _
    apply ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => blocks j.succ)
    · intro j h; apply adj 0 j.succ; simp [h]
    · intro i j h; apply adj i.succ j.succ; simp [h]

/-- The complete native-PC handoff schedule is precisely the family of independently
checked processor rows, with their actual shared predecessor words. -/
theorem endpointRows_iff_pointwise (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (first : Frame w r)
    (blocks : Fin teams → List (TeamRAM.Event w)) (out : Fin teams → Frame w r) :
    EndpointRows P pub lib H limit cap first (List.ofFn blocks) (List.ofFn out) ↔
      ∀ j, EndpointRow P pub lib H limit cap (predecessor first out j) (blocks j) (out j) :=
  let checked := native_frame_checks first out
  endpoint_indices P pub lib H limit cap teams first _ out blocks checked.initial checked.adjacent

end TeamSite

end BorderVNP
end Computability
end OAI

end
