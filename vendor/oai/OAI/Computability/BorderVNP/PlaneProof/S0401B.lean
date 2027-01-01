module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0393
public import OAI.Computability.BorderVNP.PlaneProof.S0318
public import OAI.Computability.BorderVNP.PlaneProof.S0169
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0290
public import OAI.Computability.BorderVNP.PlaneProof.S0385
public import OAI.Computability.BorderVNP.PlaneProof.S0187
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0315
public import OAI.Computability.BorderVNP.PlaneProof.S0334

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowPublicBoot

/-! # Real public power-table and declaration execution supplying the row checkers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader

/-- The three consecutive native components of the public scheduling assembly
responsible for powers, static secondary fields, and the compact declaration. -/
def publicBoot (n selectorBits : ℕ) : Code := .seq CubePowers.install (prepare n selectorBits)

/-- The real power and declaration programs, starting from the addressed
primary metadata and the common broadcast. Their return directly satisfies
the physical row setup ABI and supplies the true advertised row words. -/
theorem publicBoot_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (a : CubeArena.Layout) (saved : ℕ)
    (geometry : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (geometry++DeclarationBits.spelling decl) claims) pad
    let stat := a.header
    let dyn := stat.decoder saved
    let layout := rowLayout stat a.b a.h a.powerBase
    let width := selectorWidth a.n a.K a.h
    stat.Loaded (readings pub) (readings m) → stat.a = a.n+1 → stat.profile = geometry.length →
      frameField (readings pub) (readings m) 61 = a.h*a.b → frameField (readings pub) (readings m) 62 = a.powerBase →
      frameField (readings pub) (readings m) 25 = saved → FlatAt m saved raw →
      (pub 0).val+112 ≤ stat.header → saved+raw.length ≤ stat.header → 0 < stat.d →
      a.stop < 2^w → stat.d^(a.n+1) < 2^w → stat.Fits w a.n width (pub 0).val →
      HeaderDecode.Fits dyn w → stat.d*stat.d*stat.cap < 2^w →
      TestRun pub mac (publicBoot a.n width) r m
        ((16+5*(a.n+1))+(stat.cost a.n width+(HeaderDecode.cost dyn + HeaderTotals.cost (a.n+1) (stat.d*stat.d))))
        (readCode (a.n+1) decl.1 < a.n+1 ∧ ∀ pair j, readCode (stat.cap+1) (decl.2 pair j) < stat.cap+1)
        (fun z => z.mem = powerHeaderImage a saved (readings m) ∧
          layout.Loaded a.n (readings pub) z.mem ∧ z.mem stat.header = stat.header+13 ∧
          z.mem (stat.header+1) = stat.header+13+stat.entries ∧ z.mem (stat.header+5) = readCode (a.n+1) decl.1 ∧
          CubeLengths.StoredRows z.mem dyn.dense (fun pair j => readCode _ (decl.2 pair j)) ∧
          ∀ j : Fin (a.n+1), z.mem (dyn.totals+j.val) = ∑ pair, readCode _ (decl.2 pair j)) := by
  intro raw stat dyn layout width loaded axes profile bc powerPtr savedPtr copy before endCopy alphabet endRoom labels fit room sumRoom
  let pw := CubePowers.image stat.d a.powerBase (a.n+1) (readings m)
  have ex := arenaExtents a
  have away : stat.header+13 ≤ a.powerBase := by
    have ep : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
    have sb : stat.header+13 ≤ stat.packetBase := by dsimp [stat,Inputs.packetBase]; omega
    have := ex.1
    change stat.packetBase ≤ a.packetEnd at this
    omega
  have powerRoom := ex.2.2.trans_lt endRoom
  have pri (k : ℕ) (hk : k < 112) : frameField (readings pub) pw k = frameField (readings pub) (readings m) k := by
    change pw ((pub 0).val+k) = _
    simp [pw,CubePowers.image,frameField,readings,show ¬a.powerBase ≤ (pub 0).val+k by omega]
  have state : stat.Loaded (readings pub) pw :=
    ⟨(pri 63 (by decide)).trans loaded.header,(pri 59 (by decide)).trans loaded.d,
     (pri 60 (by decide)).trans loaded.a,(pri 109 (by decide)).trans loaded.blocks,
     (pri 110 (by decide)).trans loaded.profile,(pri 111 (by decide)).trans loaded.cap⟩
  have powers := CubePowers.install_run pub mac r m stat.d (a.n+1) a.powerBase loaded.d
    (loaded.a.trans axes) powerPtr alphabet (by change (pub 0).val+62 < 2^w; have := fit.primary; omega) powerRoom labels
  apply ((powers.asTest (by decide)).seq (fun t mt eq => ?_)).mono le_rfl (by simp only [true_and]; exact Iff.rfl) (fun _ h => h)
  change readings mt = pw at eq
  have statLoaded : stat.Loaded (readings pub) (readings mt) := eq ▸ state
  have start : frameField (readings pub) (readings mt) 25 = saved := eq ▸ ((pri 25 (by decide)).trans savedPtr)
  have ini := install_run pub mac t mt stat statLoaded fit
  apply ((ini.asTest (install_deterministic ..)).seq (fun u mu image => ?_)).mono le_rfl (by simp only [true_and]; exact Iff.rfl) (fun _ h => h)
  change readings mu = stat.image a.n width (readings mt) at image
  have frame : HeaderDecode.AtFrame dyn (readings pub) (readings mu) :=
    image ▸ stat.decoder_at a.n width saved (readings pub) (readings mt) statLoaded start before
  have actual : FlatAt mu saved raw := by
    intro j
    apply Fin.ext
    change readings mu (saved+j.val) = _
    rw [image,eq]
    have early : saved+j.val < stat.header := by have := j.isLt; omega
    simp only [Inputs.image,ite_eq_right (show ¬(stat.header ≤ saved+j.val ∧ saved+j.val < stat.header+13) by omega)]
    rw [show pw (saved+j.val) = readings m (saved+j.val) from by
      simp [pw,CubePowers.image,show ¬a.powerBase ≤ saved+j.val by omega]]
    exact congrArg Fin.val (copy j)
  have dynEq : DeclarationBits.layout a.n stat.d stat.cap stat.header (saved+1+geometry.length)
      dyn.dense dyn.totals = dyn := by
    simp [DeclarationBits.layout,dyn,Inputs.decoder,axes,profile]
  have hw : 0 < w := by by_contra! hz; have h := room.small; simp [Nat.eq_zero_of_le_zero hz] at h
  have hHead : stat.header+12 < 2^w := by
    have hb := fit.bank
    change stat.header+13+2*stat.entries+stat.a < _ at hb
    omega
  have roomTotals : dyn.totals+(a.n+1) ≤ 2^w := by rw [← axes]; exact fit.bank.le
  have disjoint : dyn.dense+dyn.entries ≤ dyn.totals := by
    change stat.header+13+stat.entries+stat.entries ≤ stat.header+13+2*stat.entries
    omega
  have dhead : dyn.header+5 < dyn.totals := by
    change stat.header+5 < stat.header+13+2*stat.entries
    omega
  have good := DeclarationBits.program_from_copy decl geometry claims pad stat.header saved dyn.dense dyn.totals
    pub mac u mu actual hw (dynEq ▸ room) (dynEq ▸ frame) (by have := fit.primary; omega)
    hHead roomTotals (.inl (dynEq ▸ disjoint)) (.inl dhead) sumRoom
  rw [dynEq] at good
  apply good.mono le_rfl Iff.rfl
  rintro z ⟨out,coord,rows,sums⟩
  have exMem : z.mem = powerHeaderImage a saved (readings m) := by
    rw [out,image,eq]
    rfl
  obtain ⟨operands,h0,h1⟩ := loaded_of_powerHeader a (readings pub) saved (readings m) loaded axes bc powerPtr before
  exact ⟨exMem,exMem ▸ operands,exMem ▸ h0,exMem ▸ h1,coord,rows,sums⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksTeams

/-! # All native vertex reads on one complete routed field assignment

Each directory rank is the corresponding entry of the actual team traversal.
Its visit uses the physical packet-bank address and the assignment recovered
from the routed words. Multiplying these addressed entries recovers exactly
the cube factor in the fully opened field path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical BigOperators

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "path" => Prod.snd (V.read R raw)

/-- Packets and vertices in the exact order of this team's native triple directory. -/
noncomputable def teamPairs (team : Fin (R+1)) :=
  CubeVisits.teamList axis L.blocks (V.owners R raw.1.1) team

/-- Physical lookup on the actual local directory ordinal. -/
noncomputable def teamVisit (packetBase : ℕ) (team : Fin (R+1)) (j : Fin (V.teamPairs R raw team).length) :
    Visit L.dimension L.bitWidth L.copies L.alternatives L.supply :=
  let pv := (V.teamPairs R raw team).get j
  V.visit R raw packetBase pv.1 pv.2

/-- Every lookup in the emitted directory has its true selector and incident
wire words in the team's memory after a successful owned-group traversal. -/
theorem team_banks (packetBase singleBase : ℕ) (m : Memory w) (team : Fin (R+1))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=team → (V.bankData R raw packetBase singleBase).Holds m x)
    (j : Fin (V.teamPairs R raw team).length) :
    let z := V.teamVisit R raw packetBase team j
    VertexAt m z.base z.selector z.vertex z.ends z.supply :=
  V.visit_of_owned R raw packetBase singleBase m team views _ _
    ((CubeVisits.mem_teamList ..).mp (List.get_mem (V.teamPairs R raw team) j))

/-- The actual assigned scalar of a local directory position. -/
noncomputable def teamEntry (packetBase : ℕ) (team : Fin (R+1)) (j : Fin (V.teamPairs R raw team).length) : F :=
  L.table ((V.teamPairs R raw team).get j).1 ((V.teamVisit R raw packetBase team j).entry D)

/-- The product of all true local directory reads over all teams is precisely
the assigned cube product, permitting packet-dependent scalar tables. -/
theorem team_entries (packetBase : Fin (R+1) → ℕ) :
    (∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R raw t).length, V.teamEntry R raw (packetBase t) t j) =
      cubeTermWeight L.table (fun _ _ => 1) path.2 := by
  let factor (pv : Packet L.dimension L.alphabet L.blocks × Vertex (L.dimension+1)) :=
    (packetNetwork D L.bitWidth L.supply (path.2.2.2.1 pv.1)).read (packetTables (L.table pv.1) D (path.2.2.2.1 pv.1))
      (path.2.2.2.2 pv.1) (path.2.2.1 pv.1) pv.2
  calc
    _ = ∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R raw t).length, factor ((V.teamPairs R raw t).get j) :=
      Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun j _ =>
        V.visit_value R raw (packetBase t) _ _
    _ = ∏ pv, factor pv := CubeVisits.team_product axis L.blocks (V.owners R raw.1.1) factor
    _ = _ := by rw [Fintype.prod_prod_type,cubeTermWeight,one_mul]; rfl

/-- Each complete raw path carries the sparse host value times precisely the
entries of the addressed team vertex directories. -/
theorem pathValue_team_entries (x : Ports bits) (packetBase : Fin (R+1) → ℕ) :
    S.pathValue L x path (V.read R raw).1 =
      S.hostValue L x path (V.read R raw).1 *
        ∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R raw t).length, V.teamEntry R raw (packetBase t) t j := by
  rw [V.team_entries R raw packetBase,FieldSiteDirectory.pathValue]

end FiniteDiagonal.FieldRawLayout

namespace FiniteDiagonal.FieldPacketPlan

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical Diagonal
open scoped Classical

variable {D m d : ℕ} {P : Type*} {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) [DecidableEq N.Edge] (cell : N.Site → Cell)
  (recv : A → Cell) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (hcs : cs.toFinset = Finset.univ) (cube : FixedCube F) (hd : 0 < d)
  {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv dataWidth W M (d^(cube.pred+1)))

/-- Every local read in the deterministically balanced public plan uses the scalar
table of the selected finite cube identity. The same installed deck serves all packets. -/
theorem publicPlan_table (p : Packet cube.pred d (blocksFor W (cube.h*cube.b) (d^(cube.pred+1)))) :
    (publicPlan N cell recv dataWidth ord cs hcs cube hd budget).table p = cube.table := rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedSiteWiring

/-! # The true processor literal used by the enriched parse network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP

variable {pc reg operands routines R r w a : ℕ}

/-- The original literal field after the two compact cut lengths. It contains
the startup row's actual address, sorter block size, program-specific registers,
public operands, packet advice and all remaining literal bits. -/
def SiteData.enrichedFree (data : SiteData R r reg operands w a) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc reg operands routines) (n ec link : ℕ) :
    Fin (R+1) → Fin r → Fin (setupWidth (w+1) n+(prefixCapacity r operands reg w n+1+a)) → Bool :=
  fun u j => entryTail (w+1) n
    (j.val*entryStride physical (w+1) n (prefixCapacity r operands reg w n+1+a) R link)
    (2^ec) (data.siteBits P n ec u j)

/-- The native RAM's sorter and the enriched private verifier use identical
wiring with these tails, for every packet placement and every later pin. -/
theorem wiringWith_enriched (data : SiteData R r reg operands w a) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc reg operands routines) (k pins link ec : ℕ)
    (fit : fitsWith physical reg operands r w a R link (k+1) ec) :
    wiringWith physical P data pins link (k+1) ec fit =
      Diagonal.CellEntries.SewnTape.wiring (regs := reg) (w := w) (ec := ec) (width := w+1)
        physical fit (data.enrichedFree physical P (k+1) ec link) pins := rfl

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryLiteralFits

/-! # Width of the true history counts and hardwired public scalar literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open CellSparse CellSparse.Packet Packing.Inherited FrozenTape LiveWords SiteWords
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0187 (factor_fields small_list)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0288 (group reportAtoms rowAtoms)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0385 (roster_sum box_sum)

variable {a C cap w d t : ℕ} {R B U V E Orig : Type}

private def scalarBound {A : Type} (w : ℕ) : Atom A C → Prop
  | .literal n => n<2^w
  | _ => True

private theorem group_bound {A K X : Type} (xs : List X) (own : X → K) (f : X → List (Atom A C))
    (ok : ∀ i ∈ xs, ∀ z ∈ f i, scalarBound w z) :
    ∀ z ∈ group xs own f, scalarBound w z.2 := by
  intro z hz
  obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact ok i hi v hv

/-- Only the known-box natural words and the report-list arities enter the fixed
scalar literals. Dynamic site, count, and record pins require no literal width premise. -/
theorem LiveWords.Template.literal_fits {s : ℕ} {I : Type} (T : Template E I Orig s C)
    (boxes : ∀ i n, n ∈ boxWords (T.boxes i) → n<2^w)
    (rep : ∀ c, (T.reports c).length<2^w) (vector : ∀ c r, r∈T.reports c → r.length<2^w) :
    ∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2=.literal n → n<2^w := by
  have ok : ∀ z ∈ T.atoms, scalarBound w z.2 := by
    simp only [Template.atoms,List.forall_mem_append]
    refine ⟨⟨⟨⟨group_bound _ _ _ ?_,group_bound _ _ _ ?_⟩,group_bound _ _ _ ?_⟩,group_bound _ _ _ ?_⟩,
      group_bound _ _ _ ?_⟩
    · simp [scalarBound]
    · intro i _ v hv
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hv
      exact boxes i n hn
    · simp [scalarBound]
    · intro i _ v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      trivial
    · intro c _ z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · exact rep c
      · obtain ⟨r,hr,hz⟩ := List.mem_flatMap.mp rest
        rcases List.mem_cons.mp hz with rfl | h
        · exact vector c r hr
        · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
          trivial
  intro i n hn
  have hb := ok _ (List.getElem_mem i.isLt)
  rwa [hn] at hb

/-- Literal widths of public box words follow from the factor fields and the
one-copy factor count. The proof has no premise on the opaque delivered data. -/
theorem known_words_fit (xs : List (Source.Box Orig)) {bound : ℕ}
    (small : bound<2^w) (three : 3<2^w)
    (known : ∀ fs, Sum.inl fs∈xs → fs.length ≤ bound ∧ ∀ f∈fs, FactorFields f bound) :
    ∀ n ∈ boxWords xs, n<2^w := by
  intro n hn
  obtain ⟨part,hm,member⟩ := List.mem_flatMap.mp hn
  obtain ⟨b,hb,part_eq⟩ := List.mem_map.mp hm
  subst part
  cases b with
  | inr i => cases member
  | inl fs =>
    obtain ⟨hlen,hfields⟩ := known fs hb
    exact (small_list factor fs hlen (fun f hf => factor_fields f (hfields f hf)) n member).trans_lt
      (max_lt three small)

namespace History

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem total_le {n C : ℕ} (own : Fin n → Fin C) (weights : Fin n → ℕ) (c : Fin C) :
    total own weights c ≤ ∑ i, weights i :=
  Finset.sum_le_sum (fun i _ => by split <;> simp)

/-- Every real and skipped cell fits both list-count words once the global
physical box count and the total frozen and final row-slot count fit. -/
theorem cell_counts_fit (boxRoom : (∑ i, (boxes i).length) < 2^w)
    (rowRoom : S.rows.length+L.rows.length < 2^w) (c : Fin (C+1)) :
    ((G₀).cellBoxes c).length<2^w ∧ ((G₀).cellRecords c).length<2^w := by
  let owner := cellOf S L x y cells
  let vals := fun i : Fin (roster a S L).length => scalarArgs (cap := cap) S L x y off box ((roster a S L).get i)
  let D := (T₀).directory owner args vals
  change (D.cellBoxes c).length < _ ∧ ((D.regroup (anchor S L x y)).cellRecords c).length < _
  rw [D.regroup_counts _ rfl (anchored S L x y cells) c]
  constructor
  · change ((owned c owner (List.finRange _)).flatMap (T₀).boxes).length < _
    rw [←merged_length]
    apply (total_le owner _ c).trans_lt
    rwa [box_sum S L boxes sh lh priv rep List.length rfl]
  · change ((owned c owner (List.finRange _)).flatMap D.rows).length < _
    rw [←merged_length]
    apply (total_le owner _ c).trans_lt
    have len (i) : (D.rows i).length = (format (a := a) S L sh lh ((roster a S L).get i)).length := List.length_map ..
    simp only [len]
    rw [roster_sum S L (fun v => (format S L sh lh v).length)]
    simpa [format,List.map_const'] using rowRoom

/-- Literal-fit specialization at the actual chronological site roster; padded row
slots emit no box literals of their own. -/
theorem literal_fits (known : ∀ i n, n ∈ boxWords (boxes i) → n<2^w)
    (reports : ∀ c, (rep c).length<2^w) (vectors : ∀ c r, r∈rep c → r.length<2^w) :
    ∀ i : Fin (T₀).atoms.length, ∀ n, (T₀).atoms[i.val].2=.literal n → n<2^w := by
  apply (T₀).literal_fits _ reports vectors
  intro i n hn
  change n ∈ boxWords (((roster a S L).get i).elim boxes (fun _ => [])) at hn
  cases e : (roster a S L).get i with
  | inl v => rw [e] at hn; exact known v n hn
  | inr v => rw [e] at hn; simp [boxWords] at hn

end History
end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalTieSewn

/-! # Live final binding slots on the actual sewn endpoint directory

Internal occupation comes from the returned route, independently of its
cable widths. The extra four-slot rectangle uses the same exterior probe as
the exported endpoint and width fields. Grouped exterior ports fill their
entire static rectangle. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening Shortening.PublicCapacity Cover Cover.AddressCircuit PackedHistoryCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0333 (routed)

/-- Occupied exterior probes are precisely the stable ordinals of true cables. -/
theorem exterior_present (p : Params) (hp : p.Valid) (i : Fin p.slots) :
    (p.record i).live = true ↔ i ∈ Set.range (p.ordinal hp) := by
  have row := FourSlot.row_live_iff hp.block hp.small (by omega : p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link)
    hp.room (p.key i)
  constructor
  · intro active
    obtain ⟨c,he⟩ := row.mp active
    refine ⟨c,(FourSlot.slotOrdinal _ _).symm.injective ?_⟩
    exact ((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans he
  · rintro ⟨c,rfl⟩
    exact row.mpr ⟨c,((FourSlot.slotOrdinal _ _).symm_apply_apply _).symm⟩

/-- Fixed pin of each occupied endpoint of the combined terminal cable table. -/
def sewnPresent {old : ℕ} {σ : Type*} (p : Params) (occupied : Fin old → σ) (i : Fin (old+p.slots)) : σ ⊕ Bool :=
  (finSumFinEquiv.symm i).elim (fun j => .inl (occupied j)) (fun j => .inr (p.record j).live)

/-- The complete live incidence flag on the actual combined sparse fields. -/
theorem sewn_present {old : ℕ} {σ γ E : Type*} [Fintype σ] [Fintype γ] (p : Params) (hp : p.Valid)
    (edgeID : E ↪ Fin old) (occupied : Fin old → σ) (source : Frame γ σ) (x : γ → Bool)
    (h : ∀ i, source.eval x (occupied i) = true ↔ i ∈ Set.range edgeID) (i : Fin (old+p.slots)) :
    (withSewnFields source).eval x (sewnPresent p occupied i) = true ↔
      i ∈ Set.range (mergedEdges p hp edgeID) := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl j =>
    simp only [withSewnFields,Frame.subst_eval,constants_eval,sewnPresent,Equiv.symm_apply_apply,Sum.elim_inl,h]
    constructor
    · rintro ⟨e,rfl⟩; exact ⟨.inl e,rfl⟩
    · rintro ⟨e,he⟩
      cases e with
      | inl e => exact ⟨e,Sum.inl.inj (finSumFinEquiv.injective he)⟩
      | inr c =>
        have falseEq : (Sum.inr (p.ordinal hp c) : Fin old ⊕ Fin p.slots) = .inl j := finSumFinEquiv.injective he
        cases falseEq
  | inr j =>
    simp only [withSewnFields,Frame.subst_eval,constants_eval,sewnPresent,Equiv.symm_apply_apply,Sum.elim_inr,
      id_eq,exterior_present p hp]
    constructor
    · rintro ⟨c,rfl⟩; exact ⟨.inr c,rfl⟩
    · rintro ⟨e,he⟩
      cases e with
      | inr c => exact ⟨c,Sum.inr.inj (finSumFinEquiv.injective he)⟩
      | inl e =>
        have falseEq : (Sum.inl (edgeID e) : Fin old ⊕ Fin p.slots) = .inr j := finSumFinEquiv.injective he
        cases falseEq

/-- Every grouped exterior port has a live row, including its zero-use fiber. -/
theorem grouped_port_present (p : Params) (j : Fin ((p.R+1)*p.sites)) :
    (true = true) ↔ j ∈ Set.range (finProdFinEquiv.toEmbedding : FreeBlock p.R p.sites ↪ _) :=
  ⟨fun _ => ⟨finProdFinEquiv.symm j,finProdFinEquiv.apply_symm_apply j⟩,fun _ => rfl⟩

/-- Pin of the cable occupancy returned by the actual retained route computation. -/
def routePresent {q d V E w b : ℕ} {Move : Type*} (i : Fin E) : TerminalCells.Wires Move q d V E w b :=
  routed (.inl (i,.inl ()))

/-- The original occupancy bits remain available through the true terminal allocation frame. -/
theorem route_present {D q d w C b : ℕ} {P K σ : Type*} {I : Type} {bits : P → ℕ} [Fintype σ] [Fintype I]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L) {s : Shape}
    (rows : Rows s N.layout) (dummy : Fin s.edges → N.layout.Site)
    (route : Frame σ (RouteRows.Pins (allowedMoves I L) q (d+1) s.sites s.edges w))
    (aux : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (ready : RouteRows.Ready enum N r rows dummy (route.eval x)) (i : Fin s.edges) :
    (TerminalCells.boundFrame enum number cf route aux).eval x (routePresent i) = true ↔ i ∈ Set.range rows.edge := by
  simpa only [TerminalCells.boundFrame,routePresent,routed,Frame.subst_eval,constants_eval,Sum.elim_inl,
    Frame.withInput_eval_inl,parallelFrame_eval_inl] using ready.present i

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnGridSourceImage

/-! # Exact old-lane coverage and maximal row image of the joined physical sewing operand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork (Frame)

/-- A gate-free join transfers the disjoint complete cover of the two mathematical
rosters to the filtered lists of actual positive descriptors at each site. -/
theorem joinFrame_cover {σ : Type} [Fintype σ] {l r w old next : ℕ}
    (a : Frame σ (Pin l w)) (b : Frame σ (Pin r w)) (x : σ → Bool) (v : ℕ)
    (xs ys : List Interval) (read : Fin old → Option (Fin next))
    (one : Covers (xs++ys) read ∧ (xs++ys).Pairwise Interval.Separate)
    (pre : (siteRuns v (list (a.eval x))).Perm (xs.filter fun p => decide (0<p.width)))
    (post : (siteRuns v (list (b.eval x))).Perm (ys.filter fun p => decide (0<p.width))) :
    let rows := siteRuns v (list ((joinFrame a b).eval x))
    Covers rows read ∧ UniqueCover old rows := by
  intro rows
  let pos := fun p : Interval => decide (0<p.width)
  have eq : rows.Perm ((xs++ys).filter pos) := by
    dsimp only [rows]
    rw [joinFrame_siteRuns,List.filter_append]
    exact pre.append post
  have cov := one.1.keep_positive
  have full : Covers rows read := by
    refine ⟨fun p hp => cov.oldFit p (eq.subset hp),fun p hp => cov.newFit p (eq.subset hp),
      fun p hp => cov.agrees p (eq.subset hp),?_⟩
    intro k
    obtain ⟨p,hp,j,hj,he⟩ := cov.covers k
    exact ⟨p,eq.symm.subset hp,j,hj,he⟩
  have sep : rows.Pairwise Interval.Separate := (eq.pairwise_iff fun h k hk hl => h k hl hk).mpr (one.2.filter _)
  exact ⟨full,full.unique_index sep⟩

end Packing.SewnField.Fragment

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "piece₀" => fragment G hV count N h hg oldEdge oldPort edge port v

local notation "wires" => Finset.univ.toList.map (wireInterval N groupLane h.bundle (fun _ : FreeBlock R V => g)
  owner oldEdge oldPort edge port v)
local notation "copyList" => copyRoster G hV count N h hg oldEdge oldPort edge port v
local notation "roster" => siteRoster G hV count N h hg oldEdge oldPort edge port v

variable (small : blockWidth (r*n) V ≤ link)
local notation "portRows" => Finset.univ.toList.flatMap (fun a : Attached N v =>
  List.map (atOffset (portStart N oldEdge oldPort v a)) (copyIntervals copies g (copyList small a)))
local notation "positive" => (fun q : Interval => decide (0 < Interval.width q))
variable {σ : Type} [Fintype σ] {left right w : ℕ} (wireFrame : Frame σ (Fragment.Pin left w))
    (portFrame : Frame σ (Fragment.Pin right w)) (x : σ → Bool) (siteID : ℕ)
local notation "input" => Frame.eval (Fragment.joinFrame wireFrame portFrame) x
local notation "site" => Fragment.siteRuns siteID (Fragment.list input)

/-- The two physical gate images combine to give the exact set of original ordinals at
this site, with a unique physical row index for each lane. All actual source ranges fit
and agree with the true sewn map, including clamps and retained cable loops. -/
theorem joined_source_image
    (wireImage : (Fragment.siteRuns siteID (Fragment.list (wireFrame.eval x))).Perm ((wires).filter positive))
    (portImage : (Fragment.siteRuns siteID (Fragment.list (portFrame.eval x))).Perm ((portRows).filter positive))
    : Covers site read₀ ∧ Fragment.UniqueCover (incoming N v) site := by
  exact Fragment.joinFrame_cover wireFrame portFrame x siteID wires portRows read₀
    (siteRoster_partition G hV count N h hg oldEdge oldPort edge port v small) wireImage portImage

/-- The emitted maximal staging rows of this actual joined source are the canonical
intervals of the genuine exterior-sewn site map. -/
theorem joined_maximal_image
    (wireImage : (Fragment.siteRuns siteID (Fragment.list (wireFrame.eval x))).Perm ((wires).filter positive))
    (portImage : (Fragment.siteRuns siteID (Fragment.list (portFrame.eval x))).Perm ((portRows).filter positive))
    (fit : ∀ a ∈ Fragment.list input, 0 < a.run.width → a.Fits w) :
    Fragment.siteRuns siteID (Fragment.list ((Fragment.maximal (left+right) w).eval input)) = intervals read₀ := by
  have data := joined_source_image G hV count N h hg oldEdge oldPort edge port v small wireFrame portFrame x siteID wireImage portImage
  exact Fragment.maximal_siteRuns_of_cover _ fit siteID _ data.1 data.2

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end
