module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0374
public import OAI.Computability.BorderVNP.PlaneProof.S0224
public import OAI.Computability.BorderVNP.PlaneProof.S0347
public import OAI.Computability.BorderVNP.PlaneProof.S0365
public import OAI.Computability.BorderVNP.PlaneProof.S0158

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedRun

/-! # Complete traversal and publication of the owned vertex directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM

/-- Vertices written for a strict endpoint role in one ordered symbol row. -/
def strictVertices (n d blocks : ℕ) := (2*blocks*(d.choose 2)^n)*2^n

/-- The number of vertex records belonging to the first `q` endpoint views of
this team's public traversal. -/
def vertexPrefix (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (n blocks q : ℕ) :=
  ∑ k ∈ Finset.range q, if owner (k/l.d) = l.teamID ∧ k/l.d ≠ k%l.d
    then strictVertices n l.d blocks else 0

/-- All counts and writes of the full owned-group evaluator, including initialization
from field 78 and publication of the computed vertex count in field 46. -/
theorem ownedGroups_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (n blocks b h K s : ℕ) (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ)
    (bits : ℕ → List Bool) (I : ℕ → Memory w → Prop) (base : ℕ) (r : Bank w) (m : Memory w)
    (fit : l.Fits w) (hf : readings pub 0 = l.frame) (start : I 0 m)
    (inventory : ∀ q mu, I q mu → l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = owner g)
    (skip : ∀ q < l.d*l.d, owner (q/l.d) ≠ l.teamID → ∀ mu, I q mu → I (q+1) mu)
    (visit : ∀ q < l.d*l.d, owner (q/l.d) = l.teamID → ∀ u mu, I q mu →
      readings u 7 = base+3*vertexPrefix l owner n blocks q →
      TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu) →
      TraceRun pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s)
        u mu (bits q) (cost q) (fun t mt =>
          I (q+1) mt ∧ readings t 7 = readings u 7 +
            (if q/l.d = q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
            readings t 22 = q ∧ readings t 23 = l.d*l.d)) :
    let N := l.d*l.d
    let count := vertexPrefix l owner n blocks N
    TraceRun pub mac (ownedGroups n b h K s) r m (choices l owner bits) (4+(ticks l owner cost+11))
      (fun t mt => readings t 7 = base+3*count ∧
        ∃ pre : Memory w, I N pre ∧ mt = publishVertexCount pre l.frame count) := by
  let J (q : ℕ) (p : Word w) (mu : Memory w) :=
    I q mu ∧ p.val = base+3*vertexPrefix l owner n blocks q
  have frameFit : l.frame+78 < 2^w := by have := fit.frameFit; omega
  have ptr := (inventory 0 m start).2.1
  have init := startVertices_run pub mac r m l.frame base hf frameFit ptr
  have stage (u : Bank w) (mu : Memory w) (hu : readings u 7 = base ∧ mu = m) :
      TraceRun pub mac (scan (strictRole n b h K s) (diagonalRole n b h K s)) u mu
        (choices l owner bits) (ticks l owner cost) (fun t mt =>
          J (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d) := by
    obtain ⟨hu,rfl⟩ := hu
    have initial : J 0 (u 7) mu := ⟨start,by simpa [vertexPrefix,readings] using hu⟩
    have publicWords q p mu' (hj : J q p mu') :
        l.Fields (readings mu') ∧ ∀ g < l.d, readings mu' (l.ownerBase+g) = owner g :=
      ⟨(inventory q mu' hj.1).1,(inventory q mu' hj.1).2.2⟩
    have miss (q : ℕ) (hq : q < l.d*l.d) (ho : owner (q/l.d) ≠ l.teamID) p mu' (hj : J q p mu') : J (q+1) p mu' := by
      refine ⟨skip q hq ho mu' hj.1,?_⟩
      simpa [vertexPrefix,Finset.sum_range_succ,ho] using hj.2
    have work (q : ℕ) (hq : q < l.d*l.d) (ho : owner (q/l.d) = l.teamID)
        (v : Bank w) (mv : Memory w) (hj : J q (v 7) mv)
        (ready : TeamRowPrepare.ReadyRow l (readings mv) q (.ofWords v mv)) :
        TraceRun pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s)
          v mv (bits q) (cost q) (Next l J q) := by
      apply (visit q hq ho v mv hj.1 hj.2 ready).mono le_rfl
      rintro z mz ⟨hi,h7,h22,h23⟩
      refine ⟨⟨hi,?_⟩,h22,h23⟩
      change readings z 7 = _
      have cur : readings v 7 = _ := hj.2
      by_cases hd : q/l.d = q%l.d <;>
        simp [h7,cur,vertexPrefix,Finset.sum_range_succ,ho,hd,Nat.mul_add,Nat.add_assoc]
    exact scan_run pub mac _ _ l owner cost bits J u mu fit hf initial publicWords miss work
  let N := l.d*l.d
  let count := vertexPrefix l owner n blocks N
  let post (t : Bank w) (mt : Memory w) := readings t 7 = base+3*count ∧
    ∃ pre : Memory w, I N pre ∧ mt = publishVertexCount pre l.frame count
  have next (u : Bank w) (mu : Memory w) (hu : readings u 7 = base ∧ mu = m) :=
    (stage u mu hu).seq (Q := post) (fun v mv hv =>
      (finishVertices_run pub mac v mv l.frame base count hf frameFit
        (inventory N mv hv.1.1).2.1 hv.1.2).mono le_rfl
          (fun t mt ht => ⟨ht.1.trans hv.1.2, mv,hv.1.1,ht.2⟩))
  simpa only [ownedGroups,Code.block,List.nil_append,List.append_nil,N,count,post]
    using init.seq next

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingBanksFold

/-! # Owned bank readback at the end of the complete native team-row traversal

For each physical view, the ordered-pair counter reaches its designated row once.
All later rows preserve the completed view, including another side of the same packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical HostAddress TeamRows VPVNP.BurstRAM RoutingISA Tally

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
  (A : Data n l.d blocks b h K s)

/-- Once the ordered-pair cursor has passed an owned view's row, its actual local
input is present. The per-row premise concerns only the genuine scatter's memory
image on its reserved addresses, permitting the vertex directory and tally writes. -/
theorem Data.fold_holds (owner : Fin l.d → ℕ) (step : Fin l.d → Fin l.d → ViewState w → ViewState w)
    (start : ViewState w) (sel cross : Fin l.d → Fin l.d → ℕ) (sep : A.Separate) (hw : 0 < w)
    (row : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step start q.val
      owner p.1 = l.teamID → ∀ a, A.BankWord a →
        (step p.1 p.2 z).mem a = A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) z.mem a)
    (x : View n l.d blocks (h*b)) (owned : owner (x.row A.axis).1 = l.teamID)
    (k : ℕ) (past : (finProdFinEquiv (x.row A.axis)).val < k) (hk : k ≤ l.d*l.d) :
    A.Holds (fold l owner step start k).mem x := by
  let q := finProdFinEquiv (x.row A.axis)
  change q.val < k at past
  induction k with
  | zero => omega
  | succ k ih =>
    let pos : Fin (l.d*l.d) := ⟨k,hk⟩
    let p := finProdFinEquiv.symm pos
    have unfoldRow : fold l owner step start (k+1) =
        if owner p.1 = l.teamID then step p.1 p.2 (fold l owner step start k) else fold l owner step start k := by
      exact fold_succ l owner step start k hk
    rw [unfoldRow]
    by_cases here : q.val = k
    · have same : p = x.row A.axis := by
        have eq : pos = q := Fin.ext here.symm
        rw [show p = finProdFinEquiv.symm pos from rfl,eq,show q = finProdFinEquiv (x.row A.axis) from rfl,
          Equiv.symm_apply_apply]
      rw [same,ite_eq_left owned]
      have matchRow := row pos (by change owner p.1 = l.teamID; rw [same]; exact owned)
      change ∀ a, A.BankWord a → (step p.1 p.2 (fold l owner step start k)).mem a =
        A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) (fold l owner step start k).mem a at matchRow
      rw [same] at matchRow
      exact A.holds_of_words matchRow x (A.row_hits sep hw _ _ _ x)
    · have old := ih (by omega) (by omega)
      by_cases visit : owner p.1 = l.teamID
      · rw [ite_eq_left visit]
        exact A.holds_of_words (row pos visit) x (A.row_keeps sep hw p.1 p.2 _ _ _ x old)
      · rw [ite_eq_right visit]
        exact old

/-- The final memories of the native team folds supply both actual endpoint banks of
the padded host, uniformly across singleton bits and packet demand words. -/
theorem Data.fold_endBanks {Team : Type*} (group : Fin l.d → Team) (number : Team → ℕ)
    (pack singles : Team → ℕ) (step : Team → Fin l.d → Fin l.d → ViewState w → ViewState w)
    (start : Team → ViewState w) (sel cross : Team → Fin l.d → Fin l.d → ℕ) (hw : 0 < w)
    (sep : ∀ t, (A.atTeam pack singles t).Separate)
    (row : ∀ t (q : Fin (l.d*l.d)), let p := pairAt l.d q
      let z := fold {l with teamID := number t} (number ∘ group) (step t) (start t) q.val
      number (group p.1) = number t → ∀ a, (A.atTeam pack singles t).BankWord a →
        (step t p.1 p.2 z).mem a = (A.atTeam pack singles t).rowMem p.1 p.2 (sel t p.1 p.2) (cross t p.1 p.2) z.mem a) :
    EndBanks A.axis group pack singles
      (fun t => readings (fold {l with teamID := number t} (number ∘ group) (step t) (start t) (l.d*l.d)).mem)
      (fun q => A.value q.1.val q.2) A.demand K s := by
  apply A.endBanks_of_views hw
  intro t x owned
  exact (A.atTeam pack singles t).fold_holds (l := {l with teamID := number t}) (number ∘ group) (step t)
    (start t) (sel t) (cross t) (sep t) hw (row t) x (congrArg number owned) _ (finProdFinEquiv (x.row A.axis)).isLt le_rfl

/-- Fold the concrete strict and diagonal store images themselves. Each returned team
memory has all the physical singleton and packet endpoint words, independently of its
initial memory and the native source cursor positions. -/
theorem Data.scatter_endBanks {Team : Type*} (group : Fin l.d → Team) (number : Team → ℕ)
    (pack singles : Team → ℕ) (start : Team → ViewState w) (sel cross : Team → Fin l.d → Fin l.d → ℕ)
    (hw : 0 < w) (sep : ∀ t, (A.atTeam pack singles t).Separate) :
    let step t g f (z : ViewState w) := {z with mem := (A.atTeam pack singles t).rowMem g f (sel t g f) (cross t g f) z.mem}
    EndBanks A.axis group pack singles
      (fun t => readings (fold {l with teamID := number t} (number ∘ group) (step t) (start t) (l.d*l.d)).mem)
      (fun q => A.value q.1.val q.2) A.demand K s := by
  intro step
  exact A.fold_endBanks (l := l) group number pack singles step start sel cross hw sep (fun _ _ _ _ _ => rfl)

/-- The native ordered-row program has a complete positive trace, with its prescribed
private choices, whose output memory contains every owned physical input. The inventory,
role runs and row-word equality are needed only at the genuine reached prefix states. -/
theorem Data.scan_views (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (owner : Fin l.d → ℕ) (cost : ℕ → ℕ) (bits : ℕ → List Bool)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (r : Bank w) (m : Memory w)
    (fit : l.Fits w) (hf : readings pub 0 = l.frame)
    (inventory : ∀ q, let z := fold l owner step ⟨readings r 7,m⟩ q
      l.Fields (readings z.mem) ∧ ∀ g : Fin l.d, readings z.mem (l.ownerBase+g.val) = owner g)
    (role : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step ⟨readings r 7,m⟩ q.val
      let next := step p.1 p.2 z
      owner p.1 = l.teamID → ∀ u : Bank w, readings u 7 = z.out →
        TeamRowPrepare.ReadyRow l (readings z.mem) q.val (.ofWords u z.mem) →
        Owned.TraceRun pub mac (if p.1 = p.2 then diagonal else strict) u z.mem (bits q.val) (cost q.val)
          (fun t mt => readings t 7 = next.out ∧ mt = next.mem ∧ readings t 22 = q.val ∧ readings t 23 = l.d*l.d))
    (sel cross : Fin l.d → Fin l.d → ℕ) (sep : A.Separate) (hw : 0 < w)
    (row : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step ⟨readings r 7,m⟩ q.val
      owner p.1 = l.teamID → ∀ a, A.BankWord a →
        (step p.1 p.2 z).mem a = A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) z.mem a) :
    Owned.TraceRun pub mac (scan strict diagonal) r m (choices l (wordOwner owner) bits)
      (ticks l (wordOwner owner) cost) (fun _ mt => ∀ x : View n l.d blocks (h*b),
        owner (x.row A.axis).1 = l.teamID → A.Holds mt x) := by
  apply (scan_fold pub mac strict diagonal l owner cost bits step r m fit hf inventory role).mono le_rfl
  intro _ _ post x own
  rw [post.2.1]
  exact A.fold_holds owner step _ sel cross sep hw row x own _ (finProdFinEquiv (x.row A.axis)).isLt le_rfl

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowRole

/-! # Combining the genuine local initialization with the guarded role traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube OwnedRowSetup

/-- Words unaffected by a complete role tally. Its only mutable intervals
are the temporary subtotal and the consecutive descriptor and digit scratch. -/
def Protected (n h actual descriptor x : ℕ) : Prop :=
  (x < actual ∨ actual+(n+1) ≤ x) ∧ (x < descriptor ∨ descriptor+8+h ≤ x)

/-- A complete verified row restores all three caller cursors and the physically
recomputed row. All data outside its two temporary reservations survives. -/
structure Return {n : ℕ} (h actual descriptor : ℕ) (r : Reg → ℕ) (m : ℕ → ℕ)
    (values : Fin (n+1) → ℕ) (z : NatState) : Prop where
  vertex : z.reg 7 = r 7
  cursor : z.reg 22 = r 22
  bound : z.reg 23 = r 23
  row : ∀ j : Fin (n+1), z.mem (actual+j.val) = values j
  outside : ∀ x, Protected n h actual descriptor x → z.mem x = m x

private theorem keptTest {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {c : Code}
    {r : Bank w} {m : Memory w} {cost : ℕ} {ok : Prop} {P : NatState → Prop}
    (ret : TestRun pub mac c r m cost ok P) :
    TestRun pub mac c r m cost ok (fun z => P z ∧ ∀ k, c.keeps k = true → z.reg k = readings r k) :=
  ⟨fun good => withKeptRegs (ret.complete good), fun run => ⟨(ret.sound run).1,(ret.sound run).2,
    fun _ hk => congrArg Fin.val (run.keepsReg hk)⟩⟩

/-- A row-major stored public table supplies the exact addressed vector for a
sorted pair, including the diagonal case. -/
theorem atPair_stored {d n base : ℕ} {m : ℕ → ℕ} {rows : Sym2 (Fin d) → Fin (n+1) → ℕ}
    (stored : CubeLengths.StoredRows m base rows) (lo hi : Fin d) (sort : lo ≤ hi)
    (j : Fin (n+1)) : m (atPair base d n lo.val hi.val+j.val) = rows (Sym2.mk lo hi) j := by
  simpa only [CubeLengths.entryOrder_val,ite_eq_left sort,atPair,Nat.add_assoc] using stored lo hi j

/-- Generic concrete sequence for a strict or diagonal role. The only dependent
callback below is the already-implemented native tally body, supplied at its
true cleared physical state. -/
theorem role_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d)
    (b h K s actual claimed : ℕ) (body : Code) (bodyCost : ℕ) (ok : Prop) (values : Fin (n+1) → ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (space : Space l w n b h K s (readings pub 0) actual claimed)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = lo.val) (right : readings r 15 = hi.val)
    (keep : ∀ k : Reg, k = 22 ∨ k = 23 → (Code.seq (setup n b h K s) (.seq clear body)).keeps k = true)
    (pass : ∀ t mt, Cleared l b h K s actual (atPair claimed l.d n lo.val hi.val) (readings r 7)
      i lo hi (.ofWords t mt) →
      (∀ x, Protected n h actual (head l n b h K s) x → readings mt x = readings m x) →
      TestRun pub mac body t mt bodyCost ok (fun z => z.reg 7 = readings r 7 ∧
        (∀ j, z.mem (actual+j.val) = values j) ∧
        ∀ x, Protected n h actual (head l n b h K s) x → z.mem x = readings mt x)) :
    TestRun pub mac (.seq (setup n b h K s) (.seq clear body)) r m
      ((setup n b h K s).slots+(4*(n+1)+1+bodyCost)) ok
      (Return h actual (head l n b h K s) (readings r) (readings m) values) := by
  let hd := head l n b h K s
  let claim := atPair claimed l.d n lo.val hi.val
  have bound := bank_le_head l n b h K s
  have hA := space.beforeClaim
  have hB := space.beforeBank
  have endRoom := space.endRoom
  have setupDet : (setup n b h K s).deterministic = true := by
    have hc := strictChecked_deterministic n b h K s
    change ((setup n b h K s).deterministic && _) = true at hc
    exact (Bool.and_eq_true_iff.mp hc).1
  let P := fun z : NatState => z.reg 7 = readings r 7 ∧ (∀ j : Fin (n+1), z.mem (actual+j.val) = values j) ∧
    ∀ x, Protected n h actual hd x → z.mem x = readings m x
  have test : TestRun pub mac (.seq (setup n b h K s) (.seq clear body)) r m
      ((setup n b h K s).slots+(4*(n+1)+1+bodyCost)) (True ∧ True ∧ ok) P := by
    apply ((setup_run pub mac r m l i lo hi b h K s actual claimed loaded A D space h0 h1 axis left right).asTest setupDet).seq
    rintro u mu ⟨ready,keepM⟩
    apply ((clearReady_run pub mac u mu l i lo hi b h K s actual claim (readings r 7) ready
      (by omega) (by omega)).asTest (by decide)).seq
    rintro v mv ⟨clearState,unchanged⟩
    have same (x : ℕ) (hx : Protected n h actual hd x) : readings mv x = readings m x := by
      rcases hx with ⟨out,area⟩
      exact (unchanged x out).trans (keepM x (area.imp_right (fun _ => by omega)))
    apply (pass v mv clearState same).mono le_rfl Iff.rfl
    rintro z ⟨vertex,rows,rest⟩
    exact ⟨vertex,rows,fun x hx => (rest x hx).trans (same x hx)⟩
  apply (keptTest test).mono le_rfl (by simp)
  rintro z ⟨⟨vertex,rows,rest⟩,ret⟩
  exact ⟨vertex,ret 22 (keep 22 (.inl rfl)),ret 23 (keep 23 (.inr rfl)),rows,rest⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end
