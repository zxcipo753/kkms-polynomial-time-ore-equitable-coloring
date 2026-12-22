module

public import KKMS.FixedChains

@[expose] public section

/-! Section 9.3, Lemma 9.4 (`lem:chain`): Exchange chains for `b ≥ 3`,
clean-start chains with full backwards-reconstruction invariants (for Section 9.7),
and biclique-cleaning chains (`cleanAllBicliques`). -/

namespace KKMS.FixedChainLoop

open SimpleGraph Finset FixedPhase LeafRouting AccessTree FixedOneInacc FixedBalance FixedChains

variable {n r s b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-! ### 1. Saturation, connectedness, and component preservation helpers -/

/-- Any payer `v ∈ D` with `degIn G D v = b` is a solo in every accessible class `k ∈ A`. -/
lemma solo_of_deg_eq_b {V D : Finset (Fin n)} {A : Finset (Fin r)} {S : Fin r}
    {c : Fin n → Fin r} (st : PhaseState G V A S b s c D)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) {v : Fin n} (hvD : v ∈ D) (hdeg : degIn G D v = b)
    {k : Fin r} (hkA : k ∈ A) :
    ∃ p ∈ colorClassOn (V \ D) c k, nbrsIn G (colorClassOn (V \ D) c k) v = {p} := by
  set U := V \ D
  have hsum : degIn G V v = degIn G D v + ∑ j ∈ A, degIn G (colorClassOn U c j) v := by
    have hsplit : degIn G V v = degIn G D v + degIn G U v := by
      have hsub := degIn_sdiff G st.sub v
      change degIn G U v + degIn G D v = degIn G V v at hsub
      omega
    have hfib : degIn G U v = ∑ j ∈ A, degIn G (colorClassOn U c j) v := by
      unfold degIn
      have heq : nbrsIn G U v = (nbrsIn G U v).filter (fun w => c w ∈ A) := by
        ext w; simp only [mem_filter, mem_nbrsIn]
        exact ⟨fun h => ⟨h, st.colA w h.1⟩, fun h => h.1⟩
      rw [heq, ← sum_card_fiberwise_eq_card_filter (s := nbrsIn G U v) (t := A) (g := c)]
      refine sum_congr rfl fun j _ => ?_
      congr 1; ext w; simp [colorClassOn, mem_nbrsIn]; tauto
    omega
  have hdv : degIn G V v ≤ r := hd v (st.sub hvD)
  have hge : ∀ j ∈ A, 1 ≤ degIn G (colorClassOn U c j) v := fun j hj => by
    obtain ⟨w, hw, hvw⟩ := st.contacts v hvD j hj
    exact card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hw, hvw⟩⟩
  have hrest : A.card - 1 ≤ ∑ j ∈ A.erase k, degIn G (colorClassOn U c j) v := by
    calc A.card - 1 = (A.erase k).card := (card_erase_of_mem hkA).symm
      _ = ∑ _j ∈ A.erase k, 1 := by simp
      _ ≤ ∑ j ∈ A.erase k, degIn G (colorClassOn U c j) v :=
        sum_le_sum fun j hj => hge j (mem_of_mem_erase hj)
  have hsplit : ∑ j ∈ A, degIn G (colorClassOn U c j) v =
      degIn G (colorClassOn U c k) v + ∑ j ∈ A.erase k, degIn G (colorClassOn U c j) v :=
    (add_sum_erase A _ hkA).symm
  have h1 : degIn G (colorClassOn U c k) v = 1 := by
    have hk1 := hge k hkA
    have hAb := st.hAb
    have hApos : 1 ≤ A.card := card_pos.mpr ⟨k, hkA⟩
    omega
  obtain ⟨p, hp⟩ := card_eq_one.mp h1
  have hpU : p ∈ colorClassOn U c k := ((mem_nbrsIn G).mp (hp.symm ▸ mem_singleton_self p)).1
  exact ⟨p, hpU, hp⟩

/-- Every vertex of a special component `Q` of `D` (with `Δ(D) ≤ b`) has `degIn G D v = b`,
`nbrsIn G D v = nbrsIn G Q v`, and `Q` is closed and connected in `D`. -/
lemma specialComp_props {D Q : Finset (Fin n)} (hb : 1 ≤ b)
    (hdeg : ∀ x ∈ D, degIn G D x ≤ b) (hQ : IsSpecialComp G D Q b) :
    Q ⊆ D ∧
    (∀ v ∈ Q, nbrsIn G D v = nbrsIn G Q v) ∧
    (∀ v ∈ Q, degIn G D v = b) ∧
    (∀ v ∈ Q, degIn G Q v = b) ∧
    (∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q) ∧
    (∀ x ∈ Q, ∀ y ∈ Q, ReachIn G Q x y) := by
  have hsub : Q ⊆ D := hQ.elim (fun h => h.1) (fun h => h.1)
  have hdegQ : ∀ v ∈ Q, degIn G Q v = b :=
    hQ.elim (fun h => (cliqueComp_closed G hdeg h).1) (fun h => (bicliqueComp_closed G hb hdeg h).2.1)
  have hcl : ∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q :=
    hQ.elim (fun h => (cliqueComp_closed G hdeg h).2.1) (fun h => (bicliqueComp_closed G hb hdeg h).2.2.1)
  have hconn : ∀ x ∈ Q, ∀ y ∈ Q, ReachIn G Q x y :=
    hQ.elim (fun h => (cliqueComp_closed G hdeg h).2.2) (fun h => (bicliqueComp_closed G hb hdeg h).2.2.2)
  have hnbr : ∀ v ∈ Q, nbrsIn G D v = nbrsIn G Q v := fun v hv => by
    ext y; simp only [mem_nbrsIn]
    exact ⟨fun ⟨hyD, hvy⟩ => ⟨hcl v hv y hyD hvy, hvy⟩, fun ⟨hyQ, hvy⟩ => ⟨hsub hyQ, hvy⟩⟩
  refine ⟨hsub, hnbr, fun v hv => by unfold degIn; rw [hnbr v hv]; exact hdegQ v hv, hdegQ, hcl, hconn⟩

omit [DecidableRel G.Adj] in
/-- Removing one vertex from a special component (`b ≥ 3`) leaves a connected remnant. -/
lemma specialComp_erase_connected {D Q : Finset (Fin n)} (hb : 3 ≤ b)
    (hQ : IsSpecialComp G D Q b) (u : Fin n) :
    ∀ x ∈ Q.erase u, ∀ y ∈ Q.erase u, ReachIn G (Q.erase u) x y := by
  rcases hQ with ⟨_, _, hcl⟩ | ⟨_, X, Y, hXY, hU, hXc, hYc, _, _, hall⟩
  · intro x hx y hy
    by_cases hxy : x = y
    · subst y; exact ReachIn.refl hx
    · exact ReachIn.step (ReachIn.refl hx) hy (hcl x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy)
  · have hstep : ∀ (S1 S2 : Finset (Fin n)), Disjoint S1 S2 → S1 ∪ S2 = Q →
        S1.card = b → S2.card = b → (∀ a ∈ S1, ∀ y ∈ S2, G.Adj a y) → u ∉ S2 →
        ∀ x ∈ Q.erase u, ∀ y ∈ Q.erase u, ReachIn G (Q.erase u) x y := by
      intro S1 S2 _ hU' h1c h2c hall' hu2 x hx y hy
      have hS2sub : S2 ⊆ Q.erase u := fun z hz =>
        mem_erase.mpr ⟨fun e => hu2 (e ▸ hz), hU' ▸ mem_union_right _ hz⟩
      have hS1ersub : S1.erase u ⊆ Q.erase u := fun z hz =>
        mem_erase.mpr ⟨(mem_erase.mp hz).1, hU' ▸ mem_union_left _ (mem_of_mem_erase hz)⟩
      obtain ⟨w2, hw2⟩ : S2.Nonempty := card_pos.mp (by omega)
      obtain ⟨w1, hw1⟩ : (S1.erase u).Nonempty := by
        have hpos : 0 < (S1.erase u).card := by
          by_cases hu1 : u ∈ S1
          · rw [card_erase_of_mem hu1]; omega
          · rw [erase_eq_of_notMem hu1]; omega
        exact card_pos.mp hpos
      have hx_cases : x ∈ S1.erase u ∨ x ∈ S2 := by
        rcases mem_union.mp (hU'.symm ▸ mem_of_mem_erase hx) with h | h
        · exact Or.inl (mem_erase.mpr ⟨(mem_erase.mp hx).1, h⟩)
        · exact Or.inr h
      have hy_cases : y ∈ S1.erase u ∨ y ∈ S2 := by
        rcases mem_union.mp (hU'.symm ▸ mem_of_mem_erase hy) with h | h
        · exact Or.inl (mem_erase.mpr ⟨(mem_erase.mp hy).1, h⟩)
        · exact Or.inr h
      rcases hx_cases with hx1 | hx2 <;> rcases hy_cases with hy1 | hy2
      · exact ReachIn.step (ReachIn.step (ReachIn.refl hx) (hS2sub hw2) (hall' x (mem_of_mem_erase hx1) w2 hw2))
          hy (hall' y (mem_of_mem_erase hy1) w2 hw2).symm
      · exact ReachIn.step (ReachIn.refl hx) hy (hall' x (mem_of_mem_erase hx1) y hy2)
      · exact ReachIn.step (ReachIn.refl hx) hy (hall' y (mem_of_mem_erase hy1) x hx2).symm
      · exact ReachIn.step (ReachIn.step (ReachIn.refl hx) (hS1ersub hw1) (hall' w1 (mem_of_mem_erase hw1) x hx2).symm)
          hy (hall' w1 (mem_of_mem_erase hw1) y hy2)
    by_cases huY : u ∈ Y
    · exact hstep Y X hXY.symm (by rw [union_comm, hU]) hYc hXc
        (fun a ha y hy => (hall y hy a ha).symm) (fun huX => Finset.disjoint_left.mp hXY huX huY)
    · exact hstep X Y hXY hU hXc hYc hall huY

omit [DecidableRel G.Adj] in
/-- If `R ⊆ D` is connected and meets a closed set `Q ⊆ D`, then `R ⊆ Q`. -/
lemma subset_of_conn_inter_closed {D R Q : Finset (Fin n)}
    (hRD : R ⊆ D) (hconn : ∀ x ∈ R, ∀ y ∈ R, ReachIn G R x y)
    (hcl : ∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q) {x0 : Fin n} (hx0R : x0 ∈ R) (hx0Q : x0 ∈ Q) :
    R ⊆ Q := by
  intro y hyR
  have hr := hconn x0 hx0R y hyR
  clear hyR
  induction hr with
  | refl _ => exact hx0Q
  | @step p q _ hq hadj ih => exact hcl p ih q (hRD hq) hadj

omit [DecidableRel G.Adj] in
/-- A special component `Q'` of `insert p (D.erase u)` not containing `p` was already a special
component of `D` and does not contain `u`. -/
lemma specialComp_before_step {D Q' : Finset (Fin n)} {u p : Fin n}
    (hQ' : IsSpecialComp G (insert p (D.erase u)) Q' b) (hpnot : p ∉ Q') :
    IsSpecialComp G D Q' b ∧ u ∉ Q' := by
  have hQsub : Q' ⊆ D.erase u := fun x hx => by
    have h1 := hQ'.elim (fun h => h.1) (fun h => h.1) hx
    exact (mem_insert.mp h1).resolve_left (fun e => hpnot (e ▸ hx))
  have hQsubD : Q' ⊆ D := Subset.trans hQsub (erase_subset u D)
  have huNot : u ∉ Q' := fun h => (mem_erase.mp (hQsub h)).1 rfl
  refine ⟨?_, huNot⟩
  rcases hQ' with ⟨_, hcard, hcl⟩ | ⟨_, X, Y, hXY, hU, hXc, hYc, hXi, hYi, hall⟩
  · exact Or.inl ⟨hQsubD, hcard, hcl⟩
  · exact Or.inr ⟨hQsubD, X, Y, hXY, hU, hXc, hYc, hXi, hYi, hall⟩

/-! ### 2. Chain records, loop definition, and invariant -/

/-- One exchange record `(dep, ins, comp)` in a Lemma 9.4 chain. For step 0 `comp = ∅`;
for step `i ≥ 1`, `comp` is the special component `Q_i` containing `prev.ins` and `dep`. -/
structure ChainRec (n : ℕ) where
  dep : Fin n
  ins : Fin n
  comp : Finset (Fin n)
  deriving DecidableEq

/-- Outcome of running a Lemma 9.4 chain. -/
inductive ChainRes (n r : ℕ) where
  | exit (ex : PhaseExit n r) (tree : Option FixedSchedule.CallTree)
  | done (c : Fin n → Fin r) (D : Finset (Fin n)) (hist : List (ChainRec n))

/-- Extract the sole neighbor of `u` in `S`, if `(nbrsIn G S u).card = 1`. -/
def soleNbr (S : Finset (Fin n)) (u : Fin n) : Option (Fin n) :=
  match (nbrsIn G S u).sort (· ≤ ·) with
  | [p] => some p
  | _ => none

lemma soleNbr_eq_some_iff {S : Finset (Fin n)} {u p : Fin n} :
    soleNbr G S u = some p ↔ nbrsIn G S u = {p} := by
  unfold soleNbr
  constructor
  · intro h
    cases hsort : (nbrsIn G S u).sort (· ≤ ·) with
    | nil => rw [hsort] at h; cases h
    | cons a tl =>
      cases tl with
      | nil =>
        rw [hsort] at h; injection h with hap; subst hap
        ext x; rw [← mem_sort (r := (· ≤ ·)), hsort]; simp
      | cons _ _ => rw [hsort] at h; cases h
  · intro h
    have hsort : (nbrsIn G S u).sort (· ≤ ·) = [p] := by rw [h]; simp
    rw [hsort]

/-- Helper predicate for avoiding a specified first continuation when `len = 1`. -/
def avoidOk (avoidFirst : Option (Fin n)) (len : ℕ) (u : Fin n) : Bool :=
  if len = 1 then
    match avoidFirst with
    | some a => decide (u ≠ a)
    | none => true
  else true

/-- Core loop of Lemma 9.4: while `pCur` lies in a special component `Q` of `D`, pick a neighbor `u`
of `pCur` in `Q` whose sole neighbor in current `H` is an unused original member of `H0` (avoiding
`avoidFirst` at the very first continuation `hist.length = 1`), compose the symmetry permutation,
and run `soloExchange`. -/
def chainLoop (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (S H : Fin r) (t : Tree r) (H0 : Finset (Fin n))
    (bal0 : Unit → (Fin n → Fin b) × Option FixedSchedule.CallTree) (avoidFirst : Option (Fin n)) :
    ℕ → (Fin n → Fin r) → Finset (Fin n) → Fin n → Finset (Fin n) → Equiv.Perm (Fin n) →
    List (ChainRec n) → ChainRes n r
  | 0, c, D, _, _, _, hist => ChainRes.done c D hist
  | fuel + 1, c, D, pCur, usedH, perm, hist =>
    match findSpecialCompAt G D b pCur with
    | none => ChainRes.done c D hist
    | some Q =>
      let TH := colorClassOn (V \ D) c H
      let cands := (nbrsIn G Q pCur).sort (· ≤ ·)
      let okCand (u : Fin n) : Bool :=
        avoidOk avoidFirst hist.length u && match soleNbr G TH u with
          | some p => decide (p ∈ H0 \ usedH)
          | none => false
      match cands.find? okCand with
      | none => ChainRes.done c D hist
      | some u =>
        match soleNbr G TH u with
        | none => ChainRes.done c D hist
        | some p =>
          let σ := specialSwapPerm G D Q b pCur u
          let perm' := σ.trans perm
          let balU : Unit → (Fin n → Fin b) × Option FixedSchedule.CallTree := fun () =>
            let res := bal0 (); (res.1 ∘ perm', res.2)
          match soloExchange G V D A hB S H t c u p balU with
          | some (ex, ot) => ChainRes.exit ex ot
          | none =>
            chainLoop V A hB S H t H0 bal0 avoidFirst fuel
              (Function.update c u H) (insert p (D.erase u)) p (insert p usedH) perm'
              (⟨u, p, Q⟩ :: hist)

/-- Pairwise backwards-reconstruction property on adjacent records `(recNext, recPrev)` in a
reverse-chronological chain history `hist`. -/
def ChainRecAdj (D0 H0 U0 : Finset (Fin n)) (c0 : Fin n → Fin r)
    (A : Finset (Fin r)) (H : Fin r) (b : ℕ) (recNext recPrev : ChainRec n) : Prop :=
  let Q := recNext.comp
  let u := recNext.dep
  let pPrev := recPrev.ins
  pPrev ∈ Q ∧ u ∈ Q ∧ G.Adj pPrev u ∧
  Q.erase pPrev ⊆ D0 ∧
  IsSpecialComp G Q Q b ∧
  (∀ k ∈ A.erase H, degIn G (colorClassOn U0 c0 k) u = 1) ∧
  (∀ k ∈ A.erase H, degIn G (colorClassOn U0 c0 k) pPrev = 1) ∧
  nbrsIn G H0 u = {pPrev, recNext.ins} ∧
  nbrsIn G D0 u = nbrsIn G (Q.erase pPrev) u ∧
  nbrsIn G D0 pPrev = insert recPrev.dep (nbrsIn G Q pPrev) ∧
  (IsBicliqueComp G Q Q b → ∀ y ∈ nbrsIn G D0 u, nbrsIn G D0 y = nbrsIn G Q pPrev) ∧
  pPrev ≠ recNext.ins ∧ recPrev.dep ∉ Q

/-- Recursive history invariant on reverse-chronological `hist`. -/
def HistAdjOk (D0 H0 U0 : Finset (Fin n)) (c0 : Fin n → Fin r) (A : Finset (Fin r)) (H : Fin r)
    (b : ℕ) : List (ChainRec n) → Prop
  | [] => True
  | [_] => True
  | r1 :: r2 :: tl =>
    ChainRecAdj G D0 H0 U0 c0 A H b r1 r2 ∧ HistAdjOk D0 H0 U0 c0 A H b (r2 :: tl)

/-- A damaged remnant in `D`: either a later damaged piece containing a previous insertion of
degree `< b`, or the initial damaged biclique `Q0.erase v0`. -/
def RemnantOk (D0 H0 D : Finset (Fin n)) (v0 : Fin n) (initBi : Option (Finset (Fin n)))
    (b : ℕ) (R : Finset (Fin n)) : Prop :=
  R ⊆ D ∧ (∀ x ∈ R, ∀ y ∈ R, ReachIn G R x y) ∧
  ((∃ p ∈ R, p ∈ H0 ∧ degIn G D p < b) ∨
   (∃ Q0, initBi = some Q0 ∧ IsBicliqueComp G D0 Q0 b ∧ R = Q0.erase v0 ∧
      v0 ∈ Q0 ∧ ∀ p ∈ H0, ¬ (∀ y ∈ nbrsIn G Q0 v0, G.Adj y p)))

/-- Any `RemnantOk` piece is disjoint from every special component `Q` of `D`. -/
lemma remnant_disjoint_special {D0 H0 D R Q : Finset (Fin n)} {v0 : Fin n}
    {initBi : Option (Finset (Fin n))} (hb : 3 ≤ b)
    (hdeg0 : ∀ x ∈ D0, degIn G D0 x ≤ b) (hdeg : ∀ x ∈ D, degIn G D x ≤ b)
    (hDsub : D ⊆ D0 ∪ H0) (hv0notD : v0 ∉ D)
    (hrem : RemnantOk G D0 H0 D v0 initBi b R) (hQ : IsSpecialComp G D Q b) :
    Disjoint R Q := by
  obtain ⟨hRD, hconn, hkind⟩ := hrem
  have hQp := specialComp_props G (by omega) hdeg hQ
  refine Finset.disjoint_left.mpr fun x0 hx0R hx0Q => ?_
  have hRQ : R ⊆ Q := subset_of_conn_inter_closed G hRD hconn hQp.2.2.2.2.1 hx0R hx0Q
  rcases hkind with ⟨p, hpR, _, hpdeg⟩ | ⟨Q0, _, hQ0, hReq, hv0Q0, hnoP⟩
  · have := hQp.2.2.1 p (hRQ hpR); omega
  · have hQ0cl := bicliqueComp_closed G (by omega) hdeg0 hQ0
    have hRcard : R.card = 2 * b - 1 := by rw [hReq, card_erase_of_mem hv0Q0, hQ0cl.1]
    have hQcard_ge : 2 * b - 1 ≤ Q.card := hRcard ▸ card_le_card hRQ
    rcases hQ with ⟨_, hQc, _⟩ | hQbi
    · omega
    · have hQbic := bicliqueComp_closed G (by omega) hdeg hQbi
      have hdiffCard : (Q \ R).card = 1 := by
        rw [card_sdiff_of_subset hRQ, hQbic.1, hRcard]; omega
      obtain ⟨w, hw⟩ := card_eq_one.mp hdiffCard
      have hwQ : w ∈ Q := (mem_sdiff.mp (hw.symm ▸ mem_singleton_self w)).1
      have hwnotR : w ∉ R := (mem_sdiff.mp (hw.symm ▸ mem_singleton_self w)).2
      have hQeq : Q = insert w R := by
        ext z; simp only [mem_insert]
        constructor
        · intro hzQ
          by_cases hzR : z ∈ R
          · exact Or.inr hzR
          · exact Or.inl (mem_singleton.mp (hw ▸ mem_sdiff.mpr ⟨hzQ, hzR⟩))
        · rintro (rfl | hzR); exact hwQ; exact hRQ hzR
      have hwAdjAll : ∀ y ∈ nbrsIn G Q0 v0, G.Adj y w := by
        intro y hy
        obtain ⟨hyQ0, hv0y⟩ := (mem_nbrsIn G).mp hy
        have hyne : y ≠ v0 := (G.ne_of_adj hv0y).symm
        have hyR : y ∈ R := hReq ▸ mem_erase.mpr ⟨hyne, hyQ0⟩
        have hdegQy : degIn G Q y = b := hQbic.2.1 y (hRQ hyR)
        have hnbrR : nbrsIn G R y = (nbrsIn G Q0 y).erase v0 := by
          ext z; simp only [mem_nbrsIn, hReq, mem_erase]; tauto
        have hv0in : v0 ∈ nbrsIn G Q0 y := (mem_nbrsIn G).mpr ⟨hv0Q0, hv0y.symm⟩
        have hdegRy : degIn G R y = b - 1 := by
          unfold degIn; rw [hnbrR, card_erase_of_mem hv0in]
          have := hQ0cl.2.1 y hyQ0; unfold degIn at this; omega
        by_contra hno
        have hsub : nbrsIn G Q y ⊆ nbrsIn G R y := by
          intro z hz; obtain ⟨hzQ, hyz⟩ := (mem_nbrsIn G).mp hz
          rw [hQeq] at hzQ
          rcases mem_insert.mp hzQ with rfl | hzR
          · exact (hno hyz).elim
          · exact (mem_nbrsIn G).mpr ⟨hzR, hyz⟩
        have := card_le_card hsub
        unfold degIn at hdegQy hdegRy; omega
      have hwD : w ∈ D := hQp.1 hwQ
      rcases mem_union.mp (hDsub hwD) with hwD0 | hwH0
      · obtain ⟨y0, hy0⟩ : (nbrsIn G Q0 v0).Nonempty := by
          have : degIn G Q0 v0 = b := hQ0cl.2.1 v0 hv0Q0
          exact card_pos.mp (by unfold degIn at this; omega)
        have hy0Q0 : y0 ∈ Q0 := ((mem_nbrsIn G).mp hy0).1
        have hwQ0 : w ∈ Q0 := hQ0cl.2.2.1 y0 hy0Q0 w hwD0 (hwAdjAll y0 hy0)
        by_cases hwv0 : w = v0
        · exact hv0notD (hwv0 ▸ hwD)
        · exact hwnotR (hReq ▸ mem_erase.mpr ⟨hwv0, hwQ0⟩)
      · exact hnoP w hwH0 hwAdjAll

/-- Full loop invariant for `chainLoop`. -/
structure ChainInv (V D0 : Finset (Fin n)) (A : Finset (Fin r)) (S H : Fin r)
    (t : Tree r) (b s : ℕ) (c0 : Fin n → Fin r) (v0 : Fin n)
    (initBi : Option (Finset (Fin n))) (avoidFirst : Option (Fin n))
    (c : Fin n → Fin r) (D : Finset (Fin n)) (pCur : Fin n) (usedH : Finset (Fin n))
    (perm : Equiv.Perm (Fin n)) (hist : List (ChainRec n)) : Prop where
  st : PhaseState G V A S b s c D
  hTerm : (A = {S} ∧ H = S) ∨ (H ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D) c) t ∧ H ∉ internal A S t)
  hMov : ∀ m ∈ movable G (V \ D0) c0 A H, m ∈ movable G (V \ D) c A H
  hOther : ∀ k ∈ A.erase H, colorClassOn (V \ D) c k = colorClassOn (V \ D0) c0 k
  hUsedSub : usedH ⊆ colorClassOn (V \ D0) c0 H
  hpCurUsed : pCur ∈ usedH
  hDepsSub : (hist.map ChainRec.dep).toFinset ⊆ D0
  hv0Dep : v0 ∈ (hist.map ChainRec.dep).toFinset
  hInssEq : (hist.map ChainRec.ins).toFinset = usedH
  hDeq : D = (D0 \ (hist.map ChainRec.dep).toFinset) ∪ usedH
  hHeq : colorClassOn (V \ D) c H = (colorClassOn (V \ D0) c0 H \ usedH) ∪ (hist.map ChainRec.dep).toFinset
  hPermMap : ∀ x ∈ D.erase pCur, perm x ∈ D0.erase v0
  hPermAdj : ∀ x ∈ D.erase pCur, ∀ y ∈ D.erase pCur, G.Adj x y → G.Adj (perm x) (perm y)
  hRems : ∃ rems : List (Finset (Fin n)),
    (∀ R ∈ rems, RemnantOk G D0 (colorClassOn (V \ D0) c0 H) D v0 initBi b R) ∧
    (∀ p ∈ usedH.erase pCur, ∃ R ∈ rems, p ∈ R) ∧
    (∀ u ∈ (hist.map ChainRec.dep).toFinset.erase v0, ∀ x ∈ D ∩ D0, G.Adj u x → ∃ R ∈ rems, x ∈ R) ∧
    (∀ Q0, initBi = some Q0 → Q0.erase v0 ∈ rems ∧ ∀ x ∈ D ∩ D0, G.Adj v0 x → x ∈ Q0.erase v0)
  hNoOther : ∀ Q', IsSpecialComp G D Q' b → pCur ∉ Q' → IsSpecialComp G D0 Q' b ∧ v0 ∉ Q'
  hHead : ∃ rec0 tl, hist = rec0 :: tl ∧ rec0.ins = pCur ∧ degIn G D0 pCur ≤ b + 1 ∧
    G.Adj rec0.dep pCur ∧
    (∀ w ∈ D ∩ D0, nbrsIn G (colorClassOn (V \ D0) c0 H) w = {pCur} →
      (∀ d ∈ (tl.map ChainRec.dep).toFinset, ¬ G.Adj w d) → G.Adj rec0.dep w)
  hLast : hist.getLast?.map ChainRec.dep = some v0
  hHistOk : HistAdjOk G D0 (colorClassOn (V \ D0) c0 H) (V \ D0) c0 A H b hist
  hAvoidOk : ∀ a, avoidFirst = some a → ∀ (h2 : 2 ≤ hist.length),
    (hist[hist.length - 2]'(by omega)).dep ≠ a
  hImmov : ∀ rec ∈ hist, rec.ins ∉ movable G (V \ D0) c0 A H

set_option maxHeartbeats 2400000 in
/-- Specification of `chainLoop`: either returns a valid `PhaseExit` with `calls ≤ 1`,
or terminates at a state where `pCur` lies in NO special component, preserving `ChainInv`! -/
theorem chainLoop_spec {V D0 : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S H : Fin r} {t : Tree r} {c0 : Fin n → Fin r} {v0 : Fin n}
    {bal0 : Unit → (Fin n → Fin b) × Option FixedSchedule.CallTree}
    {initBi : Option (Finset (Fin n))} {avoidFirst : Option (Fin n)}
    (hb : 3 ≤ b) (st0 : PhaseState G V A S b s c0 D0) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hHA : H ∈ A) (hv0D0 : v0 ∈ D0)
    (hStartOk : (initBi = none ∧ degIn G D0 v0 ≤ b - 1) ∨
      (∃ Q0, initBi = some Q0 ∧ IsBicliqueComp G D0 Q0 b ∧ v0 ∈ Q0))
    (hAvoidPre : avoidFirst.isSome → initBi = none ∧ degIn G D0 v0 = 0)
    (hbal0 : IsEqualOn G (D0.erase v0) b (bal0 ()).1 ∧ OracleTreeOk b D0.card s (bal0 ()).2) :
    ∀ fuel c D pCur usedH perm hist,
      (colorClassOn (V \ D0) c0 H).card ≤ usedH.card + fuel →
      ChainInv G V D0 A S H t b s c0 v0 initBi avoidFirst c D pCur usedH perm hist →
      match chainLoop G V A hB S H t (colorClassOn (V \ D0) c0 H) bal0 avoidFirst
          fuel c D pCur usedH perm hist with
      | ChainRes.exit ex ot => PhaseExit.Valid G V A s ex ∧ OracleTreeOk b D0.card s ot
      | ChainRes.done c' D' hist' =>
        ∃ p' usedH' perm',
          ChainInv G V D0 A S H t b s c0 v0 initBi avoidFirst c' D' p' usedH' perm' hist' ∧
          (∀ Q, p' ∈ Q → ¬ IsSpecialComp G D' Q b) := by
  set U0 := V \ D0
  set H0 := colorClassOn U0 c0 H
  have hdeg0 : ∀ x ∈ D0, degIn G D0 x ≤ b := fun x hx => st0.deg_in_D G hd x hx
  have hDisj0 : Disjoint D0 H0 :=
    Finset.disjoint_left.mpr fun x hxD hxH => (mem_sdiff.mp (mem_filter.mp hxH).1).2 hxD
  have hH0indep : IsIndep G H0 := fun x hx y hy hxy =>
    st0.proper x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  intro fuel
  induction fuel with
  | zero =>
    intro c D pCur usedH perm hist hfuel hinv
    unfold chainLoop
    refine ⟨pCur, usedH, perm, hinv, ?_⟩
    -- If `pCur ∈ Q` special, then there is an unused `p ∈ H0 \ usedH`, contradicting `H0.card ≤ usedH.card`!
    intro Q hpCurQ hQ
    have hdegD : ∀ x ∈ D, degIn G D x ≤ b := fun x hx => hinv.st.deg_in_D G hd x hx
    have hDsub0 : D ⊆ D0 ∪ H0 := by
      rw [hinv.hDeq]; exact union_subset_union sdiff_subset hinv.hUsedSub
    have hv0notD : v0 ∉ D := by
      rw [hinv.hDeq]; intro h; rcases mem_union.mp h with h1 | h2
      · exact (mem_sdiff.mp h1).2 hinv.hv0Dep
      · exact Finset.disjoint_left.mp hDisj0 hv0D0 (hinv.hUsedSub h2)
    obtain ⟨rems, hremsOk, hremsP, hremsDep, hremsBi⟩ := hinv.hRems
    have hQdisj : ∀ R ∈ rems, Disjoint R Q := fun R hR =>
      remnant_disjoint_special G hb hdeg0 hdegD hDsub0 hv0notD (hremsOk R hR) hQ
    have hQp := specialComp_props G (by omega) hdegD hQ
    have hQerD0 : Q.erase pCur ⊆ D0 := by
      intro x hx
      obtain ⟨hxp, hxQ⟩ := mem_erase.mp hx
      have hxD : x ∈ D := hQp.1 hxQ
      rw [hinv.hDeq] at hxD
      rcases mem_union.mp hxD with hx1 | hx2
      · exact (mem_sdiff.mp hx1).1
      · obtain ⟨R, hR, hxR⟩ := hremsP x (mem_erase.mpr ⟨hxp, hx2⟩)
        exact (Finset.disjoint_left.mp (hQdisj R hR) hxR hxQ).elim
    have hNbrSub : nbrsIn G Q pCur ⊆ Q.erase pCur := fun x hx =>
      mem_erase.mpr ⟨(G.ne_of_adj ((mem_nbrsIn G).mp hx).2).symm, ((mem_nbrsIn G).mp hx).1⟩
    have hNbrCard : (nbrsIn G Q pCur).card = b := hQp.2.2.2.1 pCur hpCurQ
    -- Find `u ∈ nbrsIn G Q pCur` not adjacent to `v0`
    have hexU : ∃ u ∈ nbrsIn G Q pCur, ¬ G.Adj v0 u := by
      rcases hStartOk with ⟨_, ht⟩ | ⟨Q0, hbi, _, _⟩
      · have hsub : (nbrsIn G Q pCur ∩ nbrsIn G D0 v0).card ≤ b - 1 :=
          (card_le_card inter_subset_right).trans ht
        have hpos : 0 < (nbrsIn G Q pCur \ nbrsIn G D0 v0).card := by
          have := card_sdiff_add_card_inter (nbrsIn G Q pCur) (nbrsIn G D0 v0); omega
        obtain ⟨u, hu⟩ := card_pos.mp hpos
        exact ⟨u, (mem_sdiff.mp hu).1, fun hadj =>
          (mem_sdiff.mp hu).2 ((mem_nbrsIn G).mpr ⟨hQerD0 (hNbrSub (mem_sdiff.mp hu).1), hadj⟩)⟩
      · obtain ⟨u, hu⟩ : (nbrsIn G Q pCur).Nonempty := card_pos.mp (by omega)
        refine ⟨u, hu, fun hadj => ?_⟩
        obtain ⟨hR0, hv0adj⟩ := hremsBi Q0 hbi
        have huD : u ∈ D := hQp.1 ((mem_nbrsIn G).mp hu).1
        have huD0 : u ∈ D0 := hQerD0 (hNbrSub hu)
        exact Finset.disjoint_left.mp (hQdisj _ hR0) (hv0adj u (mem_inter.mpr ⟨huD, huD0⟩) hadj) ((mem_nbrsIn G).mp hu).1
    obtain ⟨u, hu, huv0⟩ := hexU
    have huQ : u ∈ Q := ((mem_nbrsIn G).mp hu).1
    have huD : u ∈ D := hQp.1 huQ
    have huD0 : u ∈ D0 := hQerD0 (hNbrSub hu)
    obtain ⟨p, hpHcur, husolo⟩ := solo_of_deg_eq_b G hinv.st hd huD (hQp.2.2.1 u huQ) hHA
    have hpNotDeps : p ∉ (hist.map ChainRec.dep).toFinset := by
      intro hpDep
      have hup : G.Adj u p := ((mem_nbrsIn G).mp (husolo.symm ▸ mem_singleton_self p)).2
      by_cases hpv : p = v0
      · exact huv0 (hpv ▸ hup.symm)
      · obtain ⟨R, hR, huR⟩ := hremsDep p (mem_erase.mpr ⟨hpv, hpDep⟩) u (mem_inter.mpr ⟨huD, huD0⟩) hup.symm
        exact Finset.disjoint_left.mp (hQdisj R hR) huR huQ
    have hpUnused : p ∈ H0 \ usedH := by
      rw [hinv.hHeq] at hpHcur
      exact (mem_union.mp hpHcur).resolve_right hpNotDeps
    have hlt : usedH.card < H0.card := by
      have h1 : insert p usedH ⊆ H0 := insert_subset (mem_sdiff.mp hpUnused).1 hinv.hUsedSub
      have h2 := card_le_card h1
      rw [card_insert_of_notMem (mem_sdiff.mp hpUnused).2] at h2; omega
    omega
  | succ fuel ih =>
    intro c D pCur usedH perm hist hfuel hinv
    have hdegD : ∀ x ∈ D, degIn G D x ≤ b := fun x hx => hinv.st.deg_in_D G hd x hx
    have hDsub0 : D ⊆ D0 ∪ H0 := by
      rw [hinv.hDeq]; exact union_subset_union sdiff_subset hinv.hUsedSub
    have hv0notD : v0 ∉ D := by
      rw [hinv.hDeq]; intro h; rcases mem_union.mp h with h1 | h2
      · exact (mem_sdiff.mp h1).2 hinv.hv0Dep
      · exact Finset.disjoint_left.mp hDisj0 hv0D0 (hinv.hUsedSub h2)
    unfold chainLoop
    have hfs := findSpecialCompAt_spec G (D := D) (p := pCur) (by omega) hdegD
    cases hfind : findSpecialCompAt G D b pCur with
    | none =>
      exact ⟨pCur, usedH, perm, hinv, hfs.2 hfind⟩
    | some Q =>
      dsimp only
      obtain ⟨_, hpCurQ, hQ⟩ := hfs.1 Q hfind
      obtain ⟨rems, hremsOk, hremsP, hremsDep, hremsBi⟩ := hinv.hRems
      have hQdisj : ∀ R ∈ rems, Disjoint R Q := fun R hR =>
        remnant_disjoint_special G hb hdeg0 hdegD hDsub0 hv0notD (hremsOk R hR) hQ
      have hQp := specialComp_props G (by omega) hdegD hQ
      have hQerD0 : Q.erase pCur ⊆ D0 := by
        intro x hx
        obtain ⟨hxp, hxQ⟩ := mem_erase.mp hx
        have hxD : x ∈ D := hQp.1 hxQ
        rw [hinv.hDeq] at hxD
        rcases mem_union.mp hxD with hx1 | hx2
        · exact (mem_sdiff.mp hx1).1
        · obtain ⟨R, hR, hxR⟩ := hremsP x (mem_erase.mpr ⟨hxp, hx2⟩)
          exact (Finset.disjoint_left.mp (hQdisj R hR) hxR hxQ).elim
      have hNbrSub : nbrsIn G Q pCur ⊆ Q.erase pCur := fun x hx =>
        mem_erase.mpr ⟨(G.ne_of_adj ((mem_nbrsIn G).mp hx).2).symm, ((mem_nbrsIn G).mp hx).1⟩
      have hNbrCard : (nbrsIn G Q pCur).card = b := hQp.2.2.2.1 pCur hpCurQ
      set TH := colorClassOn (V \ D) c H
      set okCand : Fin n → Bool := fun u =>
        avoidOk avoidFirst hist.length u && match soleNbr G TH u with
          | some p => decide (p ∈ H0 \ usedH)
          | none => false
      -- Prove `cands.find? okCand` MUST return `some u`!
      have hCandExists : ∃ u ∈ nbrsIn G Q pCur, okCand u = true := by
        have hok_of_nonadj : ∀ u ∈ nbrsIn G Q pCur, ¬ G.Adj v0 u →
            avoidOk avoidFirst hist.length u = true →
            okCand u = true := by
          intro u hu huv0 hnotA
          have huQ : u ∈ Q := ((mem_nbrsIn G).mp hu).1
          have huD : u ∈ D := hQp.1 huQ
          have huD0 : u ∈ D0 := hQerD0 (hNbrSub hu)
          obtain ⟨p, hpHcur, husolo⟩ := solo_of_deg_eq_b G hinv.st hd huD (hQp.2.2.1 u huQ) hHA
          have hpNotDeps : p ∉ (hist.map ChainRec.dep).toFinset := by
            intro hpDep
            have hup : G.Adj u p := ((mem_nbrsIn G).mp (husolo.symm ▸ mem_singleton_self p)).2
            by_cases hpv : p = v0
            · exact huv0 (hpv ▸ hup.symm)
            · obtain ⟨R, hR, huR⟩ := hremsDep p (mem_erase.mpr ⟨hpv, hpDep⟩) u (mem_inter.mpr ⟨huD, huD0⟩) hup.symm
              exact Finset.disjoint_left.mp (hQdisj R hR) huR huQ
          have hpUnused : p ∈ H0 \ usedH := by
            have h1 : p ∈ colorClassOn (V \ D) c H := hpHcur
            rw [hinv.hHeq] at h1
            exact (mem_union.mp h1).resolve_right hpNotDeps
          have hsn : soleNbr G TH u = some p := (soleNbr_eq_some_iff G).mpr husolo
          simp only [okCand, hnotA, hsn, Bool.true_and, decide_eq_true_eq]
          exact hpUnused
        by_cases h1a : hist.length = 1 ∧ avoidFirst.isSome
        · obtain ⟨hl1, haSome⟩ := h1a
          cases hav : avoidFirst with
          | none => rw [hav] at haSome; simp at haSome
          | some a =>
            obtain ⟨_, ht0⟩ := hAvoidPre (by simp [hav])
            have hpos : 0 < ((nbrsIn G Q pCur).erase a).card := by
              by_cases haIn : a ∈ nbrsIn G Q pCur
              · rw [card_erase_of_mem haIn, hNbrCard]; omega
              · rw [erase_eq_of_notMem haIn, hNbrCard]; omega
            obtain ⟨u, huEr⟩ := card_pos.mp hpos
            obtain ⟨hua, hu⟩ := mem_erase.mp huEr
            have huv0 : ¬ G.Adj v0 u := fun hadj => by
              have : 1 ≤ degIn G D0 v0 := card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨hQerD0 (hNbrSub hu), hadj⟩⟩
              omega
            exact ⟨u, hu, hok_of_nonadj u hu huv0 (by unfold avoidOk; rw [ite_eq_left hl1, hav]; exact decide_eq_true hua)⟩
        · have hnotA_true : ∀ u, avoidOk avoidFirst hist.length u = true := by
            intro u; unfold avoidOk
            by_cases hl1 : hist.length = 1
            · rw [ite_eq_left hl1]
              cases hav : avoidFirst with
              | none => rfl
              | some a => exact (h1a ⟨hl1, by simp [hav]⟩).elim
            · rw [ite_eq_right hl1]
          rcases hStartOk with ⟨_, ht⟩ | ⟨Q0, hbi, _, _⟩
          · have hsub : (nbrsIn G Q pCur ∩ nbrsIn G D0 v0).card ≤ b - 1 :=
              (card_le_card inter_subset_right).trans ht
            have hpos : 0 < (nbrsIn G Q pCur \ nbrsIn G D0 v0).card := by
              have := card_sdiff_add_card_inter (nbrsIn G Q pCur) (nbrsIn G D0 v0); omega
            obtain ⟨u, hu⟩ := card_pos.mp hpos
            exact ⟨u, (mem_sdiff.mp hu).1, hok_of_nonadj u (mem_sdiff.mp hu).1
              (fun hadj => (mem_sdiff.mp hu).2 ((mem_nbrsIn G).mpr ⟨hQerD0 (hNbrSub (mem_sdiff.mp hu).1), hadj⟩))
              (hnotA_true u)⟩
          · obtain ⟨u, hu⟩ : (nbrsIn G Q pCur).Nonempty := card_pos.mp (by omega)
            obtain ⟨hR0, hv0adj⟩ := hremsBi Q0 hbi
            have huD : u ∈ D := hQp.1 ((mem_nbrsIn G).mp hu).1
            have huD0 : u ∈ D0 := hQerD0 (hNbrSub hu)
            have huv0 : ¬ G.Adj v0 u := fun hadj =>
              Finset.disjoint_left.mp (hQdisj _ hR0) (hv0adj u (mem_inter.mpr ⟨huD, huD0⟩) hadj) ((mem_nbrsIn G).mp hu).1
            exact ⟨u, hu, hok_of_nonadj u hu huv0 (hnotA_true u)⟩
      cases hufind : ((nbrsIn G Q pCur).sort (· ≤ ·)).find? okCand with
      | none =>
        exfalso
        obtain ⟨u0, hu0, hok0⟩ := hCandExists
        exact List.find?_eq_none.mp hufind u0 ((mem_sort _).mpr hu0) hok0
      | some u =>
        have huNbr : u ∈ nbrsIn G Q pCur := (mem_sort _).mp (List.mem_of_find?_eq_some hufind)
        have huQ : u ∈ Q := ((mem_nbrsIn G).mp huNbr).1
        have hpCuru : G.Adj pCur u := ((mem_nbrsIn G).mp huNbr).2
        have huD : u ∈ D := hQp.1 huQ
        have huD0 : u ∈ D0 := hQerD0 (hNbrSub huNbr)
        have hokU : okCand u = true := by simpa using List.find?_some hufind
        have hokU' := Bool.and_eq_true _ _ |>.mp hokU
        have hnotAvU := hokU'.1
        cases hpfind : soleNbr G TH u with
        | none => exfalso; simp [hpfind] at hokU'
        | some p =>
          simp only [hpfind]
          have hpUnused : p ∈ H0 \ usedH := by
            have h2 := hokU'.2; rw [hpfind] at h2; exact of_decide_eq_true h2
          have hpH0 : p ∈ H0 := (mem_sdiff.mp hpUnused).1
          have hpNotUsed : p ∉ usedH := (mem_sdiff.mp hpUnused).2
          have husolo : nbrsIn G TH u = {p} := (soleNbr_eq_some_iff G).mp hpfind
          have hpTH : p ∈ TH := ((mem_nbrsIn G).mp (husolo.symm ▸ mem_singleton_self p)).1
          have hup : G.Adj u p := ((mem_nbrsIn G).mp (husolo.symm ▸ mem_singleton_self p)).2
          set σ := specialSwapPerm G D Q b pCur u
          set perm' := σ.trans perm
          set balU : Unit → (Fin n → Fin b) × Option FixedSchedule.CallTree := fun () => let res := bal0 (); (res.1 ∘ perm', res.2)
          have hσ := specialSwapPerm_spec G (by omega) hdegD hQ hpCurQ huQ
          have hPermMap' : ∀ x ∈ D.erase u, perm' x ∈ D0.erase v0 := fun x hx =>
            hinv.hPermMap (σ x) (hσ.2.2.2.2 x hx)
          have hPermAdj' : ∀ x ∈ D.erase u, ∀ y ∈ D.erase u, G.Adj x y → G.Adj (perm' x) (perm' y) :=
            fun x hx y hy hxy =>
              hinv.hPermAdj (σ x) (hσ.2.2.2.2 x hx) (σ y) (hσ.2.2.2.2 y hy)
                (hσ.2.2.2.1 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy)
          have hDcardEq : D.card = D0.card := by rw [hinv.st.dcard, st0.dcard]
          have hbalU : IsEqualOn G (D.erase u) b (balU ()).1 ∧ OracleTreeOk b D.card s (balU ()).2 := by
            refine ⟨equal_comp_perm G (U := D.erase u) (U₀ := D0.erase v0) ?_ hPermMap' hPermAdj' hbal0.1,
              hDcardEq.symm ▸ hbal0.2⟩
            rw [card_erase_of_mem huD, card_erase_of_mem hv0D0, hinv.st.dcard, st0.dcard]
          have hse := soloExchange_spec G (hB := hB) hinv.st hd hinv.hTerm huD hpTH husolo hbalU
          cases hres : soloExchange G V D A hB S H t c u p balU with
          | some ec =>
            rcases ec with ⟨ex, ot⟩
            exact hDcardEq ▸ hse.1 ex ot hres
          | none =>
            obtain ⟨hpImmov, hnowU, hst', hother', hH', hmov', hterm'⟩ := hse.2 hres
            set c' := Function.update c u H
            set D' := insert p (D.erase u)
            set usedH' := insert p usedH
            set hist' := ⟨u, p, Q⟩ :: hist
            have hpnotD : p ∉ D := (mem_sdiff.mp (mem_filter.mp hpTH).1).2
            have hpnotD0 : p ∉ D0 := fun h => Finset.disjoint_left.mp hDisj0 h hpH0
            have hD'er : D'.erase p = D.erase u := by
              ext x; simp only [D', mem_erase, mem_insert]
              constructor
              · rintro ⟨hxp, rfl | h⟩; exact (hxp rfl).elim; exact h
              · rintro ⟨hxu, hxD⟩; exact ⟨fun e => hpnotD (e ▸ hxD), Or.inr ⟨hxu, hxD⟩⟩
            have hdeps' : (hist'.map ChainRec.dep).toFinset = insert u (hist.map ChainRec.dep).toFinset := by
              simp [hist']
            have hinss' : (hist'.map ChainRec.ins).toFinset = usedH' := by
              simp [hist', usedH', hinv.hInssEq]
            have hTerm' : (A = {S} ∧ H = S) ∨ (H ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D') c') t ∧ H ∉ internal A S t) := by
              rcases hinv.hTerm with h1 | ⟨h1, h2, h3⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h1, hterm' h1 h2 h3, h3⟩
            have hOther' : ∀ k ∈ A.erase H, colorClassOn (V \ D') c' k = colorClassOn U0 c0 k := fun k hk =>
              (hother' k hk).trans (hinv.hOther k hk)
            have hDeq' : D' = (D0 \ (hist'.map ChainRec.dep).toFinset) ∪ usedH' := by
              rw [hdeps']; ext x; simp only [D', usedH', mem_insert, mem_erase, mem_union, mem_sdiff, hinv.hDeq]
              constructor
              · rintro (rfl | ⟨hxu, (⟨hxD0, hxnd⟩ | hxused)⟩)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl ⟨hxD0, fun h => h.elim hxu hxnd⟩
                · exact Or.inr (Or.inr hxused)
              · rintro (⟨hxD0, hxnd⟩ | (rfl | hxused))
                · exact Or.inr ⟨fun e => hxnd (Or.inl e), Or.inl ⟨hxD0, fun h => hxnd (Or.inr h)⟩⟩
                · exact Or.inl rfl
                · have hxu : x ≠ u := fun e => Finset.disjoint_left.mp hDisj0 (e ▸ huD0) (hinv.hUsedSub hxused)
                  exact Or.inr ⟨hxu, Or.inr hxused⟩
            have hHeq' : colorClassOn (V \ D') c' H = (H0 \ usedH') ∪ (hist'.map ChainRec.dep).toFinset := by
              rw [hH', hdeps', hinv.hHeq]
              ext x; simp only [usedH', mem_insert, mem_erase, mem_union, mem_sdiff]
              constructor
              · rintro (rfl | ⟨hxp, (⟨hxH0, hxnu⟩ | hxd)⟩)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl ⟨hxH0, fun h => h.elim hxp hxnu⟩
                · exact Or.inr (Or.inr hxd)
              · rintro (⟨hxH0, hxnu⟩ | (rfl | hxd))
                · exact Or.inr ⟨fun e => hxnu (Or.inl e), Or.inl ⟨hxH0, fun h => hxnu (Or.inr h)⟩⟩
                · exact Or.inl rfl
                · have hxp : x ≠ p := fun e => Finset.disjoint_left.mp hDisj0 (hinv.hDepsSub hxd) (e ▸ hpH0)
                  exact Or.inr ⟨hxp, Or.inr hxd⟩
            -- Build the new remnant `Q.erase u` containing `pCur`!
            have hdegD' : ∀ x ∈ D', degIn G D' x ≤ b := fun x hx => hst'.deg_in_D G hd x hx
            have hQeruSub : Q.erase u ⊆ D' := fun x hx =>
              mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hx).1, hQp.1 (mem_of_mem_erase hx)⟩)
            have hpCurNotU : pCur ≠ u := G.ne_of_adj hpCuru
            have hpCurInQeru : pCur ∈ Q.erase u := mem_erase.mpr ⟨hpCurNotU, hpCurQ⟩
            have hpCurDegD' : degIn G D' pCur < b := by
              have hnbrD' : nbrsIn G D' pCur = (nbrsIn G D pCur).erase u := by
                ext x; simp only [mem_nbrsIn, D', mem_insert, mem_erase]
                constructor
                · rintro ⟨hxp | ⟨hxu, hxD⟩, hpx⟩
                  · subst x; exact (hH0indep pCur (hinv.hUsedSub hinv.hpCurUsed) p hpH0 hpx).elim
                  · exact ⟨hxu, hxD, hpx⟩
                · rintro ⟨hxu, hxD, hpx⟩; exact ⟨Or.inr ⟨hxu, hxD⟩, hpx⟩
              have huInNbr : u ∈ nbrsIn G D pCur := (mem_nbrsIn G).mpr ⟨huD, hpCuru⟩
              unfold degIn; rw [hnbrD', card_erase_of_mem huInNbr]
              have h1 := hQp.2.2.1 pCur hpCurQ; unfold degIn at h1; omega
            have hRems' : ∃ rems' : List (Finset (Fin n)),
                (∀ R ∈ rems', RemnantOk G D0 H0 D' v0 initBi b R) ∧
                (∀ q ∈ usedH'.erase p, ∃ R ∈ rems', q ∈ R) ∧
                (∀ d ∈ (hist'.map ChainRec.dep).toFinset.erase v0, ∀ x ∈ D' ∩ D0, G.Adj d x → ∃ R ∈ rems', x ∈ R) ∧
                (∀ Q0, initBi = some Q0 → Q0.erase v0 ∈ rems' ∧ ∀ x ∈ D' ∩ D0, G.Adj v0 x → x ∈ Q0.erase v0) := by
              refine ⟨(Q.erase u) :: rems, ?_, ?_, ?_, ?_⟩
              · intro R hR
                rcases List.mem_cons.mp hR with rfl | hRold
                · exact ⟨hQeruSub, specialComp_erase_connected G hb hQ u,
                    Or.inl ⟨pCur, hpCurInQeru, hinv.hUsedSub hinv.hpCurUsed, hpCurDegD'⟩⟩
                · obtain ⟨hRD, hconn, hkind⟩ := hremsOk R hRold
                  have huNotR : u ∉ R := fun h => Finset.disjoint_left.mp (hQdisj R hRold) h huQ
                  have hRD' : R ⊆ D' := fun x hx =>
                    mem_insert_of_mem (mem_erase.mpr ⟨fun e => huNotR (e ▸ hx), hRD hx⟩)
                  refine ⟨hRD', hconn, ?_⟩
                  rcases hkind with ⟨q, hqR, hqH0, hqdeg⟩ | hbi
                  · left
                    refine ⟨q, hqR, hqH0, ?_⟩
                    have hsub : nbrsIn G D' q ⊆ nbrsIn G D q := by
                      intro x hx; obtain ⟨hxD', hqx⟩ := (mem_nbrsIn G).mp hx
                      rcases mem_insert.mp hxD' with hxp | hxDer
                      · subst x; exact (hH0indep q hqH0 p hpH0 hqx).elim
                      · exact (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hxDer, hqx⟩
                    exact (card_le_card hsub).trans_lt hqdeg
                  · exact Or.inr hbi
              · intro q hq
                have hqUsed : q ∈ usedH := by
                  obtain ⟨hqp, hq1⟩ := mem_erase.mp hq
                  exact (mem_insert.mp hq1).resolve_left hqp
                by_cases hqpCur : q = pCur
                · exact ⟨Q.erase u, List.mem_cons_self, hqpCur ▸ hpCurInQeru⟩
                · obtain ⟨R, hR, hqR⟩ := hremsP q (mem_erase.mpr ⟨hqpCur, hqUsed⟩)
                  exact ⟨R, List.mem_cons_of_mem _ hR, hqR⟩
              · intro d hdMem x hx hdx
                obtain ⟨hxD', hxD0⟩ := mem_inter.mp hx
                have hxDer : x ∈ D.erase u := (mem_insert.mp hxD').resolve_left (fun e => hpnotD0 (e ▸ hxD0))
                have hxD : x ∈ D := mem_of_mem_erase hxDer
                rw [hdeps'] at hdMem
                obtain ⟨hdv0, hdIn⟩ := mem_erase.mp hdMem
                rcases mem_insert.mp hdIn with hdu | hdOld
                · subst d; exact ⟨Q.erase u, List.mem_cons_self,
                    mem_erase.mpr ⟨(mem_erase.mp hxDer).1, hQp.2.2.2.2.1 u huQ x hxD hdx⟩⟩
                · obtain ⟨R, hR, hxR⟩ := hremsDep d (mem_erase.mpr ⟨hdv0, hdOld⟩) x (mem_inter.mpr ⟨hxD, hxD0⟩) hdx
                  exact ⟨R, List.mem_cons_of_mem _ hR, hxR⟩
              · intro Q0 hbi
                obtain ⟨h1, h2⟩ := hremsBi Q0 hbi
                refine ⟨List.mem_cons_of_mem _ h1, fun x hx hv0x => ?_⟩
                obtain ⟨hxD', hxD0⟩ := mem_inter.mp hx
                have hxDer : x ∈ D.erase u := (mem_insert.mp hxD').resolve_left (fun e => hpnotD0 (e ▸ hxD0))
                exact h2 x (mem_inter.mpr ⟨mem_of_mem_erase hxDer, hxD0⟩) hv0x
            -- `NoOtherSpecial` for `D'`
            have hNoOther' : ∀ Q', IsSpecialComp G D' Q' b → p ∉ Q' → IsSpecialComp G D0 Q' b ∧ v0 ∉ Q' := by
              intro Q' hQ' hpNotQ'
              obtain ⟨hQ'D, huNotQ'⟩ := specialComp_before_step G hQ' hpNotQ'
              have hpCurNotQ' : pCur ∉ Q' := by
                intro hpCurQ'
                have hQ'p := specialComp_props G (by omega) hdegD hQ'D
                have huInQ' := hQ'p.2.2.2.2.1 pCur hpCurQ' u huD hpCuru
                exact huNotQ' huInQ'
              exact hinv.hNoOther Q' hQ'D hpCurNotQ'
            -- `degIn G D0 p ≤ b + 1` (since `nbrsIn G D0 p = nbrsIn G D p`)
            have hpNbrs0 : nbrsIn G D0 p = nbrsIn G D p := by
              ext x; simp only [mem_nbrsIn]
              constructor
              · rintro ⟨hxD0, hpx⟩
                refine ⟨?_, hpx⟩
                rw [hinv.hDeq]
                by_cases hxd : x ∈ (hist.map ChainRec.dep).toFinset
                · exfalso
                  have hxTH : x ∈ TH := by
                    change x ∈ colorClassOn (V \ D) c H; rw [hinv.hHeq]; exact mem_union_right _ hxd
                  exact hinv.st.proper p (mem_filter.mp hpTH).1 x (mem_filter.mp hxTH).1 hpx
                    ((mem_filter.mp hpTH).2.trans (mem_filter.mp hxTH).2.symm)
                · exact mem_union_left _ (mem_sdiff.mpr ⟨hxD0, hxd⟩)
              · rintro ⟨hxD, hpx⟩
                rw [hinv.hDeq] at hxD
                rcases mem_union.mp hxD with hx1 | hx2
                · exact ⟨(mem_sdiff.mp hx1).1, hpx⟩
                · exact (hH0indep p hpH0 x (hinv.hUsedSub hx2) hpx).elim
            have hpDeg0 : degIn G D0 p ≤ b + 1 := by
              unfold degIn; rw [hpNbrs0]
              exact hinv.st.immov_deg_in_D G hd hHA hpTH hpImmov
            -- `hHead` for `hist'`
            obtain ⟨recPrev, tlPrev, hhistEq, hprevIns, hprevDeg0, hprevAdj, _⟩ := hinv.hHead
            have hHead' : ∃ rec0 tl, hist' = rec0 :: tl ∧ rec0.ins = p ∧ degIn G D0 p ≤ b + 1 ∧
                G.Adj rec0.dep p ∧
                (∀ w ∈ D' ∩ D0, nbrsIn G H0 w = {p} →
                  (∀ d ∈ (tl.map ChainRec.dep).toFinset, ¬ G.Adj w d) → G.Adj rec0.dep w) := by
              refine ⟨⟨u, p, Q⟩, hist, rfl, rfl, hpDeg0, hup, fun w hw hwH0 hwNoDeps => ?_⟩
              obtain ⟨hwD', hwD0⟩ := mem_inter.mp hw
              have hwDer : w ∈ D.erase u := (mem_insert.mp hwD').resolve_left (fun e => hpnotD0 (e ▸ hwD0))
              have hwSoloTH : nbrsIn G TH w = {p} := by
                ext z; simp only [mem_nbrsIn, mem_singleton]
                change (z ∈ colorClassOn (V \ D) c H ∧ G.Adj w z) ↔ z = p
                rw [hinv.hHeq]; simp only [mem_union]
                constructor
                · rintro ⟨hz1 | hz2, hwz⟩
                  · have hzH0 : z ∈ H0 := (mem_sdiff.mp hz1).1
                    exact mem_singleton.mp (hwH0 ▸ (mem_nbrsIn G).mpr ⟨hzH0, hwz⟩)
                  · exact (hwNoDeps z hz2 hwz).elim
                · rintro hzp
                  subst z
                  exact ⟨Or.inl hpUnused, ((mem_nbrsIn G).mp (hwH0.symm ▸ mem_singleton_self p)).2⟩
              exact hnowU w hwDer hwSoloTH
            -- `ChainRecAdj` for `(⟨u, p, Q⟩, recPrev)`
            have hAdjStep : ChainRecAdj G D0 H0 U0 c0 A H b ⟨u, p, Q⟩ recPrev := by
              dsimp only [ChainRecAdj]
              rw [hprevIns]
              have hQself : IsSpecialComp G Q Q b := by
                rcases hQ with ⟨_, h1, h2⟩ | ⟨_, X, Y, h1, h2, h3, h4, h5, h6, h7⟩
                · exact Or.inl ⟨Subset.rfl, h1, h2⟩
                · exact Or.inr ⟨Subset.rfl, X, Y, h1, h2, h3, h4, h5, h6, h7⟩
              have huSoloA : ∀ k ∈ A.erase H, degIn G (colorClassOn U0 c0 k) u = 1 := fun k hk => by
                obtain ⟨q, _, hq⟩ := solo_of_deg_eq_b G hinv.st hd huD (hQp.2.2.1 u huQ) (mem_of_mem_erase hk)
                rw [← hinv.hOther k hk]; unfold degIn; rw [hq, card_singleton]
              have hpSoloA : ∀ k ∈ A.erase H, degIn G (colorClassOn U0 c0 k) pCur = 1 := fun k hk => by
                obtain ⟨q, _, hq⟩ := solo_of_deg_eq_b G hinv.st hd (hQp.1 hpCurQ) (hQp.2.2.1 pCur hpCurQ) (mem_of_mem_erase hk)
                rw [← hinv.hOther k hk]; unfold degIn; rw [hq, card_singleton]
              have huNbrH0 : nbrsIn G H0 u = {pCur, p} := by
                ext z; simp only [mem_nbrsIn, mem_insert, mem_singleton]
                constructor
                · rintro ⟨hzH0, huz⟩
                  by_cases hzU : z ∈ usedH
                  · by_cases hzpC : z = pCur
                    · exact Or.inl hzpC
                    · exfalso
                      obtain ⟨R, hR, hzR⟩ := hremsP z (mem_erase.mpr ⟨hzpC, hzU⟩)
                      have hzD : z ∈ D := hinv.hDeq ▸ mem_union_right _ hzU
                      exact Finset.disjoint_left.mp (hQdisj R hR) hzR (hQp.2.2.2.2.1 u huQ z hzD huz)
                  · have hzTH : z ∈ TH := by
                      change z ∈ colorClassOn (V \ D) c H; rw [hinv.hHeq]
                      exact mem_union_left _ (mem_sdiff.mpr ⟨hzH0, hzU⟩)
                    exact Or.inr (mem_singleton.mp (husolo ▸ (mem_nbrsIn G).mpr ⟨hzTH, huz⟩))
                · rintro (rfl | rfl)
                  · exact ⟨hinv.hUsedSub hinv.hpCurUsed, hpCuru.symm⟩
                  · exact ⟨hpH0, hup⟩
              have huNbrD0 : nbrsIn G D0 u = nbrsIn G (Q.erase pCur) u := by
                ext z; simp only [mem_nbrsIn, mem_erase]
                constructor
                · rintro ⟨hzD0, huz⟩
                  by_cases hzd : z ∈ (hist.map ChainRec.dep).toFinset
                  · exfalso
                    have hzTH : z ∈ TH := by
                      change z ∈ colorClassOn (V \ D) c H; rw [hinv.hHeq]; exact mem_union_right _ hzd
                    have hzp : z = p := mem_singleton.mp (husolo ▸ (mem_nbrsIn G).mpr ⟨hzTH, huz⟩)
                    exact hpnotD0 (hzp ▸ hzD0)
                  · have hzD : z ∈ D := hinv.hDeq ▸ mem_union_left _ (mem_sdiff.mpr ⟨hzD0, hzd⟩)
                    have hzQ : z ∈ Q := hQp.2.2.2.2.1 u huQ z hzD huz
                    have hzpC : z ≠ pCur := fun e => Finset.disjoint_left.mp hDisj0 hzD0 (e ▸ hinv.hUsedSub hinv.hpCurUsed)
                    exact ⟨⟨hzpC, hzQ⟩, huz⟩
                · rintro ⟨hzEr, huz⟩
                  exact ⟨hQerD0 (mem_erase.mpr hzEr), huz⟩
              have hdepNotQ : recPrev.dep ∉ Q := fun h => by
                have hdepIn : recPrev.dep ∈ D0 := hinv.hDepsSub (by rw [hhistEq]; simp)
                have hdepInD : recPrev.dep ∈ D := hQp.1 h
                rw [hinv.hDeq] at hdepInD
                rcases mem_union.mp hdepInD with h1 | h2
                · exact (mem_sdiff.mp h1).2 (by rw [hhistEq]; simp)
                · exact Finset.disjoint_left.mp hDisj0 hdepIn (hinv.hUsedSub h2)
              have hpCurNbrD0 : nbrsIn G D0 pCur = insert recPrev.dep (nbrsIn G Q pCur) := by
                have hdepIn : recPrev.dep ∈ D0 := hinv.hDepsSub (by rw [hhistEq]; simp)
                have hdepNotNbr : recPrev.dep ∉ nbrsIn G Q pCur := fun h => hdepNotQ ((mem_nbrsIn G).mp h).1
                have hsub : insert recPrev.dep (nbrsIn G Q pCur) ⊆ nbrsIn G D0 pCur := by
                  intro z hz
                  rcases mem_insert.mp hz with rfl | hzQ
                  · exact (mem_nbrsIn G).mpr ⟨hdepIn, hprevAdj.symm⟩
                  · exact (mem_nbrsIn G).mpr ⟨hQerD0 (hNbrSub hzQ), ((mem_nbrsIn G).mp hzQ).2⟩
                refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
                rw [card_insert_of_notMem hdepNotNbr, hNbrCard]
                exact hprevDeg0
              have hbiRec : IsBicliqueComp G Q Q b → ∀ y ∈ nbrsIn G D0 u, nbrsIn G D0 y = nbrsIn G Q pCur := by
                rintro ⟨_, X, Y, hXY, hU, hXc, hYc, hXi, hYi, hall⟩ y hy
                rw [huNbrD0] at hy
                obtain ⟨hyEr, huy⟩ := (mem_nbrsIn G).mp hy
                have hyQ : y ∈ Q := mem_of_mem_erase hyEr
                have hSub : nbrsIn G Q pCur ⊆ nbrsIn G D0 y := by
                  have hsameShore : ∀ (S1 S2 : Finset (Fin n)), Disjoint S1 S2 → S1 ∪ S2 = Q →
                      IsIndep G S1 → IsIndep G S2 → (∀ a ∈ S1, ∀ w ∈ S2, G.Adj a w) → pCur ∈ S1 →
                      nbrsIn G Q pCur ⊆ nbrsIn G D0 y := by
                    intro S1 S2 _ hU' h1i h2i hall' hp1
                    have hu2 : u ∈ S2 := (mem_union.mp (hU'.symm ▸ huQ)).resolve_left fun hu1 => h1i pCur hp1 u hu1 hpCuru
                    have hy1 : y ∈ S1 := (mem_union.mp (hU'.symm ▸ hyQ)).resolve_right fun hy2 => h2i u hu2 y hy2 huy
                    intro z hz
                    have hzQ : z ∈ Q := ((mem_nbrsIn G).mp hz).1
                    have hz2 : z ∈ S2 := (mem_union.mp (hU'.symm ▸ hzQ)).resolve_left fun hz1 =>
                      h1i pCur hp1 z hz1 ((mem_nbrsIn G).mp hz).2
                    exact (mem_nbrsIn G).mpr ⟨hQerD0 (hNbrSub hz), hall' y hy1 z hz2⟩
                  rcases mem_union.mp (hU.symm ▸ hpCurQ) with hpX | hpY
                  · exact hsameShore X Y hXY hU hXi hYi hall hpX
                  · exact hsameShore Y X hXY.symm (by rw [union_comm, hU]) hYi hXi (fun a ha w hw => (hall w hw a ha).symm) hpY
                refine (Finset.eq_of_subset_of_card_le hSub ?_).symm
                rw [hNbrCard]; exact hdeg0 y (hQerD0 hyEr)
              exact ⟨hpCurQ, huQ, hpCuru, hQerD0, hQself, huSoloA, hpSoloA, huNbrH0, huNbrD0, hpCurNbrD0, hbiRec,
                fun e => hpNotUsed (e ▸ hinv.hpCurUsed), hdepNotQ⟩
            have hHistOk' : HistAdjOk G D0 H0 U0 c0 A H b hist' := by
              change HistAdjOk G D0 H0 U0 c0 A H b (⟨u, p, Q⟩ :: hist)
              rw [hhistEq]; exact ⟨hAdjStep, hhistEq ▸ hinv.hHistOk⟩
            have hAvoidOk' : ∀ a, avoidFirst = some a → ∀ (h2 : 2 ≤ hist'.length),
                (hist'[hist'.length - 2]'(by omega)).dep ≠ a := by
              intro a hav h2
              by_cases hl1 : hist.length = 1
              · have hidx : hist'.length - 2 = 0 := by simp [hist', hl1]
                have heq : hist'[hist'.length - 2]'(by omega) = ⟨u, p, Q⟩ := by simp [hist', hl1]
                rw [heq]; dsimp only
                unfold avoidOk at hnotAvU
                rw [ite_eq_left hl1, hav] at hnotAvU
                exact of_decide_eq_true hnotAvU
              · have h2old : 2 ≤ hist.length := by
                  have hne : hist ≠ [] := by rw [hhistEq]; simp
                  have hpos : 1 ≤ hist.length := List.length_pos_of_ne_nil hne
                  omega
                have hidx : hist'[hist'.length - 2]'(by omega) = hist[hist.length - 2]'(by omega) := by
                  have hlen' : hist'.length = hist.length + 1 := rfl
                  have hsub : hist'.length - 2 = (hist.length - 2) + 1 := by omega
                  simp only [hsub, hist', List.getElem_cons_succ]
                rw [hidx]; exact hinv.hAvoidOk a hav h2old
            have hImmov' : ∀ rec ∈ hist', rec.ins ∉ movable G U0 c0 A H := by
              intro rec hrec
              rcases List.mem_cons.mp hrec with rfl | hrecOld
              · exact fun hm => hpImmov (hinv.hMov p hm)
              · exact hinv.hImmov rec hrecOld
            have hinv' : ChainInv G V D0 A S H t b s c0 v0 initBi avoidFirst
                c' D' p usedH' perm' hist' :=
              ⟨hst', hTerm', fun m hm => hmov' m (hinv.hMov m hm), hOther',
                insert_subset hpH0 hinv.hUsedSub, mem_insert_self p usedH,
                by rw [hdeps']; exact insert_subset huD0 hinv.hDepsSub,
                by rw [hdeps']; exact mem_insert_of_mem hinv.hv0Dep,
                hinss', hDeq', hHeq',
                fun x hx => hPermMap' x (hD'er ▸ hx),
                fun x hx y hy hxy => hPermAdj' x (hD'er ▸ hx) y (hD'er ▸ hy) hxy,
                hRems', hNoOther', hHead',
                by rw [show hist' = ⟨u, p, Q⟩ :: hist from rfl, List.getLast?_cons_of_ne_nil (by rw [hhistEq]; simp)]; exact hinv.hLast,
                hHistOk', hAvoidOk', hImmov'⟩
            have hfuel' : H0.card ≤ usedH'.card + fuel := by
              rw [show usedH' = insert p usedH from rfl, card_insert_of_notMem hpNotUsed]; omega
            exact ih c' D' p usedH' perm' hist' hfuel' hinv'

/-! ### 3. Clean-start chain (Lemma 9.4 part 2, used in Section 9.7 descent) -/

/-- Run a clean-start exchange chain from a clean side `D0`, solo `v0 ∈ D0` with
`degIn G D0 v0 ≤ b - 1` and unique `H`-neighbor `p0`, with optional `avoidFirst` (when `t = 0`). -/
def cleanStartChain (oracle : DivOracle n b) (V D0 : Finset (Fin n)) (A : Finset (Fin r))
    (hB : (univ \ A).card = b) (S H : Fin r) (t : Tree r) (c0 : Fin n → Fin r)
    (v0 p0 : Fin n) (avoidFirst : Option (Fin n)) : ChainRes n r :=
  let H0 := colorClassOn (V \ D0) c0 H
  let bal0 : Unit → (Fin n → Fin b) × Option FixedSchedule.CallTree := fun () => balanceCleanDel G oracle D0 s v0
  match soloExchange G V D0 A hB S H t c0 v0 p0 bal0 with
  | some (ex, ot) => ChainRes.exit ex ot
  | none =>
    chainLoop G V A hB S H t H0 bal0 avoidFirst H0.card
      (Function.update c0 v0 H) (insert p0 (D0.erase v0)) p0 {p0} (Equiv.refl (Fin n))
      [⟨v0, p0, ∅⟩]

set_option maxHeartbeats 1600000 in
/-- Full specification of `cleanStartChain`:
- Either exits with a valid `PhaseExit` and `calls ≤ 1`,
- Or terminates with a **clean** `PhaseState`, preserving all `A.erase H` classes and `H`-movables,
  with full `HistAdjOk` backwards-reconstruction invariants, `avoidFirst` respected when `t = 0`,
  and final non-exit guarantee for isolated starts! -/
theorem cleanStartChain_spec (oracle : DivOracle n b) {V D0 : Finset (Fin n)}
    {A : Finset (Fin r)} {hB : (univ \ A).card = b} {S H : Fin r} {t : Tree r}
    {c0 : Fin n → Fin r} {v0 p0 : Fin n} {avoidFirst : Option (Fin n)}
    (hb : 3 ≤ b) (st0 : PhaseState G V A S b s c0 D0) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hClean0 : IsClean G D0 b) (hv0D0 : v0 ∈ D0) (hv0Deg : degIn G D0 v0 ≤ b - 1)
    (hTerm0 : (A = {S} ∧ H = S) ∨ (H ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D0) c0) t ∧ H ∉ internal A S t))
    (hp0H0 : p0 ∈ colorClassOn (V \ D0) c0 H) (hsolo0 : nbrsIn G (colorClassOn (V \ D0) c0 H) v0 = {p0})
    (hAvoidPre : avoidFirst.isSome → degIn G D0 v0 = 0) :
    match cleanStartChain G (s := s) oracle V D0 A hB S H t c0 v0 p0 avoidFirst with
    | ChainRes.exit ex ot => PhaseExit.Valid G V A s ex ∧ OracleTreeOk b D0.card s ot
    | ChainRes.done c' D' hist' =>
      PhaseState G V A S b s c' D' ∧
      IsClean G D' b ∧
      ((A = {S} ∧ H = S) ∨ (H ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D') c') t ∧ H ∉ internal A S t)) ∧
      (∀ m ∈ movable G (V \ D0) c0 A H, m ∈ movable G (V \ D') c' A H) ∧
      (∀ k ∈ A.erase H, colorClassOn (V \ D') c' k = colorClassOn (V \ D0) c0 k) ∧
      (hist'.map ChainRec.dep).toFinset ⊆ D0 ∧
      (hist'.map ChainRec.ins).toFinset ⊆ colorClassOn (V \ D0) c0 H ∧
      D' = (D0 \ (hist'.map ChainRec.dep).toFinset) ∪ (hist'.map ChainRec.ins).toFinset ∧
      colorClassOn (V \ D') c' H =
        (colorClassOn (V \ D0) c0 H \ (hist'.map ChainRec.ins).toFinset) ∪ (hist'.map ChainRec.dep).toFinset ∧
      hist'.getLast?.map ChainRec.dep = some v0 ∧
      HistAdjOk G D0 (colorClassOn (V \ D0) c0 H) (V \ D0) c0 A H b hist' ∧
      (∀ rec ∈ hist', rec.ins ∉ movable G (V \ D0) c0 A H) ∧
      (∃ rec0 tl, hist' = rec0 :: tl ∧ rec0.ins ∈ D' ∧
        (∀ w ∈ D' ∩ D0, nbrsIn G (colorClassOn (V \ D0) c0 H) w = {rec0.ins} →
          (∀ d ∈ (tl.map ChainRec.dep).toFinset, ¬ G.Adj w d) → G.Adj rec0.dep w)) ∧
      (∀ a, avoidFirst = some a → ∀ (h2 : 2 ≤ hist'.length),
        (hist'[hist'.length - 2]'(by omega)).dep ≠ a) := by
  set U0 := V \ D0
  set H0 := colorClassOn U0 c0 H
  have hHA : H ∈ A := hTerm0.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ mem_singleton_self S) (fun h => mem_of_mem_erase h.1)
  have hdeg0 : ∀ x ∈ D0, degIn G D0 x ≤ b := fun x hx => st0.deg_in_D G hd x hx
  have hbal0 : IsEqualOn G (D0.erase v0) b (balanceCleanDel G oracle D0 s v0).1 ∧
      OracleTreeOk b D0.card s (balanceCleanDel G oracle D0 s v0).2 :=
    balanceCleanDel_spec G oracle hb st0.dcard hdeg0 hClean0 hv0D0
  have hse0 := soloExchange_spec G (hB := hB) (bal := fun () => balanceCleanDel G oracle D0 s v0)
    st0 hd hTerm0 hv0D0 hp0H0 hsolo0 hbal0
  unfold cleanStartChain
  dsimp only
  cases hres0 : soloExchange G V D0 A hB S H t c0 v0 p0 (fun () => balanceCleanDel G oracle D0 s v0) with
  | some ec =>
    rcases ec with ⟨ex, calls⟩
    exact hse0.1 ex calls hres0
  | none =>
    obtain ⟨hp0Immov, hnow0, hst1, hother1, hH1, hmov1, hterm1⟩ := hse0.2 hres0
    have hp0notD0 : p0 ∉ D0 := (mem_sdiff.mp (mem_filter.mp hp0H0).1).2
    have hD1er : (insert p0 (D0.erase v0)).erase p0 = D0.erase v0 := by
      ext x; simp only [mem_erase, mem_insert]
      exact ⟨by rintro ⟨h1, rfl | h2⟩; exact (h1 rfl).elim; exact h2,
        fun ⟨h1, h2⟩ => ⟨fun e => hp0notD0 (e ▸ h2), Or.inr ⟨h1, h2⟩⟩⟩
    have hTerm1 : (A = {S} ∧ H = S) ∨ (H ∈ A.erase S ∧
        Valid A S (AccessTree.edge G (V \ insert p0 (D0.erase v0)) (Function.update c0 v0 H)) t ∧ H ∉ internal A S t) := by
      rcases hTerm0 with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, hterm1 h1 h2 h3, h3⟩
    have hv0p0 : G.Adj v0 p0 := ((mem_nbrsIn G).mp (hsolo0.symm ▸ mem_singleton_self p0)).2
    have hinv1 : ChainInv G V D0 A S H t b s c0 v0 none avoidFirst
        (Function.update c0 v0 H) (insert p0 (D0.erase v0)) p0 {p0} (Equiv.refl (Fin n)) [⟨v0, p0, ∅⟩] := by
      refine ⟨hst1, hTerm1, hmov1, hother1, singleton_subset_iff.mpr hp0H0, mem_singleton_self p0,
        by simp [hv0D0], by simp, by simp, ?_, ?_,
        fun x hx => by simpa [hD1er] using hx, fun _ _ _ _ hxy => hxy,
        ⟨[], (fun _ h => by cases h), (fun p hp => by simp at hp), (fun u hu => by simp at hu), (fun _ h => by cases h)⟩,
        fun Q' hQ' hp0not => by
          obtain ⟨hQ0, _⟩ := specialComp_before_step G hQ' hp0not
          exact (hQ0.elim (hClean0.1 Q') (hClean0.2 Q')).elim,
        ⟨⟨v0, p0, ∅⟩, [], rfl, rfl, st0.immov_deg_in_D G hd hHA hp0H0 hp0Immov, hv0p0,
          fun w hw hwH0 _ => by
            obtain ⟨hwD1, hwD0⟩ := mem_inter.mp hw
            exact hnow0 w ((mem_insert.mp hwD1).resolve_left (fun e => hp0notD0 (e ▸ hwD0))) hwH0⟩,
        rfl, trivial, fun _ _ h2 => by simp at h2,
        fun rec hrec => by simp only [List.mem_singleton] at hrec; rw [hrec]; exact hp0Immov⟩
      · ext x; simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          mem_insert, mem_erase, mem_union, mem_sdiff, mem_singleton]
        by_cases hxp : x = p0 <;> by_cases hxv : x = v0 <;> simp [hxp, hxv]
      · rw [hH1]; ext x; simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, mem_insert, mem_erase, mem_union, mem_sdiff, mem_singleton]
        by_cases hxv : x = v0 <;> by_cases hxp : x = p0 <;> simp [hxv, hxp]
    have hloop := chainLoop_spec G (hB := hB) (bal0 := fun () => balanceCleanDel G oracle D0 s v0)
      hb st0 hd hHA hv0D0 (Or.inl ⟨rfl, hv0Deg⟩)
      (fun hs => ⟨rfl, hAvoidPre hs⟩) hbal0 H0.card
      (Function.update c0 v0 H) (insert p0 (D0.erase v0)) p0 {p0} (Equiv.refl (Fin n)) [⟨v0, p0, ∅⟩]
      (by change H0.card ≤ ({p0} : Finset (Fin n)).card + H0.card; simp) hinv1
    cases hres : chainLoop G V A hB S H t H0 (fun () => balanceCleanDel G oracle D0 s v0) avoidFirst
        H0.card (Function.update c0 v0 H) (insert p0 (D0.erase v0)) p0 {p0} (Equiv.refl (Fin n)) [⟨v0, p0, ∅⟩] with
    | exit ex calls => rw [hres] at hloop; exact hloop
    | done c' D' hist' =>
      rw [hres] at hloop
      obtain ⟨p', usedH', perm', hinv', hnoSp⟩ := hloop
      have hClean' : IsClean G D' b := by
        refine ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩
        · by_cases hpQ : p' ∈ Q
          · exact hnoSp Q hpQ (Or.inl hQ)
          · exact (hinv'.hNoOther Q (Or.inl hQ) hpQ).1.elim (hClean0.1 Q) (hClean0.2 Q)
        · by_cases hpQ : p' ∈ Q
          · exact hnoSp Q hpQ (Or.inr hQ)
          · exact (hinv'.hNoOther Q (Or.inr hQ) hpQ).1.elim (hClean0.1 Q) (hClean0.2 Q)
      obtain ⟨rec0, tl, hheq, hins, _, _, hnowF⟩ := hinv'.hHead
      have hp'InD' : p' ∈ D' := hinv'.hDeq ▸ mem_union_right _ hinv'.hpCurUsed
      refine ⟨hinv'.st, hClean', hinv'.hTerm, hinv'.hMov, hinv'.hOther, hinv'.hDepsSub,
        hinv'.hInssEq ▸ hinv'.hUsedSub, hinv'.hInssEq ▸ hinv'.hDeq, hinv'.hInssEq ▸ hinv'.hHeq,
        hinv'.hLast, hinv'.hHistOk, hinv'.hImmov, ⟨rec0, tl, hheq, hins ▸ hp'InD', hins ▸ hnowF⟩, hinv'.hAvoidOk⟩

/-! ### 4. Biclique-cleaning chains (`cleanOneBiclique` and `cleanAllBicliques`, Lemma 9.4 part 1) -/

/-- Test `soloExchange` for exits on every vertex `v ∈ Q0` of a `K_{b,b}` component `Q0` of `D0`. -/
def testBicliqueExits (oracle : DivOracle n b) (hb : 3 ≤ b) (V D0 Q0 : Finset (Fin n))
    (A : Finset (Fin r)) (hB : (univ \ A).card = b) (S H : Fin r) (t : Tree r)
    (c0 : Fin n → Fin r) : Option (PhaseExit n r × Option FixedSchedule.CallTree) :=
  let TH := colorClassOn (V \ D0) c0 H
  (Q0.sort (· ≤ ·)).findSome? fun v =>
    match soleNbr G TH v with
    | none => none
    | some p =>
      soloExchange G V D0 A hB S H t c0 v p (fun () => balanceBicliqueDel G oracle hb D0 Q0 s v)

/-- Clean one `K_{b,b}` component `Q0` of `D0`: test all vertices of `Q0` for `soloExchange` exits;
if none exits, start a chain from `Q0.min'` and run `chainLoop`. -/
def cleanOneBiclique (oracle : DivOracle n b) (hb : 3 ≤ b) (V D0 Q0 : Finset (Fin n))
    (A : Finset (Fin r)) (hB : (univ \ A).card = b) (S H : Fin r) (t : Tree r)
    (c0 : Fin n → Fin r) : ChainRes n r :=
  match testBicliqueExits G (s := s) oracle hb V D0 Q0 A hB S H t c0 with
  | some (ex, ot) => ChainRes.exit ex ot
  | none =>
    if hne : Q0.Nonempty then
      let v0 := Q0.min' hne
      let H0 := colorClassOn (V \ D0) c0 H
      match soleNbr G H0 v0 with
      | none => ChainRes.done c0 D0 []
      | some p0 =>
        let bal0 : Unit → (Fin n → Fin b) × Option FixedSchedule.CallTree := fun () => balanceBicliqueDel G oracle hb D0 Q0 s v0
        chainLoop G V A hB S H t H0 bal0 none H0.card
          (Function.update c0 v0 H) (insert p0 (D0.erase v0)) p0 {p0} (Equiv.refl (Fin n))
          [⟨v0, p0, ∅⟩]
    else ChainRes.done c0 D0 []

set_option maxHeartbeats 2000000 in
theorem cleanOneBiclique_spec (oracle : DivOracle n b) {V D0 Q0 : Finset (Fin n)}
    {A : Finset (Fin r)} {hB : (univ \ A).card = b} {S H : Fin r} {t : Tree r}
    {c0 : Fin n → Fin r} (hb : 3 ≤ b)
    (st0 : PhaseState G V A S b s c0 D0) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hnoc0 : NoClique G D0 b) (hQ0 : IsBicliqueComp G D0 Q0 b)
    (hTerm0 : (A = {S} ∧ H = S) ∨ (H ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D0) c0) t ∧ H ∉ internal A S t)) :
    match cleanOneBiclique G (s := s) oracle hb V D0 Q0 A hB S H t c0 with
    | ChainRes.exit ex ot => PhaseExit.Valid G V A s ex ∧ OracleTreeOk b D0.card s ot
    | ChainRes.done c' D' _ =>
      PhaseState G V A S b s c' D' ∧
      NoClique G D' b ∧
      bicliqueCount G D' b < bicliqueCount G D0 b ∧
      ((A = {S} ∧ H = S) ∨ (H ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D') c') t ∧ H ∉ internal A S t)) ∧
      (∀ m ∈ movable G (V \ D0) c0 A H, m ∈ movable G (V \ D') c' A H) ∧
      (∀ k ∈ A.erase H, colorClassOn (V \ D') c' k = colorClassOn (V \ D0) c0 k) := by
  set U0 := V \ D0
  set H0 := colorClassOn U0 c0 H
  have hHA : H ∈ A := hTerm0.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ mem_singleton_self S) (fun h => mem_of_mem_erase h.1)
  have hdeg0 : ∀ x ∈ D0, degIn G D0 x ≤ b := fun x hx => st0.deg_in_D G hd x hx
  have hQ0cl := bicliqueComp_closed G (by omega) hdeg0 hQ0
  have hQ0p := specialComp_props G (by omega) hdeg0 (Or.inr hQ0)
  have hQ0ne : Q0.Nonempty := card_pos.mp (by omega)
  unfold cleanOneBiclique
  cases htest : testBicliqueExits G (s := s) oracle hb V D0 Q0 A hB S H t c0 with
  | some ec =>
    dsimp only
    rcases ec with ⟨ex, calls⟩
    unfold testBicliqueExits at htest
    obtain ⟨v, hvMem, hres⟩ := List.exists_of_findSome?_eq_some htest
    have hvQ0 : v ∈ Q0 := (mem_sort _).mp hvMem
    cases hsn : soleNbr G H0 v with
    | none => rw [hsn] at hres; cases hres
    | some p =>
      rw [hsn] at hres
      have hsolo : nbrsIn G H0 v = {p} := (soleNbr_eq_some_iff G).mp hsn
      have hpH0 : p ∈ H0 := ((mem_nbrsIn G).mp (hsolo.symm ▸ mem_singleton_self p)).1
      have hbal := balanceBicliqueDel_spec G oracle hb st0.dcard hdeg0 hnoc0 hQ0 hvQ0
      exact (soloExchange_spec G (hB := hB) st0 hd hTerm0 (hQ0.1 hvQ0) hpH0 hsolo hbal).1 ex calls hres
  | none =>
    dsimp only
    rw [dite_eq_left hQ0ne]
    set v0 := Q0.min' hQ0ne
    have hv0Q0 : v0 ∈ Q0 := min'_mem Q0 hQ0ne
    have hv0D0 : v0 ∈ D0 := hQ0.1 hv0Q0
    -- Every `v ∈ Q0` is solo in `H0` and its `soloExchange` returned `none`!
    have hallNone : ∀ v ∈ Q0, ∀ p, nbrsIn G H0 v = {p} →
        soloExchange G V D0 A hB S H t c0 v p (fun () => balanceBicliqueDel G oracle hb D0 Q0 s v) = none := by
      intro v hv p hsolo
      unfold testBicliqueExits at htest
      have hf := List.findSome?_eq_none_iff.mp htest v ((mem_sort _).mpr hv)
      rw [(soleNbr_eq_some_iff G).mpr hsolo] at hf
      exact hf
    obtain ⟨p0, hp0H0, hsolo0⟩ := solo_of_deg_eq_b G st0 hd hv0D0 (hQ0p.2.2.1 v0 hv0Q0) hHA
    have hsn0 : soleNbr G H0 v0 = some p0 := (soleNbr_eq_some_iff G).mpr hsolo0
    rw [hsn0]; dsimp only
    -- Prove no `p ∈ H0` is adjacent to all of `nbrsIn G Q0 v0` (by `hallNone` on two nonadjacent vertices in `nbrsIn G Q0 v0`!)
    have hnoP : ∀ p ∈ H0, ¬ (∀ y ∈ nbrsIn G Q0 v0, G.Adj y p) := by
      intro p hpH0 hallY
      have hYcard : (nbrsIn G Q0 v0).card = b := hQ0cl.2.1 v0 hv0Q0
      have h2le : 2 ≤ (nbrsIn G Q0 v0).card := by omega
      obtain ⟨y1, hy1, y2, hy2, hyne⟩ := one_lt_card.mp (by omega : 1 < (nbrsIn G Q0 v0).card)
      have hy1Q0 : y1 ∈ Q0 := ((mem_nbrsIn G).mp hy1).1
      have hy2Q0 : y2 ∈ Q0 := ((mem_nbrsIn G).mp hy2).1
      -- `y1, y2` are both adjacent to `v0` in the bipartite `K_{b,b}`, so `¬ G.Adj y1 y2`!
      have hnotAdj : ¬ G.Adj y1 y2 := by
        obtain ⟨_, X, Y, hXY, hU, _, _, hXi, hYi, _⟩ := hQ0
        have hv0y1 : G.Adj v0 y1 := ((mem_nbrsIn G).mp hy1).2
        have hv0y2 : G.Adj v0 y2 := ((mem_nbrsIn G).mp hy2).2
        rcases mem_union.mp (hU.symm ▸ hv0Q0) with hvX | hvY
        · have h1Y : y1 ∈ Y := (mem_union.mp (hU.symm ▸ hy1Q0)).resolve_left fun h => hXi v0 hvX y1 h hv0y1
          have h2Y : y2 ∈ Y := (mem_union.mp (hU.symm ▸ hy2Q0)).resolve_left fun h => hXi v0 hvX y2 h hv0y2
          exact hYi y1 h1Y y2 h2Y
        · have h1X : y1 ∈ X := (mem_union.mp (hU.symm ▸ hy1Q0)).resolve_right fun h => hYi v0 hvY y1 h hv0y1
          have h2X : y2 ∈ X := (mem_union.mp (hU.symm ▸ hy2Q0)).resolve_right fun h => hYi v0 hvY y2 h hv0y2
          exact hXi y1 h1X y2 h2X
      -- Both `y1, y2` are solos in `H0` and adjacent to `p ∈ H0`, so both have `nbrsIn G H0 = {p}`!
      have hy1solo : nbrsIn G H0 y1 = {p} := by
        obtain ⟨q, _, hq⟩ := solo_of_deg_eq_b G st0 hd (hQ0.1 hy1Q0) (hQ0p.2.2.1 y1 hy1Q0) hHA
        have hpq : p = q := mem_singleton.mp (hq ▸ (mem_nbrsIn G).mpr ⟨hpH0, hallY y1 hy1⟩)
        exact hpq ▸ hq
      have hy2solo : nbrsIn G H0 y2 = {p} := by
        obtain ⟨q, _, hq⟩ := solo_of_deg_eq_b G st0 hd (hQ0.1 hy2Q0) (hQ0p.2.2.1 y2 hy2Q0) hHA
        have hpq : p = q := mem_singleton.mp (hq ▸ (mem_nbrsIn G).mpr ⟨hpH0, hallY y2 hy2⟩)
        exact hpq ▸ hq
      have hbal1 := balanceBicliqueDel_spec G oracle hb st0.dcard hdeg0 hnoc0 hQ0 hy1Q0
      have hse1 := (soloExchange_spec G (hB := hB) st0 hd hTerm0 (hQ0.1 hy1Q0) hpH0 hy1solo hbal1).2
        (hallNone y1 hy1Q0 p hy1solo)
      exact hnotAdj (hse1.2.1 y2 (mem_erase.mpr ⟨hyne.symm, hQ0.1 hy2Q0⟩) hy2solo)
    have hbal0 := balanceBicliqueDel_spec G oracle hb st0.dcard hdeg0 hnoc0 hQ0 hv0Q0
    have hse0 := (soloExchange_spec G (hB := hB) st0 hd hTerm0 hv0D0 hp0H0 hsolo0 hbal0).2
      (hallNone v0 hv0Q0 p0 hsolo0)
    obtain ⟨hp0Immov, hnow0, hst1, hother1, hH1, hmov1, hterm1⟩ := hse0
    have hp0notD0 : p0 ∉ D0 := (mem_sdiff.mp (mem_filter.mp hp0H0).1).2
    have hD1er : (insert p0 (D0.erase v0)).erase p0 = D0.erase v0 := by
      ext x; simp only [mem_erase, mem_insert]
      exact ⟨by rintro ⟨h1, rfl | h2⟩; exact (h1 rfl).elim; exact h2,
        fun ⟨h1, h2⟩ => ⟨fun e => hp0notD0 (e ▸ h2), Or.inr ⟨h1, h2⟩⟩⟩
    have hTerm1 : (A = {S} ∧ H = S) ∨ (H ∈ A.erase S ∧
        Valid A S (AccessTree.edge G (V \ insert p0 (D0.erase v0)) (Function.update c0 v0 H)) t ∧ H ∉ internal A S t) := by
      rcases hTerm0 with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, hterm1 h1 h2 h3, h3⟩
    have hv0p0 : G.Adj v0 p0 := ((mem_nbrsIn G).mp (hsolo0.symm ▸ mem_singleton_self p0)).2
    have hQ0erSub : Q0.erase v0 ⊆ insert p0 (D0.erase v0) := fun x hx =>
      mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hx).1, hQ0.1 (mem_of_mem_erase hx)⟩)
    have hinv1 : ChainInv G V D0 A S H t b s c0 v0 (some Q0) none
        (Function.update c0 v0 H) (insert p0 (D0.erase v0)) p0 {p0} (Equiv.refl (Fin n)) [⟨v0, p0, ∅⟩] := by
      refine ⟨hst1, hTerm1, hmov1, hother1, singleton_subset_iff.mpr hp0H0, mem_singleton_self p0,
        by simp [hv0D0], by simp, by simp, ?_, ?_,
        fun x hx => by simpa [hD1er] using hx, fun _ _ _ _ hxy => hxy,
        ⟨[Q0.erase v0],
          fun R hR => by
            rw [List.mem_singleton.mp hR]
            exact ⟨hQ0erSub, specialComp_erase_connected G hb (Or.inr hQ0) v0,
              Or.inr ⟨Q0, rfl, hQ0, rfl, hv0Q0, hnoP⟩⟩,
          (fun p hp => by simp at hp),
          (fun u hu => by simp at hu),
          fun Q' hQ' => by
            injection hQ' with hEq; subst hEq
            refine ⟨List.mem_cons_self, fun x hx hv0x => ?_⟩
            obtain ⟨hxD1, hxD0⟩ := mem_inter.mp hx
            have hxv : x ≠ v0 := (G.ne_of_adj hv0x).symm
            exact mem_erase.mpr ⟨hxv, hQ0cl.2.2.1 v0 hv0Q0 x hxD0 hv0x⟩⟩,
        fun Q' hQ' hp0not => specialComp_before_step G hQ' hp0not,
        ⟨⟨v0, p0, ∅⟩, [], rfl, rfl, st0.immov_deg_in_D G hd hHA hp0H0 hp0Immov, hv0p0,
          fun w hw hwH0 _ => by
            obtain ⟨hwD1, hwD0⟩ := mem_inter.mp hw
            exact hnow0 w ((mem_insert.mp hwD1).resolve_left (fun e => hp0notD0 (e ▸ hwD0))) hwH0⟩,
        rfl, trivial, (fun _ h => by cases h),
        fun rec hrec => by simp only [List.mem_singleton] at hrec; rw [hrec]; exact hp0Immov⟩
      · ext x; simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          mem_insert, mem_erase, mem_union, mem_sdiff, mem_singleton]
        by_cases hxp : x = p0 <;> by_cases hxv : x = v0 <;> simp [hxp, hxv]
      · rw [hH1]; ext x; simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, mem_insert, mem_erase, mem_union, mem_sdiff, mem_singleton]
        by_cases hxv : x = v0 <;> by_cases hxp : x = p0 <;> simp [hxv, hxp]
    have hloop := chainLoop_spec G (hB := hB) (bal0 := fun () => balanceBicliqueDel G oracle hb D0 Q0 s v0)
      hb st0 hd hHA hv0D0 (Or.inr ⟨Q0, rfl, hQ0, hv0Q0⟩)
      (by simp) hbal0 H0.card
      (Function.update c0 v0 H) (insert p0 (D0.erase v0)) p0 {p0} (Equiv.refl (Fin n)) [⟨v0, p0, ∅⟩]
      (by change H0.card ≤ ({p0} : Finset (Fin n)).card + H0.card; simp) hinv1
    cases hres : chainLoop G V A hB S H t H0 (fun () => balanceBicliqueDel G oracle hb D0 Q0 s v0) none
        H0.card (Function.update c0 v0 H) (insert p0 (D0.erase v0)) p0 {p0} (Equiv.refl (Fin n)) [⟨v0, p0, ∅⟩] with
    | exit ex calls => rw [hres] at hloop; exact hloop
    | done c' D' hist' =>
      rw [hres] at hloop
      obtain ⟨p', usedH', perm', hinv', hnoSp⟩ := hloop
      have hdeg' : ∀ x ∈ D', degIn G D' x ≤ b := fun x hx => hinv'.st.deg_in_D G hd x hx
      have hnoc' : NoClique G D' b := fun Q hQ => by
        by_cases hpQ : p' ∈ Q
        · exact hnoSp Q hpQ (Or.inl hQ)
        · rcases (hinv'.hNoOther Q (Or.inl hQ) hpQ).1 with hcl | hbi
          · exact hnoc0 Q hcl
          · have hc1 : Q.card = b + 1 := hQ.2.1
            have hc2 : Q.card = 2 * b := (bicliqueComp_closed G (by omega) hdeg0 hbi).1
            omega
      have hbicLt : bicliqueCount G D' b < bicliqueCount G D0 b := by
        set L' := (componentsOf G D').filter (fun Q => isBicliqueCompBool G Q b)
        set L0 := (componentsOf G D0).filter (fun Q => isBicliqueCompBool G Q b)
        obtain ⟨hpr', hpw', _⟩ := componentsOf_spec G D'
        obtain ⟨hpr0, hpw0, _⟩ := componentsOf_spec G D0
        have hnd_of_pw : ∀ (D_ : Finset (Fin n)), (componentsOf G D_).Nodup := fun D_ => by
          obtain ⟨hpr_, hpw_, _⟩ := componentsOf_spec G D_
          exact List.Pairwise.imp_of_mem (fun {x y} hx _ hdisj e => by
            obtain ⟨u, hu⟩ := (hpr_ x hx).2.1
            exact Finset.disjoint_left.mp hdisj hu (e ▸ hu)) hpw_
        have hL'nd : L'.Nodup := (hnd_of_pw D').filter _
        have hL0nd : L0.Nodup := (hnd_of_pw D0).filter _
        have hlen' : L'.length = L'.toFinset.card := (List.toFinset_card_of_nodup hL'nd).symm
        have hlen0 : L0.length = L0.toFinset.card := (List.toFinset_card_of_nodup hL0nd).symm
        have hQ0in : Q0 ∈ L0.toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          refine ⟨mem_componentsOf_of_closed_conn G hQ0.1 hQ0ne hQ0cl.2.2.1 hQ0cl.2.2.2,
            (isBicliqueCompBool_iff G (by omega) hQ0.1).mpr hQ0⟩
        have hsub : L'.toFinset ⊆ L0.toFinset.erase Q0 := by
          intro Q hQ
          rw [List.mem_toFinset, List.mem_filter] at hQ
          have hQbi' : IsBicliqueComp G D' Q b := (isBicliqueCompBool_iff G (by omega) (hpr' Q hQ.1).1).mp hQ.2
          have hpnotQ : p' ∉ Q := fun hpQ => hnoSp Q hpQ (Or.inr hQbi')
          obtain ⟨hQsp0, hv0notQ⟩ := hinv'.hNoOther Q (Or.inr hQbi') hpnotQ
          have hQbi0 : IsBicliqueComp G D0 Q b := hQsp0.resolve_left (fun hc => hnoc0 Q hc)
          have hQcl0 := bicliqueComp_closed G (by omega) hdeg0 hQbi0
          refine mem_erase.mpr ⟨fun e => hv0notQ (e ▸ hv0Q0), ?_⟩
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨mem_componentsOf_of_closed_conn G hQbi0.1 (card_pos.mp (by omega)) hQcl0.2.2.1 hQcl0.2.2.2,
            (isBicliqueCompBool_iff G (by omega) hQbi0.1).mpr hQbi0⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem hQ0in] at hle
        have hpos0 : 1 ≤ L0.toFinset.card := card_pos.mpr ⟨Q0, hQ0in⟩
        unfold bicliqueCount; change L'.length < L0.length; rw [hlen', hlen0]; omega
      exact ⟨hinv'.st, hnoc', hbicLt, hinv'.hTerm, hinv'.hMov, hinv'.hOther⟩

/-- Iterate `cleanOneBiclique` until no `K_{b,b}` component remains (or a `PhaseExit` is found). -/
def cleanAllBicliquesLoop (oracle : DivOracle n b) (hb : 3 ≤ b) (V : Finset (Fin n))
    (A : Finset (Fin r)) (hB : (univ \ A).card = b) (S H : Fin r) (t : Tree r) :
    ℕ → (Fin n → Fin r) → Finset (Fin n) → ChainRes n r
  | 0, c, D => ChainRes.done c D []
  | fuel + 1, c, D =>
    match findBicliqueComp G D b with
    | none => ChainRes.done c D []
    | some Q0 =>
      match cleanOneBiclique G (s := s) oracle hb V D Q0 A hB S H t c with
      | ChainRes.exit ex calls => ChainRes.exit ex calls
      | ChainRes.done c' D' _ => cleanAllBicliquesLoop oracle hb V A hB S H t fuel c' D'

def cleanAllBicliques (oracle : DivOracle n b) (hb : 3 ≤ b) (V D0 : Finset (Fin n))
    (A : Finset (Fin r)) (hB : (univ \ A).card = b) (S H : Fin r) (t : Tree r)
    (c0 : Fin n → Fin r) : ChainRes n r :=
  cleanAllBicliquesLoop G (s := s) oracle hb V A hB S H t D0.card c0 D0

/-- Specification of `cleanAllBicliques` (Lemma 9.4 part 1): starting from a `NoClique` side `D0`,
returns either a valid `PhaseExit` (using `≤ 1` oracle call) or a CLEAN `PhaseState` (`IsClean G D' b`),
preserving all `A.erase H` classes and `H`-movables! -/
theorem cleanAllBicliques_spec (oracle : DivOracle n b) {V D0 : Finset (Fin n)}
    {A : Finset (Fin r)} {hB : (univ \ A).card = b} {S H : Fin r} {t : Tree r}
    {c0 : Fin n → Fin r} (hb : 3 ≤ b)
    (st0 : PhaseState G V A S b s c0 D0) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hnoc0 : NoClique G D0 b)
    (hTerm0 : (A = {S} ∧ H = S) ∨ (H ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D0) c0) t ∧ H ∉ internal A S t)) :
    match cleanAllBicliques G (s := s) oracle hb V D0 A hB S H t c0 with
    | ChainRes.exit ex ot => PhaseExit.Valid G V A s ex ∧ OracleTreeOk b D0.card s ot
    | ChainRes.done c' D' _ =>
      PhaseState G V A S b s c' D' ∧
      IsClean G D' b ∧
      ((A = {S} ∧ H = S) ∨ (H ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D') c') t ∧ H ∉ internal A S t)) ∧
      (∀ m ∈ movable G (V \ D0) c0 A H, m ∈ movable G (V \ D') c' A H) ∧
      (∀ k ∈ A.erase H, colorClassOn (V \ D') c' k = colorClassOn (V \ D0) c0 k) := by
  have hgen : ∀ fuel c D,
      bicliqueCount G D b ≤ fuel →
      PhaseState G V A S b s c D →
      NoClique G D b →
      ((A = {S} ∧ H = S) ∨ (H ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D) c) t ∧ H ∉ internal A S t)) →
      match cleanAllBicliquesLoop G (s := s) oracle hb V A hB S H t fuel c D with
      | ChainRes.exit ex ot => PhaseExit.Valid G V A s ex ∧ OracleTreeOk b D.card s ot
      | ChainRes.done c' D' _ =>
        PhaseState G V A S b s c' D' ∧
        IsClean G D' b ∧
        ((A = {S} ∧ H = S) ∨ (H ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D') c') t ∧ H ∉ internal A S t)) ∧
        (∀ m ∈ movable G (V \ D) c A H, m ∈ movable G (V \ D') c' A H) ∧
        (∀ k ∈ A.erase H, colorClassOn (V \ D') c' k = colorClassOn (V \ D) c k) := by
    intro fuel; induction fuel with
    | zero =>
      intro c D hbc st hnoc hTerm
      unfold cleanAllBicliquesLoop
      have hdegD : ∀ x ∈ D, degIn G D x ≤ b := fun x hx => st.deg_in_D G hd x hx
      have hnob : NoBiclique G D b := by
        intro Q hQ
        have hcl := bicliqueComp_closed G (by omega) hdegD hQ
        have hmem := mem_componentsOf_of_closed_conn G hQ.1 (card_pos.mp (by omega)) hcl.2.2.1 hcl.2.2.2
        have hbool := (isBicliqueCompBool_iff G (by omega) hQ.1).mpr hQ
        have hpos : 1 ≤ bicliqueCount G D b := List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem, hbool⟩)
        omega
      exact ⟨st, ⟨hnoc, hnob⟩, hTerm, fun _ h => h, fun _ _ => rfl⟩
    | succ fuel ih =>
      intro c D hbc st hnoc hTerm
      have hdegD : ∀ x ∈ D, degIn G D x ≤ b := fun x hx => st.deg_in_D G hd x hx
      have hfb := findBicliqueComp_spec G (D := D) (by omega) hdegD
      unfold cleanAllBicliquesLoop
      cases hfind : findBicliqueComp G D b with
      | none => exact ⟨st, ⟨hnoc, hfb.2 hfind⟩, hTerm, fun _ h => h, fun _ _ => rfl⟩
      | some Q0 =>
        dsimp only
        have hQ0 := (hfb.1 Q0 hfind).2
        have h1 := cleanOneBiclique_spec G (hB := hB) oracle hb st hd hnoc hQ0 hTerm
        cases hres : cleanOneBiclique G (s := s) oracle hb V D Q0 A hB S H t c with
        | exit ex calls => dsimp only; rw [hres] at h1; exact h1
        | done c1 D1 _ =>
          dsimp only
          rw [hres] at h1
          obtain ⟨hst1, hnoc1, hlt1, hTerm1, hmov1, hother1⟩ := h1
          have h2 := ih c1 D1 (by omega) hst1 hnoc1 hTerm1
          cases hres2 : cleanAllBicliquesLoop G (s := s) oracle hb V A hB S H t fuel c1 D1 with
          | exit ex calls =>
            dsimp only; rw [hres2] at h2
            have hD1eq : D1.card = D.card := hst1.dcard.trans st.dcard.symm
            simpa [hD1eq] using h2
          | done c2 D2 _ =>
            dsimp only
            rw [hres2] at h2
            obtain ⟨hst2, hcl2, hTerm2, hmov2, hother2⟩ := h2
            exact ⟨hst2, hcl2, hTerm2, fun m hm => hmov2 m (hmov1 m hm),
              fun k hk => (hother2 k hk).trans (hother1 k hk)⟩
  -- Bound `bicliqueCount G D0 b ≤ D0.card`
  have hbcLe : bicliqueCount G D0 b ≤ D0.card := by
    obtain ⟨hpr, hpw, _⟩ := componentsOf_spec G D0
    set L := (componentsOf G D0).filter (fun Q => isBicliqueCompBool G Q b)
    have hLsub : ∀ Q ∈ L, Q ⊆ D0 ∧ Q.Nonempty := fun Q hQ =>
      let hp := hpr Q (List.mem_of_mem_filter hQ); ⟨hp.1, hp.2.1⟩
    have hLpw : L.Pairwise Disjoint := hpw.filter _
    have hsum : ∀ (ls : List (Finset (Fin n))), (∀ Q ∈ ls, Q ⊆ D0 ∧ Q.Nonempty) → ls.Pairwise Disjoint →
        ls.length ≤ (ls.foldr (· ∪ ·) ∅).card := by
      intro ls; induction ls with
      | nil => intro _ _; simp
      | cons Q qs ih =>
        intro hsub hpw'
        obtain ⟨hdisj, hpw_tl⟩ := List.pairwise_cons.mp hpw'
        have h1 := ih (fun K hK => hsub K (List.mem_cons_of_mem _ hK)) hpw_tl
        have hdQ : Disjoint Q (qs.foldr (· ∪ ·) ∅) := by
          refine Finset.disjoint_left.mpr fun x hxQ hxU => ?_
          have hmem : ∀ (ms : List (Finset (Fin n))), x ∈ ms.foldr (· ∪ ·) ∅ → ∃ K ∈ ms, x ∈ K := by
            intro ms; induction ms with
            | nil => simp
            | cons M ms ih2 =>
              intro hx; rcases mem_union.mp hx with h | h
              · exact ⟨M, List.mem_cons_self, h⟩
              · obtain ⟨K, hK, hxK⟩ := ih2 h; exact ⟨K, List.mem_cons_of_mem _ hK, hxK⟩
          obtain ⟨K, hK, hxK⟩ := hmem qs hxU
          exact Finset.disjoint_left.mp (hdisj K hK) hxQ hxK
        have hQpos : 1 ≤ Q.card := card_pos.mpr (hsub Q List.mem_cons_self).2
        simp only [List.length_cons, List.foldr_cons, card_union_of_disjoint hdQ]
        omega
    have hfoldSub : L.foldr (· ∪ ·) ∅ ⊆ D0 := by
      have hg : ∀ (ls : List (Finset (Fin n))), (∀ Q ∈ ls, Q ⊆ D0) → ls.foldr (· ∪ ·) ∅ ⊆ D0 := by
        intro ls; induction ls with
        | nil => intro _; exact empty_subset _
        | cons Q qs ih =>
          intro h; exact union_subset (h Q List.mem_cons_self) (ih fun K hK => h K (List.mem_cons_of_mem _ hK))
      exact hg L fun Q hQ => (hLsub Q hQ).1
    exact (hsum L hLsub hLpw).trans (card_le_card hfoldSub)
  exact hgen D0.card c0 D0 hbcLe st0 hnoc0 hTerm0

end KKMS.FixedChainLoop
