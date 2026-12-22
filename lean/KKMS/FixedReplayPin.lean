module

public import KKMS.FixedReplayCore

@[expose] public section

/-!
# Section 9.9 & Lemma 9.11 Pinning Helpers (`b = 2, a ≥ 4`)

Implements the prescribed-entrant replay (`sec:pin`) and the pinning tests used by both
Section 9.9 (request continuation via an original `K_4`) and Lemma 9.11 (`lem:pay`):

1. `soloExchange_calls_eq`: `soloExchange` returns exact `(bal ()).2` calls (so `0` when using `balanceTwo`).
2. `oddCycle_missH_exit`: if `p`'s unique `X`-neighbor `c` misses `H1`, exit with `calls = 0`;
   otherwise `c` hits `H1` and `c ∉ sv.M → degIn G (insert p O) c ≤ 3`.
3. `pinMarkLift`: unified lift from any balanced 3-coloring on `Gfin` over `Dfin ∪ (Cfin.erase m)`
   via `exportMarkX_avoidH` + `FixedLocalEngine.liftChain` to `PhaseExit.equal` (`calls = 0`).
4. `prescribedReplayInd`: step-by-step prescribed replay with `p` kept separate, producing either
   a valid `DelChainValid ∅ ∅ 2` + double-port trace for surviving vertices `t` with `N_B(t) ⊆ D`,
   or an unreplaced failure item `it ∈ sv.exh.sched` with `it.c = c` and `it.u1, it.u2 ∈ K`.
5. `pinScheduled_exit_or_k4`: for `c ∉ sv.C`, returns `PhaseExit` (`calls = 0`) OR an original `K_4`
   `(p, it.u1, it.u2, c)` with `K = {it.u1, it.u2}`.
6. `pinSurviving_deg1_exit_or_adj` & `pinSurviving_deg2_exit_or_hit`: for `c = sv.cT G t ∈ sv.U`,
   returns `PhaseExit` (`calls = 0`) OR `G.Adj p t` (when `deg_X(t) = 1`) / an unreplaced scheduled
   pair on `K` whose center hits `t` (when `deg_X(t) ≥ 2` and `N_B(t) ⊆ D`).
-/

namespace KKMS.FixedReplayPin

open SimpleGraph Finset FixedPhase LeafRouting AccessTree FixedOneInacc FixedBalance
  FixedChains FixedChainLoop FixedLocalEngine FixedLocalTest FixedHelpers FixedCounting FixedReplayCore

variable {n r b s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-! ### 1. Exact call count of `soloExchange` -/

/-- Synchronization predicate between a logical `SavedTwo` and its pure-data `SavedTwoData`. -/
abbrev SavedTwoSync (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Finset (Fin n)} {A : Finset (Fin r)} {s : ℕ}
    (sv : SavedTwo G V A s) (sd : SavedTwoData n r) : Prop :=
  sv.env.S = sd.hs.S ∧ sv.env.c = sd.hs.c ∧ sv.env.D = sd.hs.D ∧
  sv.env.X = sd.hs.X ∧ sv.env.Hs = sd.hs.Hs ∧ sv.env.omitW = sd.hs.omitW ∧
  sv.exh.Gcur = sd.exh.Gcur ∧ sv.exh.Dcur = sd.exh.Dcur ∧ sv.exh.Ccur = sd.exh.Ccur ∧
  sv.exh.q = sd.exh.q ∧ sv.exh.sched = sd.exh.sched

lemma savedTwoSync_eq {V : Finset (Fin n)} {A : Finset (Fin r)}
    {sv : SavedTwo G V A s} {sd : SavedTwoData n r} (h : SavedTwoSync G sv sd) :
    sv.B = sd.B ∧ sv.U0 = sd.U0 V ∧ sv.X0 = sd.X0 V ∧ sv.M = sd.M G V A ∧
    sv.D = sd.D ∧ sv.C = sd.C ∧ sv.q = sd.q ∧ sv.Y = sd.Y G ∧ sv.T = sd.T G ∧
    sv.cT G = sd.cT G := by
  obtain ⟨_, hc, hD, hX, _, _, _, hDc, hCc, hq, _⟩ := h
  refine ⟨hD, ?_, ?_, ?_, hDc, hCc, hq, ?_, ?_, ?_⟩
  · unfold SavedTwo.U0 SavedTwoData.U0; rw [hD]
  · unfold SavedTwo.X0 SavedTwoData.X0; rw [hD, hc, hX]
  · unfold SavedTwo.M SavedTwoData.M; rw [hD, hc, hX]
  · unfold SavedTwo.Y SavedTwoData.Y SavedTwo.D SavedTwo.C SavedTwoData.D SavedTwoData.C; rw [hDc, hCc]
  · unfold SavedTwo.T SavedTwoData.T SavedTwo.Y SavedTwoData.Y SavedTwo.D SavedTwo.C SavedTwoData.D SavedTwoData.C
    rw [hDc, hCc]
  · funext t; unfold SavedTwo.cT SavedTwoData.cT SavedTwo.C SavedTwoData.C; rw [hCc]

/-- Every `some (ex, ot)` returned by `soloExchange` uses exact `ot = (bal ()).2`! -/
lemma soloExchange_tree_eq {V D : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S H : Fin r} {t : Tree r} {c : Fin n → Fin r} {v p : Fin n}
    {bal : Unit → (Fin n → Fin b) × Option FixedSchedule.CallTree}
    {ex : PhaseExit n r} {ot : Option FixedSchedule.CallTree}
    (h : soloExchange G V D A hB S H t c v p bal = some (ex, ot)) :
    ot = (bal ()).2 := by
  unfold soloExchange at h
  dsimp only at h
  by_cases hmov : p ∈ movable G (V \ D) c A H
  · rw [ite_eq_left hmov] at h
    cases hexp : exportFromTerminal G (V \ D) c A S t H p with
    | none => simp [hexp] at h
    | some c1 =>
      simp only [hexp, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.symm
  · rw [ite_eq_right hmov] at h
    cases hfind : ((D.erase v).sort (· ≤ ·)).find?
        (fun w => decide (nbrsIn G (colorClassOn (V \ D) c H) w = {p} ∧ ¬ G.Adj v w)) with
    | none => rw [hfind] at h; simp at h
    | some w =>
      rw [hfind] at h; dsimp only at h
      cases hfin : (List.finRange b).find?
          (fun j => decide (∀ x ∈ colorClassOn (D.erase v) (bal ()).1 j, ¬ G.Adj p x)) with
      | some j =>
        rw [hfin] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact h.2.symm
      | none =>
        rw [hfin] at h; dsimp only at h
        by_cases hHS : H = S
        · rw [ite_eq_left hHS] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact h.2.symm
        · rw [ite_eq_right hHS] at h
          cases hhd : ((movable G (V \ D) c A H).sort (· ≤ ·)).head? with
          | none => rw [hhd] at h; simp at h
          | some mH =>
            rw [hhd] at h; dsimp only at h
            cases hexp : exportFromTerminal G (V \ D) c A S t H mH with
            | none => rw [hexp] at h; simp at h
            | some c1 =>
              rw [hexp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
              exact h.2.symm

/-! ### 2. `oddCycle_missH_exit`: `c` missing `H1` exits (`calls = 0`), else `deg_{B1}(c) ≤ 3` -/

/-- Computable Section 9.9 miss-`H1` check & exit (`oddCycle_missH_exit_fn`). -/
def oddCycle_missH_exit_fn (s : ℕ) (V O : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (H : Fin r) (c1 : Fin n → Fin r) (p c : Fin n) : Option (PhaseExit n r) :=
  let H1 := colorClassOn (V \ insert p O) c1 H
  if ∃ z ∈ H1, G.Adj c z then none
  else
    let c2 := shiftVacancyToH_avoidX_fn G V (insert p O) sd.hs H c1
    let c3 := Function.update (Function.update c2 c H) p sd.hs.X
    some (.equal (mergeColor O A hB c3 (balanceTwo G O s)))

set_option maxHeartbeats 1200000 in
theorem oddCycle_missH_exit_fn_spec {V O : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {H : Fin r} {c1 : Fin n → Fin r} {p c : Fin n} {sd : SavedTwoData n r}
    (sv : SavedTwo G V A s) (hval : sd.Valid G V A s) (hSync : SavedTwoSync G sv sd)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hH : H ∈ sv.env.Hs)
    (st1 : PhaseState G V A sv.env.S 2 s c1 (insert p O))
    (hpnotO : p ∉ O) (hbipO : IsBipartiteOn G O)
    (hdegB1 : ∀ x ∈ insert p O, degIn G (insert p O) x ≤ 2)
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn (V \ insert p O) c1 k = colorClassOn (V \ sv.env.D) sv.env.c k)
    (hMovKeep : movable G (V \ sv.env.D) sv.env.c A H ⊆ colorClassOn (V \ insert p O) c1 H)
    (hcX : c ∈ sv.X0) (hpUniqueX : ∀ x ∈ sv.X0, G.Adj p x ↔ x = c) :
    match oddCycle_missH_exit_fn G s V O A hB sd H c1 p c with
    | some ex => ex.Valid G V A s
    | none =>
      (∃ z ∈ colorClassOn (V \ insert p O) c1 H, G.Adj c z) ∧
      (c ∉ sv.M → degIn G (insert p O) c ≤ 3) := by
  set B1 := insert p O
  set U1 := V \ B1
  set H1 := colorClassOn U1 c1 H
  have hHA : H ∈ A := mem_of_mem_erase (sv.env.hHs hH)
  have hXA : sv.env.X ∈ A := mem_of_mem_erase sv.env.hX
  have hXneH : sv.env.X ≠ H := fun e => sv.env.hXnotHs (e ▸ hH)
  have hXeq1 : colorClassOn U1 c1 sv.env.X = sv.X0 :=
    hOtherEq sv.env.X (mem_erase.mpr ⟨hXneH, hXA⟩)
  unfold oddCycle_missH_exit_fn
  by_cases hcH1 : ∃ z ∈ H1, G.Adj c z
  · rw [ite_eq_left hcH1]; dsimp only
    refine ⟨hcH1, fun hcNotM => ?_⟩
    have hcU1 : c ∈ U1 := (mem_filter.mp (hXeq1.symm ▸ hcX)).1
    have hcV : c ∈ V := sdiff_subset hcU1
    have hHitA : ∀ k ∈ A.erase sv.env.X, 1 ≤ degIn G (colorClassOn U1 c1 k) c := by
      intro k hk
      by_cases hkH : k = H
      · subst k
        obtain ⟨z, hzH1, hcz⟩ := hcH1
        exact card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨hzH1, hcz⟩⟩
      · have hkEq := hOtherEq k (mem_erase.mpr ⟨hkH, mem_of_mem_erase hk⟩)
        have hnotMov : ¬ (∃ k' ∈ A, k' ≠ sv.env.X ∧ ∀ y ∈ colorClassOn sv.U0 sv.env.c k', ¬ G.Adj c y) := by
          intro h; exact hcNotM (mem_filter.mpr ⟨hcX, h⟩)
        push Not at hnotMov
        obtain ⟨z, hz, hcz⟩ := hnotMov k (mem_of_mem_erase hk) (mem_erase.mp hk).1
        exact card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨hkEq.symm ▸ hz, hcz⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑(A.erase sv.env.X)) (fun k => nbrsIn G (colorClassOn U1 c1 k) c) := by
      intro k1 _ k2 _ hne
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      have h1 := (mem_filter.mp ((mem_nbrsIn G).mp hz1).1).2
      have h2 := (mem_filter.mp ((mem_nbrsIn G).mp hz2).1).2
      exact hne (h1.symm.trans h2)
    have hsubU1 : (A.erase sv.env.X).biUnion (fun k => nbrsIn G (colorClassOn U1 c1 k) c) ⊆ nbrsIn G U1 c := by
      intro z hz
      obtain ⟨k, _, hzk⟩ := mem_biUnion.mp hz
      obtain ⟨hzCk, hcz⟩ := (mem_nbrsIn G).mp hzk
      exact (mem_nbrsIn G).mpr ⟨(mem_filter.mp hzCk).1, hcz⟩
    have hge1 : (A.erase sv.env.X).card ≤ degIn G U1 c := by
      have h1 := card_le_card hsubU1
      rw [card_biUnion hdisj] at h1
      have h2 : (A.erase sv.env.X).card ≤ ∑ k ∈ A.erase sv.env.X, degIn G (colorClassOn U1 c1 k) c := by
        simpa using Finset.sum_le_sum fun k hk => hHitA k hk
      exact h2.trans h1
    have hAcard : A.card + 2 = r := st1.hAb
    have hAerCard : (A.erase sv.env.X).card = r - 3 := by
      rw [card_erase_of_mem hXA]; omega
    have hsp : degIn G U1 c + degIn G B1 c = degIn G V c := degIn_sdiff G st1.sub c
    have hleR := hd c hcV
    have h3leR : 3 ≤ r := by
      have : 1 ≤ A.card := card_pos.mpr ⟨sv.env.X, hXA⟩; omega
    omega
  · rw [ite_eq_right hcH1]; dsimp only
    push Not at hcH1
    obtain ⟨hS, hc, hD, hX, hHs, _, _, _, _, _, _⟩ := hSync
    obtain ⟨hc2A, hc2Prop, hc2Short, hc2Hsub, hc2Xeq, hc2Full⟩ :=
      shiftVacancyToH_avoidX_fn_spec G hval.1 (hHs ▸ hH) st1.colA st1.proper
        (hS ▸ st1.short) (hS ▸ st1.full) (hD ▸ hc ▸ hOtherEq) (hD ▸ hc ▸ hMovKeep)
    rw [← hX, ← hD, ← hc] at hc2Xeq
    set c2 := shiftVacancyToH_avoidX_fn G V (insert p O) sd.hs H c1
    have hpV : p ∈ V := st1.sub (mem_insert_self p O)
    have hcX0 : c ∈ colorClassOn (V \ sv.env.D) sv.env.c sv.env.X := hcX
    have hcU1 : c ∈ U1 := (mem_filter.mp (hc2Xeq.symm ▸ hcX0)).1
    have hcNotB1 : c ∉ B1 := (mem_sdiff.mp hcU1).2
    have hpcNe : p ≠ c := fun e => hcNotB1 (e ▸ mem_insert_self p O)
    have hVO : V \ O = insert p U1 := by
      ext x; simp only [U1, B1, mem_sdiff, mem_insert]
      by_cases hxp : x = p
      · subst x; simp [hpV, hpnotO]
      · simp [hxp]
    set c3 : Fin n → Fin r := Function.update (Function.update c2 c H) p sv.env.X
    have hpNotU1 : p ∉ U1 := fun h => (mem_sdiff.mp h).2 (mem_insert_self p O)
    have hc2Xmem : c ∈ colorClassOn (V \ B1) c2 sv.env.X := hc2Xeq.symm ▸ hcX0
    have hc2c : c2 c = sv.env.X := (mem_filter.mp hc2Xmem).2
    have hc3Class : ∀ k ∈ A, colorClassOn (V \ O) c3 k =
        if k = H then insert c (colorClassOn U1 c2 H)
        else if k = sv.env.X then insert p (sv.X0.erase c)
        else colorClassOn U1 c2 k := by
      intro k _
      by_cases hkH : k = H
      · subst k; rw [ite_eq_left rfl]
        ext x; simp only [colorClassOn, mem_filter, mem_insert, hVO, c3]
        by_cases hxp : x = p
        · subst x; simp [hXneH, hpcNe, hpNotU1]
        · by_cases hxc : x = c
          · subst x; simp [hpcNe.symm, hcU1]
          · simp [hxp, hxc]
      · rw [ite_eq_right hkH]
        by_cases hkX : k = sv.env.X
        · subst k; rw [ite_eq_left rfl]
          ext x; simp only [colorClassOn, mem_filter, mem_insert, mem_erase, hVO, c3]
          change ((x = p ∨ x ∈ U1) ∧ Function.update (Function.update c2 c H) p sv.env.X x = sv.env.X) ↔
            x = p ∨ x ≠ c ∧ x ∈ colorClassOn (V \ sv.env.D) sv.env.c sv.env.X
          rw [← hc2Xeq]
          simp only [colorClassOn, mem_filter]
          by_cases hxp : x = p
          · subst x; simp
          · by_cases hxc : x = c
            · subst x; simp [hpcNe.symm, hXneH.symm]
            · simp [hxp, hxc, U1]
        · rw [ite_eq_right hkX]
          ext x; simp only [colorClassOn, mem_filter, mem_insert, hVO, c3]
          by_cases hxp : x = p
          · subst x; simp [hpNotU1, Ne.symm hkX]
          · by_cases hxc : x = c
            · subst x; simp [hpcNe.symm, Ne.symm hkH, hc2c, Ne.symm hkX]
            · simp [hxp, hxc]
    have hc3A : ∀ x ∈ V \ O, c3 x ∈ A := by
      intro x hx; rw [hVO] at hx
      rcases mem_insert.mp hx with hxp | hxU1
      · rw [hxp]; simp [c3, hXA]
      · by_cases hxc : x = c
        · subst x; simp [c3, hpcNe.symm, hHA]
        · simp [c3, (show x ≠ p from fun e => hpNotU1 (e ▸ hxU1)), hxc, hc2A x hxU1]
    have hc3Prop : IsProperOn G (V \ O) r c3 := by
      intro x hx y hy hxy
      have hne : x ≠ y := G.ne_of_adj hxy
      rw [hVO] at hx hy
      rcases mem_insert.mp hx with hxp | hxU1 <;> rcases mem_insert.mp hy with hyp | hyU1
      · exact (hne (hxp.trans hyp.symm)).elim
      · rw [hxp] at hxy ⊢
        have hyp : y ≠ p := fun e => hpNotU1 (e ▸ hyU1)
        by_cases hyc : y = c
        · subst y; simp [c3, hpcNe.symm, hXneH]
        · simp only [c3, Function.update_self, Function.update_of_ne hyp, Function.update_of_ne hyc]
          intro heq
          have hyX : y ∈ sv.X0 := by
            change y ∈ colorClassOn (V \ sv.env.D) sv.env.c sv.env.X
            rw [← hc2Xeq]; exact mem_filter.mpr ⟨hyU1, heq.symm⟩
          exact hyc ((hpUniqueX y hyX).mp hxy)
      · rw [hyp] at hxy ⊢
        have hxp : x ≠ p := fun e => hpNotU1 (e ▸ hxU1)
        by_cases hxc : x = c
        · subst x; simp [c3, hpcNe.symm, hXneH.symm]
        · simp only [c3, Function.update_self, Function.update_of_ne hxp, Function.update_of_ne hxc]
          intro heq
          have hxX : x ∈ sv.X0 := by
            change x ∈ colorClassOn (V \ sv.env.D) sv.env.c sv.env.X
            rw [← hc2Xeq]; exact mem_filter.mpr ⟨hxU1, heq⟩
          exact hxc ((hpUniqueX x hxX).mp hxy.symm)
      · have hxp : x ≠ p := fun e => hpNotU1 (e ▸ hxU1)
        have hyp : y ≠ p := fun e => hpNotU1 (e ▸ hyU1)
        by_cases hxc : x = c <;> by_cases hyc : y = c
        · exact (hne (hxc.trans hyc.symm)).elim
        · subst x; simp only [c3, Function.update_of_ne hxp, Function.update_of_ne hyp,
            Function.update_self, Function.update_of_ne hyc]
          intro heq
          exact hcH1 y (hc2Hsub (mem_filter.mpr ⟨hyU1, heq.symm⟩)) hxy
        · subst y; simp only [c3, Function.update_of_ne hxp, Function.update_of_ne hyp,
            Function.update_self, Function.update_of_ne hxc]
          intro heq
          exact hcH1 x (hc2Hsub (mem_filter.mpr ⟨hxU1, heq⟩)) hxy.symm
        · simp only [c3, Function.update_of_ne hxp, Function.update_of_ne hyp,
            Function.update_of_ne hxc, Function.update_of_ne hyc]
          exact hc2Prop x hxU1 y hyU1 hxy
    have hc3Card : ∀ k ∈ A, (colorClassOn (V \ O) c3 k).card = s := by
      intro k hk; rw [hc3Class k hk]
      by_cases hkH : k = H
      · subst k; rw [ite_eq_left rfl]
        have hcNotH2 : c ∉ colorClassOn U1 c2 H := fun h => hXneH (hc2c.symm.trans (mem_filter.mp h).2)
        rw [card_insert_of_notMem hcNotH2]; exact hc2Short
      · rw [ite_eq_right hkH]
        by_cases hkX : k = sv.env.X
        · subst k; rw [ite_eq_left rfl]
          have hpNotX : p ∉ sv.X0.erase c := fun h => by
            have hpX0 : p ∈ colorClassOn (V \ sv.env.D) sv.env.c sv.env.X := mem_of_mem_erase h
            rw [← hc2Xeq] at hpX0
            exact hpNotU1 (mem_filter.mp hpX0).1
          rw [card_insert_of_notMem hpNotX, card_erase_of_mem hcX]
          have hXcard : sv.X0.card = s := sv.env.st.full sv.env.X sv.env.hX
          have hpos : 1 ≤ sv.X0.card := card_pos.mpr ⟨c, hcX⟩
          omega
        · rw [ite_eq_right hkX]; exact hc2Full k (mem_erase.mpr ⟨hkH, hk⟩)
    have hOcard : O.card = 2 * s := by
      have h1 := st1.dcard; rw [card_insert_of_notMem hpnotO] at h1; omega
    have hOsub : O ⊆ V := Subset.trans (subset_insert p O) st1.sub
    have hOdeg : ∀ x ∈ O, degIn G O x ≤ 2 := fun x hx =>
      (degIn_mono G (subset_insert p O) x).trans (hdegB1 x (mem_insert_of_mem hx))
    have hg : IsEqualOn G O 2 (balanceTwo G O s) := balanceTwo_spec G hOcard hbipO hOdeg
    have hgCard : ∀ j : Fin 2, (colorClassOn O (balanceTwo G O s) j).card = s :=
      equal_class_card G (by omega) hOcard hg
    set f := mergeColor O A hB c3 (balanceTwo G O s)
    obtain ⟨hfProp, hfAcc, hfInacc⟩ := mergeColor_spec G hOsub hc3A hc3Prop hg.1
    have hfEq : IsEqualOn G V r f := by
      refine ⟨hfProp, fun k1 k2 => ?_⟩
      have hcard : ∀ k : Fin r, (colorClassOn V f k).card = s := fun k => by
        by_cases hkA : k ∈ A
        · rw [hfAcc k hkA]; exact hc3Card k hkA
        · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB hkA
          rw [hfInacc j]; exact hgCard j
      rw [hcard k1, hcard k2]
    rw [← hX]; exact hfEq

/-! ### 3. `pinMarkLift`: unified mark-export + `liftChain` exit (`calls = 0`) -/

/-- Computable Section 9.9 / Lemma 9.11 mark-export + `liftChain_fn` exit (`pinMarkLift_fn`). -/
def pinMarkLift_fn (V B1 : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (H : Fin r) (c1 : Fin n → Fin r)
    (recs : List (DelRec n)) (f3 : Fin n → Fin 3) : PhaseExit n r :=
  match exportMarkX_avoidH_fn G V B1 sd.hs H c1 with
  | none => .equal c1
  | some (m, c2) =>
    let d0 : Fin r := inaccEmb A hB ⟨0, by omega⟩
    let d1 : Fin r := inaccEmb A hB ⟨1, by omega⟩
    let emb3 : Fin 3 → Fin r := fun j => if j.val = 0 then d0 else if j.val = 1 then d1 else sd.hs.X
    let Lset : Finset (Fin r) := {d0, d1, sd.hs.X}
    let f : Fin n → Fin r := fun x => if x = m then sd.hs.S else emb3 (f3 x)
    let f0 := liftChain_fn (b := 2) (W := ∅) Lset recs f
    let W := B1 ∪ (sd.X0 V).erase m
    .equal fun x => if x ∈ W then f0 x else c2 x

set_option maxHeartbeats 1200000 in
theorem pinMarkLift_fn_spec {V B1 Dfin Cfin : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {H : Fin r} {c1 : Fin n → Fin r} {Gfin : SimpleGraph (Fin n)} {recs : List (DelRec n)} {q : ℕ}
    {sd : SavedTwoData n r} {f3 : Fin n → Fin 3}
    (sv : SavedTwo G V A s) (hval : sd.Valid G V A s) (hSync : SavedTwoSync G sv sd)
    (hH : H ∈ sv.env.Hs)
    (st1 : PhaseState G V A sv.env.S 2 s c1 B1)
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn (V \ B1) c1 k = colorClassOn (V \ sv.env.D) sv.env.c k)
    (hdel : DelChainValid ∅ ∅ 2 G Gfin B1 Dfin sv.X0 Cfin recs)
    (hq : q + recs.length = s)
    (hMsubCfin : sv.M ⊆ Cfin)
    (hColor : ∀ m ∈ sv.M,
      IsProperOn Gfin (Dfin ∪ Cfin.erase m) 3 f3 ∧
      ∀ j : Fin 3, (colorClassOn (Dfin ∪ Cfin.erase m) f3 j).card = q) :
    (pinMarkLift_fn G V B1 A hB sd H c1 recs f3).Valid G V A s := by
  have hEq := savedTwoSync_eq G hSync
  obtain ⟨hS, hc, hD, hX, hHs, _, _, _, _, _, _⟩ := hSync
  have hexp := exportMarkX_avoidH_fn_spec G hval.1 (hHs ▸ hH) st1.colA st1.proper
    (hS ▸ st1.short) (hS ▸ st1.full) (hD ▸ hc ▸ hOtherEq)
  unfold pinMarkLift_fn
  cases hres : exportMarkX_avoidH_fn G V B1 sd.hs H c1 with
  | none => rw [hres] at hexp; exact hexp.elim
  | some mc2 =>
    rcases mc2 with ⟨m, c2⟩
    rw [hres] at hexp; dsimp only at hexp ⊢
    obtain ⟨hmM, hc2A, hc2Prop, hc2Xeq, _, _, hc2Full⟩ := hexp
    rw [← hX] at hc2Full
    rw [← hX, ← hD, ← hc] at hmM hc2Xeq
    obtain ⟨hf3Prop, hf3Card⟩ := hColor m hmM
    have hmCfin : m ∈ Cfin := hMsubCfin hmM
    have hXneH : sv.env.X ≠ H := fun e => sv.env.hXnotHs (e ▸ hH)
    have hXA : sv.env.X ∈ A := mem_of_mem_erase sv.env.hX
    have hXneS : sv.env.X ≠ sv.env.S := (mem_erase.mp sv.env.hX).1
    have hXeq1 : colorClassOn (V \ B1) c1 sv.env.X = sv.X0 :=
      hOtherEq sv.env.X (mem_erase.mpr ⟨hXneH, hXA⟩)
    have hXsubU1 : sv.X0 ⊆ V \ B1 := by rw [← hXeq1]; exact filter_subset _ _
    have hDisjBX : Disjoint B1 sv.X0 :=
      Finset.disjoint_left.mpr fun x hxB hxX => (mem_sdiff.mp (hXsubU1 hxX)).2 hxB
    have hDisjDC : Disjoint Dfin Cfin := by
      cases recs with
      | nil => obtain ⟨_, rfl, rfl⟩ := hdel; exact hDisjBX
      | cons dr _ =>
        obtain ⟨hrec, _, rfl, rfl, _⟩ := hdel
        exact Disjoint.mono sdiff_subset (erase_subset _ _) hrec.1
    have hmNotD : m ∉ Dfin := Finset.disjoint_right.mp hDisjDC hmCfin
    let d0 : Fin r := inaccEmb A hB ⟨0, by omega⟩
    let d1 : Fin r := inaccEmb A hB ⟨1, by omega⟩
    have hd0NotA : d0 ∉ A := inaccEmb_not_mem A hB ⟨0, by omega⟩
    have hd1NotA : d1 ∉ A := inaccEmb_not_mem A hB ⟨1, by omega⟩
    have hd01 : d0 ≠ d1 := fun e => by have := (inaccEmb A hB).injective e; simp at this
    have hd0X : d0 ≠ sv.env.X := fun e => hd0NotA (e ▸ hXA)
    have hd1X : d1 ≠ sv.env.X := fun e => hd1NotA (e ▸ hXA)
    let emb3 : Fin 3 → Fin r := fun j => if j.val = 0 then d0 else if j.val = 1 then d1 else sv.env.X
    have hemb3Inj : Function.Injective emb3 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [emb3] at hab ⊢
      · exact (hd01 hab).elim
      · exact (hd0X hab).elim
      · exact (hd01 hab.symm).elim
      · exact (hd1X hab).elim
      · exact (hd0X hab.symm).elim
      · exact (hd1X hab.symm).elim
    let Lset : Finset (Fin r) := {d0, d1, sv.env.X}
    have hLcard : Lset.card = 2 + 1 := by
      rw [card_insert_of_notMem (by simp [hd01, hd0X]), card_pair hd1X]
    have hemb3Mem : ∀ j : Fin 3, emb3 j ∈ Lset := fun j => by
      fin_cases j <;> simp [emb3, Lset]
    have hSnotL : sv.env.S ∉ Lset := by
      simp only [Lset, mem_insert, mem_singleton]; push Not
      exact ⟨fun e => hd0NotA (e ▸ sv.env.st.hSA), fun e => hd1NotA (e ▸ sv.env.st.hSA), hXneS.symm⟩
    let f : Fin n → Fin r := fun x => if x = m then sv.env.S else emb3 (f3 x)
    have hUnionEq : Dfin ∪ Cfin ∪ ∅ = Dfin ∪ Cfin := union_empty _
    have hfProp : IsProperOn Gfin (Dfin ∪ Cfin ∪ ∅) r f := by
      rw [hUnionEq]; intro x hx y hy hxy
      by_cases hxm : x = m <;> by_cases hym : y = m
      · exact (Gfin.ne_of_adj hxy (hxm.trans hym.symm)).elim
      · simp only [f, ite_eq_left hxm, ite_eq_right hym]
        exact fun e => hSnotL (e ▸ hemb3Mem (f3 y))
      · simp only [f, ite_eq_right hxm, ite_eq_left hym]
        exact fun e => hSnotL (e.symm ▸ hemb3Mem (f3 x))
      · simp only [f, ite_eq_right hxm, ite_eq_right hym]
        have hx' : x ∈ Dfin ∪ Cfin.erase m := by
          rcases mem_union.mp hx with h | h; exact mem_union_left _ h; exact mem_union_right _ (mem_erase.mpr ⟨hxm, h⟩)
        have hy' : y ∈ Dfin ∪ Cfin.erase m := by
          rcases mem_union.mp hy with h | h; exact mem_union_left _ h; exact mem_union_right _ (mem_erase.mpr ⟨hym, h⟩)
        exact fun e => hf3Prop x hx' y hy' hxy (hemb3Inj e)
    obtain ⟨_, hf0Prop, hf0L, hf0Out⟩ :=
      liftChain_fn_spec (b := 2) (Lset := Lset) (by omega) hLcard hdel f hfProp
    set f0 := liftChain_fn (b := 2) (W := ∅) Lset recs f
    have hfLcard : ∀ α ∈ Lset, (colorClassOn (Dfin ∪ Cfin ∪ ∅) f α).card = q := by
      intro α hα; rw [hUnionEq]
      have hexJ : ∃ j : Fin 3, emb3 j = α := by
        simp only [Lset, mem_insert, mem_singleton] at hα
        rcases hα with rfl | rfl | rfl
        · exact ⟨⟨0, by omega⟩, rfl⟩
        · exact ⟨⟨1, by omega⟩, rfl⟩
        · exact ⟨⟨2, by omega⟩, rfl⟩
      obtain ⟨j, rfl⟩ := hexJ
      have heq : colorClassOn (Dfin ∪ Cfin) f (emb3 j) = colorClassOn (Dfin ∪ Cfin.erase m) f3 j := by
        ext x; simp only [colorClassOn, mem_filter, mem_union, mem_erase, f]
        by_cases hxm : x = m
        · subst x; simp [hmNotD, (show sv.env.S ≠ emb3 j from fun e => hSnotL (e ▸ hemb3Mem j))]
        · simp [hxm, hemb3Inj.eq_iff]
      rw [heq]; exact hf3Card j
    have hf0CardL : ∀ α ∈ Lset, (colorClassOn (B1 ∪ sv.X0) f0 α).card = s := by
      intro α hα
      have h1 := hf0L α hα
      rw [union_empty, hfLcard α hα, hq] at h1; exact h1
    have hf0OutS : colorClassOn (B1 ∪ sv.X0) f0 sv.env.S = {m} := by
      have h1 := hf0Out sv.env.S hSnotL
      rw [union_empty, union_empty] at h1; rw [h1]
      ext x; simp only [colorClassOn, mem_filter, mem_singleton, f]
      constructor
      · rintro ⟨_, hfx⟩
        by_cases hxm : x = m
        · exact hxm
        · rw [ite_eq_right hxm] at hfx; exact (hSnotL (hfx ▸ hemb3Mem (f3 x))).elim
      · rintro rfl; exact ⟨mem_union_right _ hmCfin, ite_eq_left rfl⟩
    have hf0OutOther : ∀ k, k ∉ Lset → k ≠ sv.env.S → colorClassOn (B1 ∪ sv.X0) f0 k = ∅ := by
      intro k hkL hkS
      have h1 := hf0Out k hkL
      rw [union_empty, union_empty] at h1; rw [h1]
      ext x; simp only [colorClassOn, mem_filter, notMem_empty, iff_false, f]
      rintro ⟨_, hfx⟩
      by_cases hxm : x = m
      · rw [ite_eq_left hxm] at hfx; exact hkS hfx.symm
      · rw [ite_eq_right hxm] at hfx; exact hkL (hfx ▸ hemb3Mem (f3 x))
    set W := B1 ∪ sv.X0.erase m
    have hWsubV : W ⊆ V := union_subset st1.sub (Subset.trans (erase_subset _ _) (Subset.trans hXsubU1 sdiff_subset))
    have hmNotW : m ∉ W := fun hmW => by
      rcases mem_union.mp hmW with hmB1 | hmXe
      · exact Finset.disjoint_left.mp hDisjBX hmB1 (mem_filter.mp hmM).1
      · exact (mem_erase.mp hmXe).1 rfl
    have hf0Wmem : ∀ x ∈ W, f0 x ∈ Lset := by
      intro x hxW
      by_contra hxNotL
      have hxU : x ∈ B1 ∪ sv.X0 := by
        rcases mem_union.mp hxW with h | h; exact mem_union_left _ h; exact mem_union_right _ (mem_of_mem_erase h)
      by_cases hxS : f0 x = sv.env.S
      · have : x ∈ ({m} : Finset (Fin n)) := hf0OutS ▸ mem_filter.mpr ⟨hxU, hxS⟩
        exact hmNotW (mem_singleton.mp this ▸ hxW)
      · have : x ∈ (∅ : Finset (Fin n)) := hf0OutOther (f0 x) hxNotL hxS ▸ mem_filter.mpr ⟨hxU, rfl⟩
        exact notMem_empty x this
    have hWcomp : V \ W = (V \ B1).filter (fun x => c2 x ≠ sv.env.X) := by
      ext x; simp only [W, mem_sdiff, mem_union, mem_erase, mem_filter]
      constructor
      · rintro ⟨hxV, hxNot⟩
        push Not at hxNot
        refine ⟨⟨hxV, hxNot.1⟩, fun hc2x => ?_⟩
        have hxXe : x ∈ sv.X0.erase m := hc2Xeq ▸ mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxV, hxNot.1⟩, hc2x⟩
        exact hxNot.2 (mem_erase.mp hxXe).1 (mem_erase.mp hxXe).2
      · rintro ⟨⟨hxV, hxNotB1⟩, hneX⟩
        refine ⟨hxV, fun h => h.elim hxNotB1 fun ⟨hxm, hxX⟩ => hneX ?_⟩
        have hx2 : x ∈ colorClassOn (V \ B1) c2 sv.env.X := hc2Xeq.symm ▸ mem_erase.mpr ⟨hxm, hxX⟩
        exact (mem_filter.mp hx2).2
    let cFinal : Fin n → Fin r := fun x => if x ∈ W then f0 x else c2 x
    have hcfProp : IsProperOn G V r cFinal := by
      intro x hxV y hyV hxy
      by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W
      · simp only [cFinal, ite_eq_left hxW, ite_eq_left hyW]
        have hxU : x ∈ B1 ∪ sv.X0 ∪ ∅ := by
          rw [union_empty]; rcases mem_union.mp hxW with h | h
          exact mem_union_left _ h; exact mem_union_right _ (mem_of_mem_erase h)
        have hyU : y ∈ B1 ∪ sv.X0 ∪ ∅ := by
          rw [union_empty]; rcases mem_union.mp hyW with h | h
          exact mem_union_left _ h; exact mem_union_right _ (mem_of_mem_erase h)
        exact hf0Prop x hxU y hyU hxy
      · simp only [cFinal, ite_eq_left hxW, ite_eq_right hyW]
        have hyC : y ∈ (V \ B1).filter (fun z => c2 z ≠ sv.env.X) := hWcomp ▸ mem_sdiff.mpr ⟨hyV, hyW⟩
        have hyA : c2 y ∈ A.erase sv.env.X := mem_erase.mpr ⟨(mem_filter.mp hyC).2, hc2A y (mem_filter.mp hyC).1⟩
        intro heq
        have hL := hf0Wmem x hxW; rw [heq] at hL
        simp only [Lset, mem_insert, mem_singleton] at hL
        rcases hL with h | h | h
        · exact hd0NotA (h ▸ mem_of_mem_erase hyA)
        · exact hd1NotA (h ▸ mem_of_mem_erase hyA)
        · exact (mem_erase.mp hyA).1 h
      · simp only [cFinal, ite_eq_right hxW, ite_eq_left hyW]
        have hxC : x ∈ (V \ B1).filter (fun z => c2 z ≠ sv.env.X) := hWcomp ▸ mem_sdiff.mpr ⟨hxV, hxW⟩
        have hxA : c2 x ∈ A.erase sv.env.X := mem_erase.mpr ⟨(mem_filter.mp hxC).2, hc2A x (mem_filter.mp hxC).1⟩
        intro heq
        have hL := hf0Wmem y hyW; rw [← heq] at hL
        simp only [Lset, mem_insert, mem_singleton] at hL
        rcases hL with h | h | h
        · exact hd0NotA (h ▸ mem_of_mem_erase hxA)
        · exact hd1NotA (h ▸ mem_of_mem_erase hxA)
        · exact (mem_erase.mp hxA).1 h
      · simp only [cFinal, ite_eq_right hxW, ite_eq_right hyW]
        have hxU1 := (mem_filter.mp (hWcomp ▸ mem_sdiff.mpr ⟨hxV, hxW⟩)).1
        have hyU1 := (mem_filter.mp (hWcomp ▸ mem_sdiff.mpr ⟨hyV, hyW⟩)).1
        exact hc2Prop x hxU1 y hyU1 hxy
    have hcfCard : ∀ k : Fin r, (colorClassOn V cFinal k).card = s := by
      intro k
      by_cases hkL : k ∈ Lset
      · have heq : colorClassOn V cFinal k = colorClassOn (B1 ∪ sv.X0) f0 k := by
          ext x; simp only [colorClassOn, mem_filter, cFinal]
          constructor
          · rintro ⟨hxV, hfx⟩
            by_cases hxW : x ∈ W
            · rw [ite_eq_left hxW] at hfx
              refine ⟨?_, hfx⟩
              rcases mem_union.mp hxW with h | h; exact mem_union_left _ h; exact mem_union_right _ (mem_of_mem_erase h)
            · rw [ite_eq_right hxW] at hfx
              have hxC := mem_filter.mp (hWcomp ▸ mem_sdiff.mpr ⟨hxV, hxW⟩)
              have hxA : k ∈ A.erase sv.env.X := hfx ▸ mem_erase.mpr ⟨hxC.2, hc2A x hxC.1⟩
              simp only [Lset, mem_insert, mem_singleton] at hkL
              rcases hkL with h | h | h
              · exact (hd0NotA (h ▸ mem_of_mem_erase hxA)).elim
              · exact (hd1NotA (h ▸ mem_of_mem_erase hxA)).elim
              · exact ((mem_erase.mp hxA).1 h).elim
          · rintro ⟨hxU, hfx⟩
            have hxm : x ≠ m := by
              intro hxm'; subst x
              have hmMem : m ∈ colorClassOn (B1 ∪ sv.X0) f0 sv.env.S := hf0OutS.symm ▸ mem_singleton_self m
              have hmS : f0 m = sv.env.S := (mem_filter.mp hmMem).2
              exact hSnotL (hmS ▸ hfx ▸ hkL)
            have hxW : x ∈ W := by
              rcases mem_union.mp hxU with h | h
              · exact mem_union_left _ h
              · exact mem_union_right _ (mem_erase.mpr ⟨hxm, h⟩)
            exact ⟨hWsubV hxW, by rw [ite_eq_left hxW]; exact hfx⟩
        rw [heq]; exact hf0CardL k hkL
      · have hkA : k ∈ A.erase sv.env.X := by
          by_contra hnot
          have hkNotA : k ∉ A := fun h => hnot (mem_erase.mpr ⟨fun e => hkL (e ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), h⟩)
          obtain ⟨j, rfl⟩ := inaccEmb_surj A hB hkNotA
          fin_cases j
          · exact hkL (mem_insert_self _ _)
          · exact hkL (mem_insert_of_mem (mem_insert_self _ _))
        have heq : colorClassOn V cFinal k = colorClassOn (V \ B1) c2 k := by
          ext x; simp only [colorClassOn, mem_filter, cFinal]
          constructor
          · rintro ⟨hxV, hfx⟩
            by_cases hxW : x ∈ W
            · rw [ite_eq_left hxW] at hfx; exact (hkL (hfx ▸ hf0Wmem x hxW)).elim
            · rw [ite_eq_right hxW] at hfx
              exact ⟨(mem_filter.mp (hWcomp ▸ mem_sdiff.mpr ⟨hxV, hxW⟩)).1, hfx⟩
          · rintro ⟨hxU1, hc2x⟩
            have hxNotW : x ∉ W := fun hxW => by
              have hxC : x ∈ (V \ B1).filter (fun z => c2 z ≠ sv.env.X) :=
                mem_filter.mpr ⟨hxU1, hc2x ▸ (mem_erase.mp hkA).1⟩
              exact (mem_sdiff.mp (hWcomp.symm ▸ hxC)).2 hxW
            exact ⟨sdiff_subset hxU1, by rw [ite_eq_right hxNotW]; exact hc2x⟩
        rw [heq]; exact hc2Full k hkA
    have hSyncFinal : (fun x => if x ∈ B1 ∪ (sd.X0 V).erase m then
        liftChain_fn (b := 2) (W := ∅) {d0, d1, sd.hs.X} recs
          (fun x => if x = m then sd.hs.S else (if (f3 x).val = 0 then d0 else if (f3 x).val = 1 then d1 else sd.hs.X)) x
        else c2 x) = cFinal := by
      rw [← hS, ← hX, ← hEq.2.2.1]
    change IsEqualOn G V r _
    rw [hSyncFinal]
    exact ⟨hcfProp, fun k1 k2 => by rw [hcfCard k1, hcfCard k2]⟩

/-- Computable balanced `3`-coloring of `B' ∪ I` from a balanced `2`-coloring `g` of `B'`. -/
def mkBalancedThree_fn (B' : Finset (Fin n)) (g : Fin n → Fin 2) : Fin n → Fin 3 :=
  fun x => if x ∈ B' then ⟨(g x).val, by omega⟩ else ⟨2, by omega⟩

lemma mkBalancedThree_fn_spec {Gfin : SimpleGraph (Fin n)} {B' I : Finset (Fin n)} {q : ℕ}
    {g : Fin n → Fin 2} (hDisj : Disjoint B' I)
    (hBcard : B'.card = 2 * q) (hIcard : I.card = q)
    (hg : IsEqualOn Gfin B' 2 g) (hIind : IsIndep Gfin I) :
    IsProperOn Gfin (B' ∪ I) 3 (mkBalancedThree_fn B' g) ∧
    ∀ j : Fin 3, (colorClassOn (B' ∪ I) (mkBalancedThree_fn B' g) j).card = q := by
  have hgCard : ∀ j : Fin 2, (colorClassOn B' g j).card = q :=
    equal_class_card Gfin (by omega) hBcard hg
  refine ⟨fun x hx y hy hxy => ?_, fun j => ?_⟩
  · by_cases hxB : x ∈ B' <;> by_cases hyB : y ∈ B'
    · simp only [mkBalancedThree_fn, ite_eq_left hxB, ite_eq_left hyB]
      intro e; exact hg.1 x hxB y hyB hxy (Fin.ext (by simpa using congrArg Fin.val e))
    · simp only [mkBalancedThree_fn, ite_eq_left hxB, ite_eq_right hyB]
      intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · simp only [mkBalancedThree_fn, ite_eq_right hxB, ite_eq_left hyB]
      intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · simp only [mkBalancedThree_fn, ite_eq_right hxB, ite_eq_right hyB]
      have hxI : x ∈ I := (mem_union.mp hx).resolve_left hxB
      have hyI : y ∈ I := (mem_union.mp hy).resolve_left hyB
      exact (hIind x hxI y hyI hxy).elim
  · fin_cases j
    · have heq : colorClassOn (B' ∪ I) (mkBalancedThree_fn B' g) ⟨0, by omega⟩ = colorClassOn B' g ⟨0, by omega⟩ := by
        unfold colorClassOn; ext x; simp only [mem_filter, mem_union, mkBalancedThree_fn, Fin.ext_iff]
        by_cases hxB : x ∈ B'
        · simp [hxB]
        · simp [hxB]
      rw [heq]; exact hgCard ⟨0, by omega⟩
    · have heq : colorClassOn (B' ∪ I) (mkBalancedThree_fn B' g) ⟨1, by omega⟩ = colorClassOn B' g ⟨1, by omega⟩ := by
        unfold colorClassOn; ext x; simp only [mem_filter, mem_union, mkBalancedThree_fn, Fin.ext_iff]
        by_cases hxB : x ∈ B'
        · simp [hxB]
        · simp [hxB]
      rw [heq]; exact hgCard ⟨1, by omega⟩
    · have heq : colorClassOn (B' ∪ I) (mkBalancedThree_fn B' g) ⟨2, by omega⟩ = I := by
        unfold colorClassOn; ext x; simp only [mem_filter, mem_union, mkBalancedThree_fn, Fin.ext_iff]
        by_cases hxB : x ∈ B'
        · simp only [hxB, true_or, true_and, ite_true]
          exact iff_of_false (by have := (g x).isLt; omega) (Finset.disjoint_left.mp hDisj hxB)
        · simp [hxB]
      rw [heq]; exact hIcard

/-! ### 4. `prescribedReplayInd`: Section 9.9 prescribed-entrant replay -/

omit [DecidableRel G.Adj] in
/-- Every item in a `TwoChain` has its center in `C0` and both endpoints in `D0` adjacent to `it.c` in `G`. -/
lemma twoChain_item_adj_center {M : Finset (Fin n)} {G0 Gcur : SimpleGraph (Fin n)}
    {D0 Dcur C0 Ccur : Finset (Fin n)} {sched : List (TwoItem n)}
    (hch : TwoChain M G0 Gcur D0 Dcur C0 Ccur sched) (hDisj : Disjoint D0 C0)
    (hCagree0 : ∀ x ∈ D0, ∀ c' ∈ C0, G0.Adj x c' ↔ G.Adj x c') :
    ∀ it ∈ sched, it.c ∈ C0 ∧ it.u1 ∈ D0 ∧ it.u2 ∈ D0 ∧ G.Adj it.u1 it.c ∧ G.Adj it.u2 it.c := by
  induction hch with
  | nil => intro it h; simp at h
  | @cons G0 G1 G2 D0 D2 C0 C2 it tl hu1 hu2 _ hc _ h1c h2c _ _ hGsp _ ih =>
    intro jt hjt
    rcases List.mem_cons.mp hjt with hjtEq | htl
    · subst jt
      exact ⟨(mem_sdiff.mp hc).1, hu1, hu2,
        (hCagree0 it.u1 hu1 it.c (mem_sdiff.mp hc).1).mp h1c,
        (hCagree0 it.u2 hu2 it.c (mem_sdiff.mp hc).1).mp h2c⟩
    · have hDisj1 : Disjoint (D0 \ {it.u1, it.u2}) (C0.erase it.c) :=
        Disjoint.mono sdiff_subset (erase_subset _ _) hDisj
      have hCagree1 : ∀ x ∈ D0 \ {it.u1, it.u2}, ∀ c' ∈ C0.erase it.c, G1.Adj x c' ↔ G.Adj x c' := by
        intro x hx c' hc'
        have hcNotD1 : c' ∉ D0 \ {it.u1, it.u2} := Finset.disjoint_right.mp hDisj1 hc'
        rw [hGsp x c']
        have hiff : (G0.Adj x c' ∨ x ≠ c' ∧ x ∈ D0 \ {it.u1, it.u2} ∧ c' ∈ D0 \ {it.u1, it.u2} ∧
            (G0.Adj it.u1 x ∧ G0.Adj it.u2 c' ∨ G0.Adj it.u1 c' ∧ G0.Adj it.u2 x)) ↔ G0.Adj x c' := by
          simp [hcNotD1]
        exact hiff.trans (hCagree0 x (sdiff_subset hx) c' (mem_of_mem_erase hc'))
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih hDisj1 hCagree1 jt htl
      exact ⟨mem_of_mem_erase h1, sdiff_subset h2, sdiff_subset h3, h4, h5⟩

/-- Exact validity predicate for a prescribed-entrant replacement schedule `sched'` on `(O, p)`. -/
def IsPrescRep (G0 : SimpleGraph (Fin n)) [DecidableRel G0.Adj]
    (Gp : SimpleGraph (Fin n)) [DecidableRel Gp.Adj]
    (D0 O C0 : Finset (Fin n)) (p : Fin n) (sched sched' : List (TwoItem n)) : Prop :=
  ∀ (i : ℕ) (hi : i < sched.length) (hi' : i < sched'.length),
    let it := sched[i]
    let it' := sched'[i]
    it'.c = it.c ∧
    ((it' = it ∧ it.u1 ∈ O ∧ it.u2 ∈ O) ∨
     (it'.u1 ∈ O ∧ it'.u2 ∈ O ∧ it'.u1 ≠ it'.u2 ∧ Gp.Adj it'.u1 it'.u2 ∧
      nbrsIn Gp O it'.u1 = {it'.u2} ∧ nbrsIn Gp O it'.u2 = {it'.u1} ∧
      (¬ Gp.Adj p it'.u1 ∨ ¬ Gp.Adj p it'.u2) ∧
      (∀ c' ∈ C0, G.Adj it'.u1 c' ↔ c' = it.c) ∧ (∀ c' ∈ C0, G.Adj it'.u2 c' ↔ c' = it.c) ∧
      (nbrsIn G0 D0 it.u1 ⊆ {it.u2} ∨ nbrsIn G0 D0 it.u2 ⊆ {it.u1}) ∧
      (∀ j (hj : j < sched'.length), j ≠ i →
        it'.u1 ≠ sched'[j].u1 ∧ it'.u1 ≠ sched'[j].u2 ∧ it'.u2 ≠ sched'[j].u1 ∧ it'.u2 ≠ sched'[j].u2)))

private lemma reachIn_trans_local {G0 : SimpleGraph (Fin n)} {S : Finset (Fin n)} {u v w : Fin n}
    (h1 : ReachIn G0 S u v) (h2 : ReachIn G0 S v w) : ReachIn G0 S u w := by
  induction h2 with
  | refl _ => exact h1
  | step _ hmem hadj ih => exact ReachIn.step ih hmem hadj

/-- Computable graph update for a double-port step at `p` (`prescDoubleGraph`). -/
def prescDoubleGraph (Gp0 : SimpleGraph (Fin n)) [DecidableRel Gp0.Adj]
    (O1 : Finset (Fin n)) (p c : Fin n) : SimpleGraph (Fin n) :=
  match CompUtil.findFinset O1 (Gp0.Adj c) with
  | some w => FixedLocalEngine.addEdge Gp0 p w
  | none => Gp0

instance instDecidableRelPrescDoubleGraph (Gp0 : SimpleGraph (Fin n)) [DecidableRel Gp0.Adj]
    (O1 : Finset (Fin n)) (p c : Fin n) : DecidableRel (prescDoubleGraph Gp0 O1 p c).Adj := by
  unfold prescDoubleGraph; split <;> infer_instance

/-- Outcome of computable prescribed-entrant replay (`prescribedReplayInd_fn`). -/
inductive PrescReplayOut (n : ℕ) : Type where
  | fail (idx : ℕ) (it : TwoItem n)
  | ok (Gfin : SimpleGraph (Fin n)) (instFin : DecidableRel Gfin.Adj)
      (Ofin : Finset (Fin n)) (recs : List (DelRec n))

/-- Computable Section 9.9 (`sec:pin`) step-by-step prescribed-entrant replay. -/
def prescribedReplayInd_fn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : Fin n) :
    (Gp0 : SimpleGraph (Fin n)) → [DecidableRel Gp0.Adj] →
    Finset (Fin n) → Finset (Fin n) → List (TwoItem n) → PrescReplayOut n
  | Gp0, instP0, O, _, [] => .ok Gp0 instP0 O []
  | Gp0, instP0, O, C0, it' :: tl' =>
    let O1 := O \ {it'.u1, it'.u2}
    let C1 := C0.erase it'.c
    if Gp0.Adj it'.u1 p ∧ Gp0.Adj it'.u2 p then
      if G.Adj p it'.c then .fail 0 it'
      else
        let Gp1 := prescDoubleGraph Gp0 O1 p it'.c
        let dr : DelRec n :=
          { T := {it'.u1, it'.u2}, c := it'.c, Gbefore := Gp0, Gafter := Gp1,
            Dbefore := insert p O, Cbefore := C0, decBefore := instP0 }
        match prescribedReplayInd_fn G p Gp1 O1 C1 tl' with
        | .fail idx jt => .fail (idx + 1) jt
        | .ok Gfin instFin Ofin recsTl => .ok Gfin instFin Ofin (recsTl ++ [dr])
    else
      let Gp1 := splicePair Gp0 (insert p O1) it'.u1 it'.u2
      let dr : DelRec n :=
        { T := {it'.u1, it'.u2}, c := it'.c, Gbefore := Gp0, Gafter := Gp1,
          Dbefore := insert p O, Cbefore := C0, decBefore := instP0 }
      match prescribedReplayInd_fn G p Gp1 O1 C1 tl' with
      | .fail idx jt => .fail (idx + 1) jt
      | .ok Gfin instFin Ofin recsTl => .ok Gfin instFin Ofin (recsTl ++ [dr])

set_option maxHeartbeats 2800000 in
theorem prescribedReplayInd_fn_spec {M : Finset (Fin n)} {G0 Gcur Gp0 : SimpleGraph (Fin n)}
    [inst0 : DecidableRel G0.Adj] [instP0 : DecidableRel Gp0.Adj]
    {D0 Dcur O Oorig C0 Ccur K : Finset (Fin n)} {p : Fin n} {q0 : ℕ}
    {sched sched' : List (TwoItem n)} {usedDouble : Bool}
    (hch : TwoChain M G0 Gcur D0 Dcur C0 Ccur sched)
    (hlen : sched'.length = sched.length)
    (hst0 : TwoState G0 D0 C0 M q0)
    (hpnotO : p ∉ O) (hOsubOrig : O ⊆ Oorig)
    (hDisjPC0 : Disjoint (insert p O) C0)
    (hOcard : O.card = 2 * q0)
    (hCind : IsIndep Gp0 C0)
    (hBipO : IsBipartiteOn Gp0 O)
    (hDegO : ∀ x ∈ O, degIn Gp0 (insert p O) x ≤ 2)
    (hDegP : degIn Gp0 O p ≤ if usedDouble then 1 else 2)
    (hDegC : ∀ c' ∈ C0 \ M, degIn Gp0 (insert p O) c' ≤ 3)
    (hDeg1If2X : ∀ w ∈ O, (∃ c1 ∈ C0, ∃ c2 ∈ C0, c1 ≠ c2 ∧ G.Adj w c1 ∧ G.Adj w c2) →
      usedDouble = false → degIn Gp0 (insert p O) w ≤ 1)
    (hFinHitC : ∀ w ∈ O \ schedVerts sched', ∃ c' ∈ Ccur, G.Adj w c')
    (hAgreeO : ∀ x ∈ D0 ∩ O, ∀ y ∈ D0 ∩ O, Gp0.Adj x y ↔ G0.Adj x y)
    (hCagree : ∀ x ∈ insert p O, ∀ c' ∈ C0, Gp0.Adj x c' ↔ G.Adj x c')
    (hCagree0 : ∀ x ∈ D0, ∀ c' ∈ C0, G0.Adj x c' ↔ G.Adj x c')
    (hQclosed : ∀ x ∈ insert p K, ∀ y ∈ insert p Oorig, G.Adj x y → y ∈ insert p K)
    (hReachBefore : usedDouble = false → ∀ x ∈ insert p O, ∀ y ∈ insert p O, Gp0.Adj x y → ReachIn G (insert p Oorig) x y)
    (hRep : IsPrescRep G G0 Gp0 D0 O C0 p sched sched') :
    match prescribedReplayInd_fn G p Gp0 O C0 sched' with
    | .fail i itF =>
      ∃ hi : i < sched.length,
        itF = sched[i] ∧ sched'[i]'(by omega) = sched[i] ∧
        G.Adj p itF.c ∧ itF.u1 ∈ K ∧ itF.u2 ∈ K ∧ itF.u1 ≠ itF.u2 ∧
        G.Adj itF.u1 itF.c ∧ G.Adj itF.u2 itF.c
    | .ok Gfin instFin Ofin recs =>
      DelChainValid ∅ ∅ 2 Gp0 Gfin (insert p O) (insert p Ofin) C0 Ccur recs ∧
      recs.length = sched.length ∧
      Ofin = O \ schedVerts sched' ∧
      Ofin.card + 2 * sched.length = O.card ∧
      IsBipartiteOn Gfin Ofin ∧
      (∀ x ∈ Ofin, @degIn n Gfin instFin Ofin x ≤ degIn Gp0 O x) ∧
      (∀ x ∈ Ofin, @degIn n Gfin instFin (insert p Ofin) x ≤ 2) ∧
      (∀ x ∈ insert p Ofin, ∀ c' ∈ Ccur, Gfin.Adj x c' ↔ G.Adj x c') ∧
      (∀ t ∈ Ofin, ¬ Gp0.Adj p t → (∀ u ∈ schedVerts sched', ¬ Gp0.Adj t u) → Gfin.Adj p t →
        ∃ (i : ℕ) (hi : i < sched.length),
          sched'[i]'(by omega) = sched[i] ∧
          sched[i].u1 ∈ K ∧ sched[i].u2 ∈ K ∧ G.Adj sched[i].c t) := by
  induction hch generalizing Gp0 O q0 sched' usedDouble inst0 instP0 with
  | nil G0 D0 C0 =>
    cases sched' with
    | nil =>
      dsimp only [prescribedReplayInd_fn]
      exact ⟨⟨rfl, rfl, rfl⟩, rfl, by simp [schedVerts], by simp, hBipO,
        fun _ _ => le_rfl, hDegO, hCagree, fun t _ hpt _ hfin => (hpt hfin).elim⟩
    | cons _ _ => simp at hlen
  | @cons G0 G1 G2 D0 D2 C0 C2 it tl hu1 hu2 hne hc h12 h1c h2c hs1 hs2 hGsp htl ih =>
    cases sched' with
    | nil => simp at hlen
    | cons it' tl' =>
      have hlenTl : tl'.length = tl.length := by simpa using hlen
      have h0 := hRep 0 (by simp) (by simp)
      dsimp only [List.getElem_cons_zero] at h0
      obtain ⟨hcEq, hCase0⟩ := h0
      have hcC0 : it.c ∈ C0 := (mem_sdiff.mp hc).1
      have hqPos : 1 ≤ q0 := by have := card_pos.mpr ⟨it.c, hcC0⟩; have := hst0.hCcard; omega
      obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hqPos
      set D1 := D0 \ {it.u1, it.u2}
      set C1 := C0.erase it.c
      have hd1 : degIn G0 D1 it.u1 ≤ 1 := by
        have hsp : degIn G0 D1 it.u1 + degIn G0 ({it.u1, it.u2} : Finset (Fin n)) it.u1 = degIn G0 D0 it.u1 :=
          degIn_sdiff G0 (insert_subset hu1 (singleton_subset_iff.mpr hu2)) it.u1
        have h1 : 1 ≤ degIn G0 ({it.u1, it.u2} : Finset (Fin n)) it.u1 :=
          card_pos.mpr ⟨it.u2, (mem_nbrsIn G0).mpr ⟨mem_insert_of_mem (mem_singleton_self _), h12⟩⟩
        have h2 := hst0.hDdeg it.u1 hu1; omega
      have hd2 : degIn G0 D1 it.u2 ≤ 1 := by
        have hsp : degIn G0 D1 it.u2 + degIn G0 ({it.u1, it.u2} : Finset (Fin n)) it.u2 = degIn G0 D0 it.u2 :=
          degIn_sdiff G0 (insert_subset hu1 (singleton_subset_iff.mpr hu2)) it.u2
        have h1 : 1 ≤ degIn G0 ({it.u1, it.u2} : Finset (Fin n)) it.u2 :=
          card_pos.mpr ⟨it.u1, (mem_nbrsIn G0).mpr ⟨mem_insert_self _ _, h12.symm⟩⟩
        have h2 := hst0.hDdeg it.u2 hu2; omega
      have hGeq : G1 = splicePair G0 D1 it.u1 it.u2 := isSplicePair_eq_splicePair hd1 hd2 hGsp
      subst hGeq
      obtain ⟨hst1, _, hOut1, _⟩ := twoStep_spec G0 hst0 hu1 hu2 hne hc h12 h1c h2c hs1 hs2
      have hsp0 := (splicePair_spec G0 hd1 hd2).2
      have hCagree01 : ∀ x ∈ D1, ∀ c' ∈ C1, (splicePair G0 D1 it.u1 it.u2).Adj x c' ↔ G.Adj x c' := fun x hx c' hc' =>
        (hOut1 x c' (Or.inr fun h => Finset.disjoint_left.mp hst0.hDC (sdiff_subset h) (mem_of_mem_erase hc'))).trans
          (hCagree0 x (sdiff_subset hx) c' (mem_of_mem_erase hc'))
      have hStepFacts : it'.u1 ∈ O ∧ it'.u2 ∈ O ∧ it'.u1 ≠ it'.u2 ∧ Gp0.Adj it'.u1 it'.u2 ∧
          Gp0.Adj it'.u1 it.c ∧ Gp0.Adj it'.u2 it.c ∧
          (∀ c' ∈ C1, ¬ Gp0.Adj it'.u1 c') ∧ (∀ c' ∈ C1, ¬ Gp0.Adj it'.u2 c') := by
        rcases hCase0 with ⟨hitEq, h1O, h2O⟩ | ⟨h1O, h2O, hne', h12', _, _, _, hs1', hs2', _, _⟩
        · rw [hitEq]
          refine ⟨h1O, h2O, hne, (hAgreeO _ (mem_inter.mpr ⟨hu1, h1O⟩) _ (mem_inter.mpr ⟨hu2, h2O⟩)).mpr h12,
            (hCagree _ (mem_insert_of_mem h1O) _ hcC0).mpr ((hCagree0 _ hu1 _ hcC0).mp h1c),
            (hCagree _ (mem_insert_of_mem h2O) _ hcC0).mpr ((hCagree0 _ hu2 _ hcC0).mp h2c),
            fun c' hc' hadj => hs1 c' hc' ((hCagree0 _ hu1 _ (mem_of_mem_erase hc')).mpr ((hCagree _ (mem_insert_of_mem h1O) _ (mem_of_mem_erase hc')).mp hadj)),
            fun c' hc' hadj => hs2 c' hc' ((hCagree0 _ hu2 _ (mem_of_mem_erase hc')).mpr ((hCagree _ (mem_insert_of_mem h2O) _ (mem_of_mem_erase hc')).mp hadj))⟩
        · refine ⟨h1O, h2O, hne', h12',
            (hCagree _ (mem_insert_of_mem h1O) _ hcC0).mpr ((hs1' it.c hcC0).mpr rfl),
            (hCagree _ (mem_insert_of_mem h2O) _ hcC0).mpr ((hs2' it.c hcC0).mpr rfl),
            fun c' hc' hadj => (mem_erase.mp hc').1 ((hs1' c' (mem_of_mem_erase hc')).mp ((hCagree _ (mem_insert_of_mem h1O) _ (mem_of_mem_erase hc')).mp hadj)),
            fun c' hc' hadj => (mem_erase.mp hc').1 ((hs2' c' (mem_of_mem_erase hc')).mp ((hCagree _ (mem_insert_of_mem h2O) _ (mem_of_mem_erase hc')).mp hadj))⟩
      obtain ⟨h1O, h2O, hne', h12', h1c', h2c', hs1', hs2'⟩ := hStepFacts
      set O1 := O \ {it'.u1, it'.u2}
      have hpnotO1 : p ∉ O1 := fun h => hpnotO (sdiff_subset h)
      have hpNotT' : p ∉ ({it'.u1, it'.u2} : Finset (Fin n)) := fun h => by
        rcases mem_insert.mp h with rfl | h2; exact hpnotO h1O; exact hpnotO ((mem_singleton.mp h2) ▸ h2O)
      have hSdiffIns : insert p O \ {it'.u1, it'.u2} = insert p O1 := by
        ext x; simp only [O1, mem_sdiff, mem_insert, mem_singleton]
        by_cases hxp : x = p
        · subst x
          have h1 : p ≠ it'.u1 := fun e => hpnotO (e ▸ h1O)
          have h2 : p ≠ it'.u2 := fun e => hpnotO (e ▸ h2O)
          simp [h1, h2]
        · simp [hxp]
      have hO1card : O1.card = 2 * q' := by
        rw [card_sdiff_of_subset (insert_subset h1O (singleton_subset_iff.mpr h2O)), card_pair hne', hOcard]; omega
      have hT'sub : ({it'.u1, it'.u2} : Finset (Fin n)) ⊆ insert p O :=
        insert_subset (mem_insert_of_mem h1O) (singleton_subset_iff.mpr (mem_insert_of_mem h2O))
      have hT'card : ({it'.u1, it'.u2} : Finset (Fin n)).card = 2 := card_pair hne'
      have hdu1 : degIn Gp0 (insert p O1) it'.u1 ≤ 1 := by
        have hsp : degIn Gp0 (insert p O1) it'.u1 + degIn Gp0 ({it'.u1, it'.u2} : Finset (Fin n)) it'.u1 =
            degIn Gp0 (insert p O) it'.u1 := by rw [← hSdiffIns]; exact degIn_sdiff Gp0 hT'sub it'.u1
        have h1 : 1 ≤ degIn Gp0 ({it'.u1, it'.u2} : Finset (Fin n)) it'.u1 :=
          card_pos.mpr ⟨it'.u2, (mem_nbrsIn Gp0).mpr ⟨mem_insert_of_mem (mem_singleton_self _), h12'⟩⟩
        have h2 := hDegO it'.u1 h1O; omega
      have hdu2 : degIn Gp0 (insert p O1) it'.u2 ≤ 1 := by
        have hsp : degIn Gp0 (insert p O1) it'.u2 + degIn Gp0 ({it'.u1, it'.u2} : Finset (Fin n)) it'.u2 =
            degIn Gp0 (insert p O) it'.u2 := by rw [← hSdiffIns]; exact degIn_sdiff Gp0 hT'sub it'.u2
        have h1 : 1 ≤ degIn Gp0 ({it'.u1, it'.u2} : Finset (Fin n)) it'.u2 :=
          card_pos.mpr ⟨it'.u1, (mem_nbrsIn Gp0).mpr ⟨mem_insert_self _ _, h12'.symm⟩⟩
        have h2 := hDegO it'.u2 h2O; omega
      have hdc : degIn Gp0 (insert p O1) it.c ≤ 1 := by
        have hsp : degIn Gp0 (insert p O1) it.c + degIn Gp0 ({it'.u1, it'.u2} : Finset (Fin n)) it.c =
            degIn Gp0 (insert p O) it.c := by rw [← hSdiffIns]; exact degIn_sdiff Gp0 hT'sub it.c
        have hsub : ({it'.u1, it'.u2} : Finset (Fin n)) ⊆ nbrsIn Gp0 ({it'.u1, it'.u2} : Finset (Fin n)) it.c :=
          insert_subset ((mem_nbrsIn Gp0).mpr ⟨mem_insert_self _ _, h1c'.symm⟩)
            (singleton_subset_iff.mpr ((mem_nbrsIn Gp0).mpr ⟨mem_insert_of_mem (mem_singleton_self _), h2c'.symm⟩))
        have h1 : 2 ≤ degIn Gp0 ({it'.u1, it'.u2} : Finset (Fin n)) it.c := by
          have := card_le_card hsub; rwa [hT'card] at this
        have h2 := hDegC it.c hc; omega
      have hUniqPort : ∀ x ∈ insert it.c ({it'.u1, it'.u2} : Finset (Fin n)),
          ∀ p1 ∈ (insert p O \ {it'.u1, it'.u2}) ∪ C1 ∪ ∅,
          ∀ p2 ∈ (insert p O \ {it'.u1, it'.u2}) ∪ C1 ∪ ∅,
          Gp0.Adj x p1 → Gp0.Adj x p2 → p1 = p2 := by
        intro x hx p1 hp1 p2 hp2 hxp1 hxp2
        rw [union_empty, hSdiffIns] at hp1 hp2
        have hInD' : ∀ z ∈ insert p O1 ∪ C1, Gp0.Adj x z → z ∈ insert p O1 := fun z hz hxz => by
          rcases mem_union.mp hz with h | h
          · exact h
          · rcases mem_insert.mp hx with rfl | hxT
            · exact (hCind it.c hcC0 z (mem_of_mem_erase h) hxz).elim
            · rcases mem_insert.mp hxT with rfl | hx2
              · exact (hs1' z h hxz).elim
              · exact (hs2' z h ((mem_singleton.mp hx2) ▸ hxz)).elim
        have hp1D := hInD' p1 hp1 hxp1
        have hp2D := hInD' p2 hp2 hxp2
        have hdeg1 : degIn Gp0 (insert p O1) x ≤ 1 := by
          rcases mem_insert.mp hx with rfl | hxT
          · exact hdc
          · rcases mem_insert.mp hxT with rfl | hx2
            · exact hdu1
            · exact (mem_singleton.mp hx2) ▸ hdu2
        by_contra hne12
        have hpair : ({p1, p2} : Finset (Fin n)) ⊆ nbrsIn Gp0 (insert p O1) x :=
          insert_subset ((mem_nbrsIn Gp0).mpr ⟨hp1D, hxp1⟩)
            (singleton_subset_iff.mpr ((mem_nbrsIn Gp0).mpr ⟨hp2D, hxp2⟩))
        have h2 := card_le_card hpair; rw [card_pair hne12] at h2; unfold degIn at hdeg1; omega
      have hClique : ∀ x ∈ insert it.c ({it'.u1, it'.u2} : Finset (Fin n)),
          ∀ y ∈ insert it.c ({it'.u1, it'.u2} : Finset (Fin n)), x ≠ y → Gp0.Adj x y := by
        intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hxT <;> rcases mem_insert.mp hy with rfl | hyT
        · exact (hxy rfl).elim
        · rcases mem_insert.mp hyT with rfl | hy2; exact h1c'.symm; exact (mem_singleton.mp hy2) ▸ h2c'.symm
        · rcases mem_insert.mp hxT with rfl | hx2; exact h1c'; exact (mem_singleton.mp hx2) ▸ h2c'
        · rcases mem_insert.mp hxT with rfl | hx2 <;> rcases mem_insert.mp hyT with rfl | hy2
          · exact (hxy rfl).elim
          · exact (mem_singleton.mp hy2) ▸ h12'
          · exact (mem_singleton.mp hx2) ▸ h12'.symm
          · exact (hxy ((mem_singleton.mp hx2).trans (mem_singleton.mp hy2).symm)).elim
      have hTlVertsD1 : schedVerts tl ⊆ D1 := (twoChain_verts_in_D0 htl).1
      have hTlItemAdj := twoChain_item_adj_center G htl hst1.hDC hCagree01
      have hCcurSubC1 : C2 ⊆ C1 := by
        obtain ⟨_, _, _, _, _, _, _, _, hSub, _, _, _⟩ := twoChain_props htl hst1; exact hSub
      have hO1sdiff : O1 \ schedVerts tl' = O \ schedVerts (it' :: tl') := by
        ext x; simp only [O1, schedVerts, List.foldr_cons, mem_sdiff, mem_insert, mem_singleton]; tauto
      have hDisjPC1 : Disjoint (insert p O1) C1 :=
        Disjoint.mono (insert_subset_insert p sdiff_subset) (erase_subset _ _) hDisjPC0
      have hOldKeep : ∀ a b, a ∈ D1 → b ∈ D1 → nbrsIn G0 D0 a ⊆ {b} →
          nbrsIn (splicePair G0 D1 it.u1 it.u2) D1 a ⊆ {b} := by
        intro a b haD1 hbD1 haSub z hz
        obtain ⟨hzD1, haz⟩ := (mem_nbrsIn _).mp hz
        rcases (hsp0 a z).mp haz with h0 | ⟨_, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact haSub ((mem_nbrsIn G0).mpr ⟨sdiff_subset hzD1, h0⟩)
        · have : it.u1 = b := mem_singleton.mp (haSub ((mem_nbrsIn G0).mpr ⟨hu1, h1.symm⟩))
          exact ((mem_sdiff.mp hbD1).2 (this ▸ mem_insert_self _ _)).elim
        · have : it.u2 = b := mem_singleton.mp (haSub ((mem_nbrsIn G0).mpr ⟨hu2, h2.symm⟩))
          exact ((mem_sdiff.mp hbD1).2 (this ▸ mem_insert_of_mem (mem_singleton_self _))).elim
      -- Split: Double port vs Ordinary!
      unfold prescribedReplayInd_fn
      by_cases hDbl : Gp0.Adj it'.u1 p ∧ Gp0.Adj it'.u2 p
      · rw [ite_eq_left hDbl]
        -- ==================== DOUBLE PORT CASE ====================
        have hUsedFalse : usedDouble = false := by
          cases hU : usedDouble with
          | false => rfl
          | true =>
            rw [hU] at hDegP; simp only [↓reduceIte] at hDegP
            have hsub : ({it'.u1, it'.u2} : Finset (Fin n)) ⊆ nbrsIn Gp0 O p :=
              insert_subset ((mem_nbrsIn Gp0).mpr ⟨h1O, hDbl.1.symm⟩)
                (singleton_subset_iff.mpr ((mem_nbrsIn Gp0).mpr ⟨h2O, hDbl.2.symm⟩))
            have h2 := card_le_card hsub; rw [card_pair hne'] at h2; unfold degIn at hDegP; omega
        have hitEq : it' = it := by
          rcases hCase0 with ⟨hEq, _, _⟩ | ⟨_, _, _, _, _, _, hNotBoth, _, _, _, _⟩
          · exact hEq
          · exact hNotBoth.elim (fun h1 => (h1 hDbl.1.symm).elim) (fun h2 => (h2 hDbl.2.symm).elim)
        have hReachK : ∀ x, ReachIn G (insert p Oorig) p x → x ∈ insert p K := by
          intro x hr; induction hr with
          | refl _ => exact mem_insert_self p K
          | step _ hmem hadj ihR => exact hQclosed _ ihR _ hmem hadj
        have hu1K : it.u1 ∈ K := by
          have hr := hReachBefore hUsedFalse p (mem_insert_self p O) it.u1 (mem_insert_of_mem (hitEq ▸ h1O))
            (hitEq ▸ hDbl.1.symm)
          exact (mem_insert.mp (hReachK it.u1 hr)).resolve_left (fun e => hpnotO (e ▸ hitEq ▸ h1O))
        have hu2K : it.u2 ∈ K := by
          have hr := hReachBefore hUsedFalse p (mem_insert_self p O) it.u2 (mem_insert_of_mem (hitEq ▸ h2O))
            (hitEq ▸ hDbl.2.symm)
          exact (mem_insert.mp (hReachK it.u2 hr)).resolve_left (fun e => hpnotO (e ▸ hitEq ▸ h2O))
        by_cases hpc : G.Adj p it.c
        · rw [ite_eq_left (hcEq.symm ▸ hpc)]; dsimp only
          exact ⟨by simp, by simpa using hitEq, by simpa using hitEq, hcEq.symm ▸ hpc,
            by simpa [hitEq] using hu1K, by simpa [hitEq] using hu2K, by simpa [hitEq] using hne,
            by simpa [hitEq] using (hCagree0 it.u1 hu1 it.c hcC0).mp h1c,
            by simpa [hitEq] using (hCagree0 it.u2 hu2 it.c hcC0).mp h2c⟩
        · rw [ite_eq_right (hcEq.symm ▸ hpc)]
          -- `¬ G.Adj p it.c`!
          have hpDegO1Zero : ∀ x ∈ O1, ¬ Gp0.Adj p x := by
            intro x hxO1 hpx
            have hsub : insert x ({it'.u1, it'.u2} : Finset (Fin n)) ⊆ nbrsIn Gp0 O p :=
              insert_subset ((mem_nbrsIn Gp0).mpr ⟨sdiff_subset hxO1, hpx⟩)
                (insert_subset ((mem_nbrsIn Gp0).mpr ⟨h1O, hDbl.1.symm⟩)
                  (singleton_subset_iff.mpr ((mem_nbrsIn Gp0).mpr ⟨h2O, hDbl.2.symm⟩)))
            have h3 := card_le_card hsub
            rw [card_insert_of_notMem (mem_sdiff.mp hxO1).2, card_pair hne'] at h3
            rw [hUsedFalse] at hDegP; simp only [Bool.false_eq_true, ↓reduceIte] at hDegP; unfold degIn at hDegP; omega
          have hu1NoO1 : ∀ x ∈ O1, ¬ Gp0.Adj it'.u1 x := fun x hxO1 hux => by
            have hsub : ({it'.u2, p, x} : Finset (Fin n)) ⊆ nbrsIn Gp0 (insert p O) it'.u1 :=
              insert_subset ((mem_nbrsIn Gp0).mpr ⟨mem_insert_of_mem h2O, h12'⟩)
                (insert_subset ((mem_nbrsIn Gp0).mpr ⟨mem_insert_self p O, hDbl.1⟩)
                  (singleton_subset_iff.mpr ((mem_nbrsIn Gp0).mpr ⟨mem_insert_of_mem (sdiff_subset hxO1), hux⟩)))
            have h2p : it'.u2 ≠ p := fun e => hpnotO (e ▸ h2O)
            have h2x : it'.u2 ≠ x := fun e => (mem_sdiff.mp hxO1).2 (e ▸ mem_insert_of_mem (mem_singleton_self _))
            have hpx : p ≠ x := fun e => hpnotO1 (e ▸ hxO1)
            have h3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [h2p, h2x]), card_pair hpx] at h3
            have hle := hDegO it'.u1 h1O; unfold degIn at hle; omega
          have hu2NoO1 : ∀ x ∈ O1, ¬ Gp0.Adj it'.u2 x := fun x hxO1 hux => by
            have hsub : ({it'.u1, p, x} : Finset (Fin n)) ⊆ nbrsIn Gp0 (insert p O) it'.u2 :=
              insert_subset ((mem_nbrsIn Gp0).mpr ⟨mem_insert_of_mem h1O, h12'.symm⟩)
                (insert_subset ((mem_nbrsIn Gp0).mpr ⟨mem_insert_self p O, hDbl.2⟩)
                  (singleton_subset_iff.mpr ((mem_nbrsIn Gp0).mpr ⟨mem_insert_of_mem (sdiff_subset hxO1), hux⟩)))
            have h1p : it'.u1 ≠ p := fun e => hpnotO (e ▸ h1O)
            have h1x : it'.u1 ≠ x := fun e => (mem_sdiff.mp hxO1).2 (e ▸ mem_insert_self _ _)
            have hpx : p ≠ x := fun e => hpnotO1 (e ▸ hxO1)
            have h3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [h1p, h1x]), card_pair hpx] at h3
            have hle := hDegO it'.u2 h2O; unfold degIn at hle; omega
          have hcNotP : ¬ Gp0.Adj it.c p := fun h => hpc ((hCagree p (mem_insert_self p O) it.c hcC0).mp h.symm)
          -- Build `Gp1 := prescDoubleGraph Gp0 O1 p it'.c`!
          set Gp1 := prescDoubleGraph Gp0 O1 p it'.c
          have hStepGraph :
              (∀ x y, Gp1.Adj x y ↔ Gp0.Adj x y ∨
                (∃ w ∈ O1, Gp0.Adj it.c w ∧ ((x = p ∧ y = w) ∨ (x = w ∧ y = p)))) ∧
              DelRecValid ∅ ∅ 2
                { T := {it'.u1, it'.u2}, c := it.c, Gbefore := Gp0, Gafter := Gp1,
                  Dbefore := insert p O, Cbefore := C0, decBefore := instP0 } ∧
              (∀ x ∈ O1, ∀ y ∈ O1, Gp1.Adj x y ↔ Gp0.Adj x y) ∧
              (∀ x ∈ O1, degIn Gp1 (insert p O1) x ≤ 2) ∧
              degIn Gp1 O1 p ≤ 1 := by
            have hGp1Def : Gp1 = match CompUtil.findFinset O1 (Gp0.Adj it'.c) with
                | some w => FixedLocalEngine.addEdge Gp0 p w
                | none => Gp0 := rfl
            cases hfw : CompUtil.findFinset O1 (Gp0.Adj it'.c) with
            | some w =>
              obtain ⟨hwO1, hcw'⟩ := CompUtil.findFinset_some hfw
              have hcw : Gp0.Adj it.c w := hcEq ▸ hcw'
              have hGp1Eq : Gp1 = FixedLocalEngine.addEdge Gp0 p w := by rw [hGp1Def, hfw]
              have hpwNe : p ≠ w := fun e => hpnotO1 (e ▸ hwO1)
              have hcwUniq : ∀ z ∈ O1, Gp0.Adj it.c z → z = w := fun z hz hcz =>
                hUniqPort it.c (mem_insert_self _ _) z (by rw [union_empty, hSdiffIns]; exact mem_union_left _ (mem_insert_of_mem hz))
                  w (by rw [union_empty, hSdiffIns]; exact mem_union_left _ (mem_insert_of_mem hwO1)) hcz hcw
              have hw2X : ∃ c1' ∈ C0, ∃ c2' ∈ C0, c1' ≠ c2' ∧ G.Adj w c1' ∧ G.Adj w c2' := by
                have hwcG : G.Adj w it.c := (hCagree w (mem_insert_of_mem (sdiff_subset hwO1)) it.c hcC0).mp hcw.symm
                by_cases hwSched : w ∈ schedVerts tl'
                · obtain ⟨jt', hjt'Mem, hwj⟩ := mem_schedVerts.mp hwSched
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hjt'Mem
                  have hjS := hRep (j + 1) (by simp; omega) (by simp; omega)
                  dsimp only [List.getElem_cons_succ] at hjS
                  obtain ⟨_, hjCase⟩ := hjS
                  set jt := tl[j]'(by omega)
                  obtain ⟨hjtC1, _, _, hjt1c, hjt2c⟩ := hTlItemAdj jt (List.getElem_mem _)
                  have hwjt : G.Adj w jt.c := by
                    rcases hjCase with ⟨hjEq, _, _⟩ | ⟨_, _, _, _, _, _, _, hjs1, hjs2, _, _⟩
                    · change tl'[j] = jt at hjEq; rw [hjEq] at hwj
                      rcases hwj with rfl | rfl; exact hjt1c; exact hjt2c
                    · rcases hwj with rfl | rfl
                      · exact (hjs1 jt.c (mem_of_mem_erase hjtC1)).mpr rfl
                      · exact (hjs2 jt.c (mem_of_mem_erase hjtC1)).mpr rfl
                  exact ⟨it.c, hcC0, jt.c, mem_of_mem_erase hjtC1, (mem_erase.mp hjtC1).1.symm, hwcG, hwjt⟩
                · obtain ⟨c2', hc2Ccur, hwc2⟩ := hFinHitC w (hO1sdiff ▸ mem_sdiff.mpr ⟨hwO1, hwSched⟩)
                  have hc2C1 := hCcurSubC1 hc2Ccur
                  exact ⟨it.c, hcC0, c2', mem_of_mem_erase hc2C1, (mem_erase.mp hc2C1).1.symm, hwcG, hwc2⟩
              have hwDeg1 : degIn Gp0 (insert p O) w ≤ 1 := hDeg1If2X w (sdiff_subset hwO1) hw2X hUsedFalse
              have hGp1Iff : ∀ x y, Gp1.Adj x y ↔ Gp0.Adj x y ∨
                  (∃ z ∈ O1, Gp0.Adj it.c z ∧ ((x = p ∧ y = z) ∨ (x = z ∧ y = p))) := fun x y => by
                rw [hGp1Eq]
                simp only [FixedLocalEngine.addEdge]
                constructor
                · rintro (h | ⟨_, (⟨hx, hy⟩ | ⟨hx, hy⟩)⟩)
                  · exact Or.inl h
                  · exact Or.inr ⟨w, hwO1, hcw, Or.inl ⟨hx, hy⟩⟩
                  · exact Or.inr ⟨w, hwO1, hcw, Or.inr ⟨hx, hy⟩⟩
                · rintro (h | ⟨z, hz, hcz, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩)
                  · exact Or.inl h
                  · have hzw := hcwUniq z hz hcz; exact Or.inr ⟨hx ▸ hy ▸ hzw ▸ hpwNe, Or.inl ⟨hx, hy.trans hzw⟩⟩
                  · have hzw := hcwUniq z hz hcz; exact Or.inr ⟨hx ▸ hy ▸ hzw ▸ hpwNe.symm, Or.inr ⟨hx.trans hzw, hy⟩⟩
              refine ⟨hGp1Iff, ?_, ?_, ?_, ?_⟩
              · refine ⟨hDisjPC0, disjoint_empty_right _, disjoint_empty_right _,
                  by simp [hT'sub], hT'card, hcC0,
                  fun v hv => by rcases mem_insert.mp hv with rfl | h; exact h1c'; exact (mem_singleton.mp h) ▸ h2c',
                  fun v hv c' hc' => by rcases mem_insert.mp hv with rfl | h; exact hs1' c' hc'; exact (mem_singleton.mp h) ▸ hs2' c' hc',
                  hClique, hUniqPort,
                  fun x _ y _ hxy => (hGp1Iff x y).mpr (Or.inl hxy),
                  fun x _ c' hc' => by
                    rw [hGp1Iff x c']; constructor
                    · rintro (h | ⟨z, hz, _, ⟨_, hcz⟩ | ⟨_, hcp⟩⟩)
                      · exact h
                      · exact (Finset.disjoint_left.mp hDisjPC1 (mem_insert_of_mem hz) (hcz ▸ hc')).elim
                      · exact (Finset.disjoint_left.mp hDisjPC1 (mem_insert_self p O1) (hcp ▸ hc')).elim
                    · exact Or.inl,
                  Or.inr ⟨it'.u1, mem_insert_of_mem (mem_insert_self _ _), it.c, mem_insert_self _ _,
                    p, by rw [union_empty, hSdiffIns]; exact mem_union_left _ (mem_insert_self p O1),
                    w, by rw [union_empty, hSdiffIns]; exact mem_union_left _ (mem_insert_of_mem hwO1),
                    hDbl.1, hcw, (hGp1Iff p w).mpr (Or.inr ⟨w, hwO1, hcw, Or.inl ⟨rfl, rfl⟩⟩)⟩,
                  fun h => by omega⟩
              · intro x hx y hy
                rw [hGp1Iff x y]; constructor
                · rintro (h | ⟨_, _, _, ⟨hxp, _⟩ | ⟨_, hyp⟩⟩)
                  · exact h
                  · exact (hpnotO1 (hxp ▸ hx)).elim
                  · exact (hpnotO1 (hyp ▸ hy)).elim
                · exact Or.inl
              · intro x hx
                by_cases hxw : x = w
                · subst x
                  have hsub : nbrsIn Gp1 (insert p O1) w ⊆ insert p (nbrsIn Gp0 (insert p O) w) := by
                    intro z hz; obtain ⟨hzD, hwz⟩ := (mem_nbrsIn Gp1).mp hz
                    rcases (hGp1Iff w z).mp hwz with h0 | ⟨_, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
                    · exact mem_insert_of_mem ((mem_nbrsIn Gp0).mpr ⟨insert_subset_insert p sdiff_subset hzD, h0⟩)
                    · exact (hpnotO1 (h1 ▸ hwO1)).elim
                    · rw [h2]; exact mem_insert_self p _
                  have h1 := card_le_card hsub
                  have h2 := card_insert_le p (nbrsIn Gp0 (insert p O) w)
                  unfold degIn at hwDeg1 ⊢; omega
                · have hsub : nbrsIn Gp1 (insert p O1) x ⊆ nbrsIn Gp0 (insert p O) x := by
                    intro z hz; obtain ⟨hzD, hxz⟩ := (mem_nbrsIn Gp1).mp hz
                    rcases (hGp1Iff x z).mp hxz with h0 | ⟨z', hz', hcz', ⟨h1, _⟩ | ⟨h2, _⟩⟩
                    · exact (mem_nbrsIn Gp0).mpr ⟨insert_subset_insert p sdiff_subset hzD, h0⟩
                    · exact (hpnotO1 (h1 ▸ hx)).elim
                    · exact (hxw (h2.trans (hcwUniq z' hz' hcz'))).elim
                  exact (card_le_card hsub).trans (hDegO x (sdiff_subset hx))
              · have hsub : nbrsIn Gp1 O1 p ⊆ {w} := by
                  intro z hz; obtain ⟨hzO1, hpz⟩ := (mem_nbrsIn Gp1).mp hz
                  rcases (hGp1Iff p z).mp hpz with h0 | ⟨z', hz', hcz', ⟨_, h2⟩ | ⟨h1, _⟩⟩
                  · exact (hpDegO1Zero z hzO1 h0).elim
                  · exact mem_singleton.mpr (h2.trans (hcwUniq z' hz' hcz'))
                  · exact (hpnotO1 (h1 ▸ hz')).elim
                have h1 := card_le_card hsub; simpa [degIn] using h1
            | none =>
              have hexW : ∀ w ∈ O1, ¬ Gp0.Adj it.c w := fun w hw hcw =>
                CompUtil.findFinset_none hfw w hw (hcEq.symm ▸ hcw)
              have hGp1Eq : Gp1 = Gp0 := by rw [hGp1Def, hfw]
              have hGp1Iff : ∀ x y, Gp1.Adj x y ↔ Gp0.Adj x y ∨
                  (∃ w ∈ O1, Gp0.Adj it.c w ∧ ((x = p ∧ y = w) ∨ (x = w ∧ y = p))) := fun x y => by
                rw [hGp1Eq]; exact ⟨Or.inl, fun h => h.elim id fun ⟨w, hw, hcw, _⟩ => (hexW w hw hcw).elim⟩
              refine ⟨hGp1Iff, ?_, fun x _ y _ => by rw [hGp1Eq],
                fun x hx => by
                  have hDegEq : degIn Gp1 (insert p O1) x = degIn Gp0 (insert p O1) x := by
                    unfold degIn; congr 1; ext z; simp only [mem_nbrsIn]; exact and_congr_right fun _ => by rw [hGp1Eq]
                  rw [hDegEq]
                  exact (degIn_mono Gp0 (insert_subset_insert p sdiff_subset) x).trans (hDegO x (sdiff_subset hx)), ?_⟩
              · refine ⟨hDisjPC0, disjoint_empty_right _, disjoint_empty_right _,
                  by simp [hT'sub], hT'card, hcC0,
                  fun v hv => by rcases mem_insert.mp hv with rfl | h; exact h1c'; exact (mem_singleton.mp h) ▸ h2c',
                  fun v hv c' hc' => by rcases mem_insert.mp hv with rfl | h; exact hs1' c' hc'; exact (mem_singleton.mp h) ▸ hs2' c' hc',
                  hClique, hUniqPort, fun _ _ _ _ h => by rwa [hGp1Eq], fun _ _ _ _ => by rw [hGp1Eq],
                  Or.inl ⟨it.c, mem_insert_self _ _, fun z hz hcz => by
                    rw [union_empty, hSdiffIns] at hz
                    rcases mem_union.mp hz with hzD | hzC
                    · rcases mem_insert.mp hzD with rfl | hzO1
                      · exact hcNotP hcz
                      · exact hexW z hzO1 hcz
                    · exact hCind it.c hcC0 z (mem_of_mem_erase hzC) hcz⟩,
                  fun h => by omega⟩
              · have h0 : nbrsIn Gp1 O1 p = ∅ := by
                  ext z; simp only [mem_nbrsIn, notMem_empty, iff_false]
                  rintro ⟨hz, hpz⟩; exact hpDegO1Zero z hz (hGp1Eq ▸ hpz)
                unfold degIn; rw [h0]; simp
          obtain ⟨hGp1Iff, hDelRec, hGp1OnO1, hDegO1, hDegP1⟩ := hStepGraph
          -- Now prove all IH preconditions for `(Gp1, O1, usedDouble = true)`!
          have hCind1 : IsIndep Gp1 C1 := fun x hx y hy hxy => by
            rcases (hGp1Iff x y).mp hxy with h0 | ⟨_, _, _, ⟨hxp, _⟩ | ⟨_, hyp⟩⟩
            · exact hCind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) h0
            · exact Finset.disjoint_left.mp hDisjPC1 (mem_insert_self p O1) (hxp ▸ hx)
            · exact Finset.disjoint_left.mp hDisjPC1 (mem_insert_self p O1) (hyp ▸ hy)
          have hBipO1 : IsBipartiteOn Gp1 O1 := by
            obtain ⟨P, hPO, hPi, hQi⟩ := hBipO
            refine ⟨P ∩ O1, inter_subset_right, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
            · exact hPi x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 ((hGp1OnO1 x (mem_inter.mp hx).2 y (mem_inter.mp hy).2).mp hxy)
            · have hx' : x ∈ O \ P := mem_sdiff.mpr ⟨sdiff_subset (mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩)⟩
              have hy' : y ∈ O \ P := mem_sdiff.mpr ⟨sdiff_subset (mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hy).1⟩)⟩
              exact hQi x hx' y hy' ((hGp1OnO1 x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1).mp hxy)
          have hCagree1 : ∀ x ∈ insert p O1, ∀ c' ∈ C1, Gp1.Adj x c' ↔ G.Adj x c' := fun x hx c' hc' => by
            rw [hGp1Iff x c']
            have hiff : (Gp0.Adj x c' ∨ ∃ w ∈ O1, Gp0.Adj it.c w ∧ (x = p ∧ c' = w ∨ x = w ∧ c' = p)) ↔ Gp0.Adj x c' := by
              constructor
              · rintro (h | ⟨w, hw, _, ⟨_, hcw⟩ | ⟨_, hcp⟩⟩)
                · exact h
                · exact (Finset.disjoint_left.mp hDisjPC1 (mem_insert_of_mem hw) (hcw ▸ hc')).elim
                · exact (Finset.disjoint_left.mp hDisjPC1 (mem_insert_self p O1) (hcp ▸ hc')).elim
              · exact Or.inl
            exact hiff.trans (hCagree x (insert_subset_insert p sdiff_subset hx) c' (mem_of_mem_erase hc'))
          have hDegC1 : ∀ c' ∈ C1 \ M, degIn Gp1 (insert p O1) c' ≤ 3 := fun c' hc' => by
            have hsub : nbrsIn Gp1 (insert p O1) c' ⊆ nbrsIn Gp0 (insert p O) c' := by
              intro z hz; obtain ⟨hzD, hcz⟩ := (mem_nbrsIn Gp1).mp hz
              have hczG := (hCagree1 z hzD c' (mem_sdiff.mp hc').1).mp hcz.symm
              exact (mem_nbrsIn Gp0).mpr ⟨insert_subset_insert p sdiff_subset hzD,
                ((hCagree z (insert_subset_insert p sdiff_subset hzD) c' (mem_of_mem_erase (mem_sdiff.mp hc').1)).mpr hczG).symm⟩
            exact (card_le_card hsub).trans (hDegC c' (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hc').1, (mem_sdiff.mp hc').2⟩))
          have hAgreeO1 : ∀ x ∈ D1 ∩ O1, ∀ y ∈ D1 ∩ O1, Gp1.Adj x y ↔ (splicePair G0 D1 it.u1 it.u2).Adj x y := by
            intro x hx y hy
            obtain ⟨hx1, hxO1⟩ := mem_inter.mp hx
            obtain ⟨hy1, hyO1⟩ := mem_inter.mp hy
            rw [hGp1OnO1 x hxO1 y hyO1, hsp0 x y]
            have hxy := hAgreeO x (mem_inter.mpr ⟨sdiff_subset hx1, sdiff_subset hxO1⟩)
              y (mem_inter.mpr ⟨sdiff_subset hy1, sdiff_subset hyO1⟩)
            have hno1 : ¬ G0.Adj it.u1 x := fun h => hu1NoO1 x hxO1 (hitEq ▸ (hAgreeO it.u1 (mem_inter.mpr ⟨hu1, hitEq ▸ h1O⟩) x (mem_inter.mpr ⟨sdiff_subset hx1, sdiff_subset hxO1⟩)).mpr h)
            have hno2 : ¬ G0.Adj it.u1 y := fun h => hu1NoO1 y hyO1 (hitEq ▸ (hAgreeO it.u1 (mem_inter.mpr ⟨hu1, hitEq ▸ h1O⟩) y (mem_inter.mpr ⟨sdiff_subset hy1, sdiff_subset hyO1⟩)).mpr h)
            simp [hxy, hno1, hno2]
          have hRepTl : IsPrescRep G (splicePair G0 D1 it.u1 it.u2) Gp1 D1 O1 C1 p tl tl' := by
            intro j hj hj'
            have hjS := hRep (j + 1) (by simp; omega) (by simp; omega)
            dsimp only [List.getElem_cons_succ] at hjS
            obtain ⟨hjcEq, hjCase⟩ := hjS
            set jt := tl[j]
            set jt' := tl'[j]'(by omega)
            have hjt1D1 : jt.u1 ∈ D1 := hTlVertsD1 (mem_schedVerts.mpr ⟨jt, List.getElem_mem hj, Or.inl rfl⟩)
            have hjt2D1 : jt.u2 ∈ D1 := hTlVertsD1 (mem_schedVerts.mpr ⟨jt, List.getElem_mem hj, Or.inr rfl⟩)
            refine ⟨hjcEq, ?_⟩
            rcases hjCase with ⟨hjEq, hj1O, hj2O⟩ | ⟨hj1O, hj2O, hjne', hj12', hjIso1, hjIso2, hjNotP, hjs1, hjs2, hjOld, hjDisj⟩
            · left
              have hNotT' : jt.u1 ∉ ({it'.u1, it'.u2} : Finset (Fin n)) ∧ jt.u2 ∉ ({it'.u1, it'.u2} : Finset (Fin n)) := by
                rw [hitEq]; exact ⟨(mem_sdiff.mp hjt1D1).2, (mem_sdiff.mp hjt2D1).2⟩
              exact ⟨hjEq, mem_sdiff.mpr ⟨hj1O, hNotT'.1⟩, mem_sdiff.mpr ⟨hj2O, hNotT'.2⟩⟩
            · right
              have hd0 := hjDisj 0 (by simp) (by omega)
              dsimp only [List.getElem_cons_zero] at hd0
              have hj1O1 : jt'.u1 ∈ O1 := mem_sdiff.mpr ⟨hj1O, by simp [hd0.1, hd0.2.1]⟩
              have hj2O1 : jt'.u2 ∈ O1 := mem_sdiff.mpr ⟨hj2O, by simp [hd0.2.2.1, hd0.2.2.2]⟩
              have hjtC1 : jt.c ∈ C1 := (hTlItemAdj jt (List.getElem_mem hj)).1
              have hjtNeC : jt.c ≠ it.c := (mem_erase.mp hjtC1).1
              have hj1NoC : ¬ Gp0.Adj it.c jt'.u1 := fun h =>
                hjtNeC.symm ((hjs1 it.c hcC0).mp ((hCagree jt'.u1 (mem_insert_of_mem hj1O) it.c hcC0).mp h.symm))
              have hj2NoC : ¬ Gp0.Adj it.c jt'.u2 := fun h =>
                hjtNeC.symm ((hjs2 it.c hcC0).mp ((hCagree jt'.u2 (mem_insert_of_mem hj2O) it.c hcC0).mp h.symm))
              have hIsoKeep : ∀ a b, a ∈ O1 → b ∈ O1 → nbrsIn Gp0 O a = {b} → nbrsIn Gp1 O1 a = {b} := fun a b ha hb hIso => by
                ext z; simp only [mem_nbrsIn, mem_singleton]
                constructor
                · rintro ⟨hz, haz⟩
                  exact mem_singleton.mp (hIso ▸ (mem_nbrsIn Gp0).mpr ⟨sdiff_subset hz, (hGp1OnO1 a ha z hz).mp haz⟩)
                · intro hz; rw [hz]
                  exact ⟨hb, (hGp1OnO1 a ha b hb).mpr ((mem_nbrsIn Gp0).mp (hIso.symm ▸ mem_singleton_self b)).2⟩
              refine ⟨hj1O1, hj2O1, hjne', (hGp1OnO1 jt'.u1 hj1O1 jt'.u2 hj2O1).mpr hj12',
                hIsoKeep jt'.u1 jt'.u2 hj1O1 hj2O1 hjIso1,
                hIsoKeep jt'.u2 jt'.u1 hj2O1 hj1O1 hjIso2,
                Or.inl (fun hpj => by
                  rcases (hGp1Iff p jt'.u1).mp hpj with h0 | ⟨w, hw, hcw, ⟨_, h2⟩ | ⟨h1, _⟩⟩
                  · exact hpDegO1Zero jt'.u1 hj1O1 h0
                  · exact hj1NoC (h2 ▸ hcw)
                  · exact hpnotO1 (h1 ▸ hw)),
                fun c' hc' => hjs1 c' (mem_of_mem_erase hc'),
                fun c' hc' => hjs2 c' (mem_of_mem_erase hc'),
                hjOld.elim (fun h => Or.inl (hOldKeep jt.u1 jt.u2 hjt1D1 hjt2D1 h))
                  (fun h => Or.inr (hOldKeep jt.u2 jt.u1 hjt2D1 hjt1D1 h)),
                fun k hk hkj => by
                  have h := hjDisj (k + 1) (by simp; omega) (by omega)
                  simpa using h⟩
          have hih := ih (usedDouble := true) hlenTl hst1 hpnotO1 (Subset.trans sdiff_subset hOsubOrig)
              hDisjPC1 hO1card hCind1 hBipO1 hDegO1 hDegP1 hDegC1
              (fun _ _ _ h => by cases h) (fun w hw => hFinHitC w (hO1sdiff ▸ hw)) hAgreeO1 hCagree1 hCagree01
              (fun h => by cases h) hRepTl
          have hC1eq' : C0.erase it'.c = C1 := by rw [hcEq]
          dsimp only; rw [hC1eq']
          cases hrec : prescribedReplayInd_fn G p Gp1 O1 C1 tl' with
          | fail i itF =>
            rw [hrec] at hih; dsimp only at hih ⊢
            obtain ⟨hi, hF, hiEq, hiPc, hi1K, hi2K, hine, hi1c, hi2c⟩ := hih
            exact ⟨by simp; omega, by simpa using hF, by simpa using hiEq, hiPc, hi1K, hi2K, hine, hi1c, hi2c⟩
          | ok Gfin instFin Ofin recsTl =>
            rw [hrec] at hih; dsimp only at hih ⊢
            obtain ⟨hdelTl, hrecsLen, hOfinEq, hOfinCard, hBipFin, hDegFinLe, hDegFin2, hCagreeFin, hTraceTl⟩ := hih
            have hOfinEq' : Ofin = O \ schedVerts (it' :: tl') := hOfinEq.trans hO1sdiff
            have hDelRec' : DelRecValid ∅ ∅ 2
                { T := {it'.u1, it'.u2}, c := it'.c, Gbefore := Gp0, Gafter := Gp1,
                  Dbefore := insert p O, Cbefore := C0, decBefore := instP0 } := by
              rw [hcEq]; exact hDelRec
            refine ⟨delChain_append ⟨hDelRec', rfl, hSdiffIns, by rw [hcEq], ⟨rfl, rfl, rfl⟩⟩ hdelTl,
              by simp [hrecsLen], hOfinEq', by simp only [List.length_cons]; omega, hBipFin,
              fun x hx => (hDegFinLe x hx).trans (by
                have hxO1 : x ∈ O1 := sdiff_subset (hOfinEq ▸ hx)
                have hsub : nbrsIn Gp1 O1 x ⊆ nbrsIn Gp0 O x := fun z hz => by
                  obtain ⟨hz1, hxz⟩ := (mem_nbrsIn Gp1).mp hz
                  exact (mem_nbrsIn Gp0).mpr ⟨sdiff_subset hz1, (hGp1OnO1 x hxO1 z hz1).mp hxz⟩
                exact card_le_card hsub),
              hDegFin2, hCagreeFin, fun t ht hpt0 htNoSched hptFin => ?_⟩
            have htO1 : t ∈ O1 := sdiff_subset (hOfinEq ▸ ht)
            by_cases hpt1 : Gp1.Adj p t
            · rcases (hGp1Iff p t).mp hpt1 with h0 | ⟨w, hw, hcw, ⟨_, htw⟩ | ⟨h1, _⟩⟩
              · exact (hpt0 h0).elim
              · exact ⟨0, by simp, by simpa using hitEq, hu1K, hu2K,
                  ((hCagree t (mem_insert_of_mem (sdiff_subset htO1)) it.c hcC0).mp (htw ▸ hcw).symm).symm⟩
              · exact (hpnotO1 (h1 ▸ hw)).elim
            · have htNoTl : ∀ u ∈ schedVerts tl', ¬ Gp1.Adj t u := fun u hu htu => by
                have huSched : u ∈ schedVerts (it' :: tl') := by
                  simp only [schedVerts, List.foldr_cons, mem_insert]; exact Or.inr (Or.inr hu)
                rcases (hGp1Iff t u).mp htu with h0 | ⟨_, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
                · exact htNoSched u huSched h0
                · exact hpnotO1 (h1 ▸ htO1)
                · exact hpnotO1 (h2 ▸ (by
                    obtain ⟨jt', hjt'm, huj⟩ := mem_schedVerts.mp hu
                    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hjt'm
                    have hkR := hRepTl k (by omega) hk
                    rcases hkR.2 with ⟨hkEq, h1, h2'⟩ | ⟨h1, h2', _⟩
                    · change tl'[k] = tl[k] at hkEq; rw [hkEq] at huj
                      rcases huj with heq | heq; exact heq ▸ h1; exact heq ▸ h2'
                    · rcases huj with heq | heq; exact heq ▸ h1; exact heq ▸ h2'))
              obtain ⟨i, hi, hiEq, hi1K, hi2K, hict⟩ := hTraceTl t ht hpt1 htNoTl hptFin
              exact ⟨i + 1, by simp; omega, by simpa using hiEq, hi1K, hi2K, hict⟩
      · rw [ite_eq_right hDbl]
        -- ==================== ORDINARY (NON-DOUBLE) CASE ====================
        set Gp1 := splicePair Gp0 (insert p O1) it'.u1 it'.u2
        have hspP := (splicePair_spec Gp0 hdu1 hdu2).2
        -- No vertex `x ∈ insert p O1` is adjacent to BOTH `it'.u1` and `it'.u2`!
        have hNoBoth : ∀ x ∈ insert p O1, ¬ (Gp0.Adj it'.u1 x ∧ Gp0.Adj it'.u2 x) := by
          intro x hx ⟨h1x, h2x⟩
          rcases mem_insert.mp hx with rfl | hxO1
          · exact hDbl ⟨h1x, h2x⟩
          · obtain ⟨P, _, hPi, hQi⟩ := hBipO
            by_cases h1P : it'.u1 ∈ P
            · have h2NotP : it'.u2 ∉ P := fun h2P => hPi it'.u1 h1P it'.u2 h2P h12'
              by_cases hxP : x ∈ P
              · exact hPi it'.u1 h1P x hxP h1x
              · exact hQi it'.u2 (mem_sdiff.mpr ⟨h2O, h2NotP⟩) x (mem_sdiff.mpr ⟨sdiff_subset hxO1, hxP⟩) h2x
            · have h2P : it'.u2 ∈ P := by
                by_contra h2NotP
                exact hQi it'.u1 (mem_sdiff.mpr ⟨h1O, h1P⟩) it'.u2 (mem_sdiff.mpr ⟨h2O, h2NotP⟩) h12'
              by_cases hxP : x ∈ P
              · exact hPi it'.u2 h2P x hxP h2x
              · exact hQi it'.u1 (mem_sdiff.mpr ⟨h1O, h1P⟩) x (mem_sdiff.mpr ⟨sdiff_subset hxO1, hxP⟩) h1x
        -- Every `x ∈ insert p O1` satisfies `degIn Gp1 (insert p O1) x ≤ degIn Gp0 (insert p O) x`!
        have hDegLeOrig : ∀ x ∈ insert p O1, degIn Gp1 (insert p O1) x ≤ degIn Gp0 (insert p O) x := by
          intro x hx
          by_cases hnew : ∃ y ∈ insert p O1, Gp1.Adj x y ∧ ¬ Gp0.Adj x y
          · obtain ⟨y, hy, hxy1, hxy0⟩ := hnew
            have hor : Gp0.Adj it'.u1 x ∧ Gp0.Adj it'.u2 y ∨ Gp0.Adj it'.u1 y ∧ Gp0.Adj it'.u2 x :=
              ((hspP x y).mp hxy1).resolve_left hxy0 |>.2.2.2
            have hUniqNew : ∀ z ∈ insert p O1, Gp1.Adj x z → ¬ Gp0.Adj x z → z = y := by
              intro z hz hxz1 hxz0
              have horZ := ((hspP x z).mp hxz1).resolve_left hxz0 |>.2.2.2
              rcases hor with ⟨h1x, h2y⟩ | ⟨h1y, h2x⟩
              · rcases horZ with ⟨_, h2z⟩ | ⟨_, h2x'⟩
                · exact hUniqPort it'.u2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                    z (by rw [union_empty, hSdiffIns]; exact mem_union_left _ hz)
                    y (by rw [union_empty, hSdiffIns]; exact mem_union_left _ hy) h2z h2y
                · exact (hNoBoth x hx ⟨h1x, h2x'⟩).elim
              · rcases horZ with ⟨h1x', _⟩ | ⟨h1z, _⟩
                · exact (hNoBoth x hx ⟨h1x', h2x⟩).elim
                · exact hUniqPort it'.u1 (mem_insert_of_mem (mem_insert_self _ _))
                    z (by rw [union_empty, hSdiffIns]; exact mem_union_left _ hz)
                    y (by rw [union_empty, hSdiffIns]; exact mem_union_left _ hy) h1z h1y
            have hsub1 : nbrsIn Gp1 (insert p O1) x ⊆ insert y (nbrsIn Gp0 (insert p O1) x) := by
              intro z hz; obtain ⟨hzD, hxz1⟩ := (mem_nbrsIn Gp1).mp hz
              by_cases hxz0 : Gp0.Adj x z
              · exact mem_insert_of_mem ((mem_nbrsIn Gp0).mpr ⟨hzD, hxz0⟩)
              · exact mem_insert.mpr (Or.inl (hUniqNew z hzD hxz1 hxz0))
            obtain ⟨u, huT, hxu⟩ : ∃ u ∈ ({it'.u1, it'.u2} : Finset (Fin n)), Gp0.Adj x u :=
              hor.elim (fun h => ⟨it'.u1, mem_insert_self _ _, h.1.symm⟩)
                (fun h => ⟨it'.u2, mem_insert_of_mem (mem_singleton_self _), h.2.symm⟩)
            have huNotD1 : u ∉ nbrsIn Gp0 (insert p O1) x := fun h => by
              have h1 := ((mem_nbrsIn Gp0).mp h).1
              rw [← hSdiffIns] at h1; exact (mem_sdiff.mp h1).2 huT
            have hsub2 : insert u (nbrsIn Gp0 (insert p O1) x) ⊆ nbrsIn Gp0 (insert p O) x :=
              insert_subset ((mem_nbrsIn Gp0).mpr ⟨hT'sub huT, hxu⟩)
                (fun z hz => (mem_nbrsIn Gp0).mpr ⟨insert_subset_insert p sdiff_subset ((mem_nbrsIn Gp0).mp hz).1, ((mem_nbrsIn Gp0).mp hz).2⟩)
            have h1 := card_le_card hsub1
            have h2 := card_insert_le y (nbrsIn Gp0 (insert p O1) x)
            have h3 := card_le_card hsub2; rw [card_insert_of_notMem huNotD1] at h3
            unfold degIn; omega
          · push Not at hnew
            have hsub : nbrsIn Gp1 (insert p O1) x ⊆ nbrsIn Gp0 (insert p O) x := fun z hz => by
              obtain ⟨hzD, hxz1⟩ := (mem_nbrsIn Gp1).mp hz
              exact (mem_nbrsIn Gp0).mpr ⟨insert_subset_insert p sdiff_subset hzD, hnew z hzD hxz1⟩
            exact card_le_card hsub
        have hDegO1LeOrig : ∀ x ∈ O1, degIn Gp1 O1 x ≤ degIn Gp0 O x := by
          intro x hx
          by_cases hnew : ∃ y ∈ O1, Gp1.Adj x y ∧ ¬ Gp0.Adj x y
          · obtain ⟨y, hy, hxy1, hxy0⟩ := hnew
            have hor := ((hspP x y).mp hxy1).resolve_left hxy0 |>.2.2.2
            have hUniqNew : ∀ z ∈ O1, Gp1.Adj x z → ¬ Gp0.Adj x z → z = y := fun z hz hxz1 hxz0 => by
              have horZ := ((hspP x z).mp hxz1).resolve_left hxz0 |>.2.2.2
              rcases hor with ⟨h1x, h2y⟩ | ⟨h1y, h2x⟩
              · rcases horZ with ⟨_, h2z⟩ | ⟨_, h2x'⟩
                · exact hUniqPort it'.u2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                    z (by rw [union_empty, hSdiffIns]; exact mem_union_left _ (mem_insert_of_mem hz))
                    y (by rw [union_empty, hSdiffIns]; exact mem_union_left _ (mem_insert_of_mem hy)) h2z h2y
                · exact (hNoBoth x (mem_insert_of_mem hx) ⟨h1x, h2x'⟩).elim
              · rcases horZ with ⟨h1x', _⟩ | ⟨h1z, _⟩
                · exact (hNoBoth x (mem_insert_of_mem hx) ⟨h1x', h2x⟩).elim
                · exact hUniqPort it'.u1 (mem_insert_of_mem (mem_insert_self _ _))
                    z (by rw [union_empty, hSdiffIns]; exact mem_union_left _ (mem_insert_of_mem hz))
                    y (by rw [union_empty, hSdiffIns]; exact mem_union_left _ (mem_insert_of_mem hy)) h1z h1y
            have hsub1 : nbrsIn Gp1 O1 x ⊆ insert y (nbrsIn Gp0 O1 x) := fun z hz => by
              obtain ⟨hz1, hxz1⟩ := (mem_nbrsIn Gp1).mp hz
              by_cases hxz0 : Gp0.Adj x z
              · exact mem_insert_of_mem ((mem_nbrsIn Gp0).mpr ⟨hz1, hxz0⟩)
              · exact mem_insert.mpr (Or.inl (hUniqNew z hz1 hxz1 hxz0))
            obtain ⟨u, huT, huO, hxu⟩ : ∃ u ∈ ({it'.u1, it'.u2} : Finset (Fin n)), u ∈ O ∧ Gp0.Adj x u :=
              hor.elim (fun h => ⟨it'.u1, mem_insert_self _ _, h1O, h.1.symm⟩)
                (fun h => ⟨it'.u2, mem_insert_of_mem (mem_singleton_self _), h2O, h.2.symm⟩)
            have huNotO1 : u ∉ nbrsIn Gp0 O1 x := fun h => (mem_sdiff.mp ((mem_nbrsIn Gp0).mp h).1).2 huT
            have hsub2 : insert u (nbrsIn Gp0 O1 x) ⊆ nbrsIn Gp0 O x :=
              insert_subset ((mem_nbrsIn Gp0).mpr ⟨huO, hxu⟩)
                (fun z hz => (mem_nbrsIn Gp0).mpr ⟨sdiff_subset ((mem_nbrsIn Gp0).mp hz).1, ((mem_nbrsIn Gp0).mp hz).2⟩)
            have h1 := card_le_card hsub1
            have h2 := card_insert_le y (nbrsIn Gp0 O1 x)
            have h3 := card_le_card hsub2; rw [card_insert_of_notMem huNotO1] at h3
            unfold degIn; omega
          · push Not at hnew
            exact card_le_card fun z hz => by
              obtain ⟨hz1, hxz1⟩ := (mem_nbrsIn Gp1).mp hz
              exact (mem_nbrsIn Gp0).mpr ⟨sdiff_subset hz1, hnew z hz1 hxz1⟩
        have hDelRec : DelRecValid ∅ ∅ 2
            { T := {it'.u1, it'.u2}, c := it.c, Gbefore := Gp0, Gafter := Gp1,
              Dbefore := insert p O, Cbefore := C0, decBefore := instP0 } := by
          refine ⟨hDisjPC0, disjoint_empty_right _, disjoint_empty_right _,
            by simp [hT'sub], hT'card, hcC0,
            fun v hv => by rcases mem_insert.mp hv with rfl | h; exact h1c'; exact (mem_singleton.mp h) ▸ h2c',
            fun v hv c' hc' => by rcases mem_insert.mp hv with rfl | h; exact hs1' c' hc'; exact (mem_singleton.mp h) ▸ hs2' c' hc',
            hClique, hUniqPort,
            fun x _ y _ hxy => (hspP x y).mpr (Or.inl hxy),
            fun x _ c' hc' => by
              rw [hspP x c']; have hcNot : c' ∉ insert p O1 := Finset.disjoint_right.mp hDisjPC1 hc'
              simp [hcNot],
            ?_, fun h => by omega⟩
          by_cases h1p : ∃ p1 ∈ insert p O1, Gp0.Adj it'.u1 p1
          · obtain ⟨p1, hp1, h1p1⟩ := h1p
            by_cases h2p : ∃ p2 ∈ insert p O1, Gp0.Adj it'.u2 p2
            · obtain ⟨p2, hp2, h2p2⟩ := h2p
              have hp12 : p1 ≠ p2 := fun e => hNoBoth p1 hp1 ⟨h1p1, e ▸ h2p2⟩
              exact Or.inr ⟨it'.u1, mem_insert_of_mem (mem_insert_self _ _),
                it'.u2, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
                p1, by rw [union_empty, hSdiffIns]; exact mem_union_left _ hp1,
                p2, by rw [union_empty, hSdiffIns]; exact mem_union_left _ hp2,
                h1p1, h2p2, (hspP p1 p2).mpr (Or.inr ⟨hp12, hp1, hp2, Or.inl ⟨h1p1, h2p2⟩⟩)⟩
            · push Not at h2p
              exact Or.inl ⟨it'.u2, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), fun z hz h2z => by
                rw [union_empty, hSdiffIns] at hz
                rcases mem_union.mp hz with h | h; exact h2p z h h2z; exact hs2' z h h2z⟩
          · push Not at h1p
            exact Or.inl ⟨it'.u1, mem_insert_of_mem (mem_insert_self _ _), fun z hz h1z => by
              rw [union_empty, hSdiffIns] at hz
              rcases mem_union.mp hz with h | h; exact h1p z h h1z; exact hs1' z h h1z⟩
        have hCind1 : IsIndep Gp1 C1 := fun x hx y hy hxy => by
          rw [hspP x y] at hxy
          have hxNot : x ∉ insert p O1 := Finset.disjoint_right.mp hDisjPC1 hx
          exact hCind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) (hxy.resolve_right (fun h => hxNot h.2.1))
        have hBipO1 : IsBipartiteOn Gp1 O1 := by
          obtain ⟨P, hPO, hPi, hQi⟩ := hBipO
          refine ⟨P ∩ O1, inter_subset_right, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
          · obtain ⟨hxP, hx1⟩ := mem_inter.mp hx; obtain ⟨hyP, hy1⟩ := mem_inter.mp hy
            rcases (hspP x y).mp hxy with h0 | ⟨_, _, _, ⟨h1x, h2y⟩ | ⟨h1y, h2x⟩⟩
            · exact hPi x hxP y hyP h0
            · by_cases h1P : it'.u1 ∈ P
              · exact hPi it'.u1 h1P x hxP h1x
              · have h2P : it'.u2 ∈ P := by by_contra h2; exact hQi it'.u1 (mem_sdiff.mpr ⟨h1O, h1P⟩) it'.u2 (mem_sdiff.mpr ⟨h2O, h2⟩) h12'
                exact hPi it'.u2 h2P y hyP h2y
            · by_cases h1P : it'.u1 ∈ P
              · exact hPi it'.u1 h1P y hyP h1y
              · have h2P : it'.u2 ∈ P := by by_contra h2; exact hQi it'.u1 (mem_sdiff.mpr ⟨h1O, h1P⟩) it'.u2 (mem_sdiff.mpr ⟨h2O, h2⟩) h12'
                exact hPi it'.u2 h2P x hxP h2x
          · have hxO : x ∈ O \ P := mem_sdiff.mpr ⟨sdiff_subset (mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩)⟩
            have hyO : y ∈ O \ P := mem_sdiff.mpr ⟨sdiff_subset (mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hy).1⟩)⟩
            rcases (hspP x y).mp hxy with h0 | ⟨_, _, _, ⟨h1x, h2y⟩ | ⟨h1y, h2x⟩⟩
            · exact hQi x hxO y hyO h0
            · by_cases h1P : it'.u1 ∈ P
              · have h2NotP : it'.u2 ∉ P := fun h2 => hPi it'.u1 h1P it'.u2 h2 h12'
                exact hQi it'.u2 (mem_sdiff.mpr ⟨h2O, h2NotP⟩) y hyO h2y
              · exact hQi it'.u1 (mem_sdiff.mpr ⟨h1O, h1P⟩) x hxO h1x
            · by_cases h1P : it'.u1 ∈ P
              · have h2NotP : it'.u2 ∉ P := fun h2 => hPi it'.u1 h1P it'.u2 h2 h12'
                exact hQi it'.u2 (mem_sdiff.mpr ⟨h2O, h2NotP⟩) x hxO h2x
              · exact hQi it'.u1 (mem_sdiff.mpr ⟨h1O, h1P⟩) y hyO h1y
        have hDegO1 : ∀ x ∈ O1, degIn Gp1 (insert p O1) x ≤ 2 := fun x hx =>
          (hDegLeOrig x (mem_insert_of_mem hx)).trans (hDegO x (sdiff_subset hx))
        have hDegP1 : degIn Gp1 O1 p ≤ if usedDouble then 1 else 2 := by
          have hEq1 : degIn Gp1 O1 p = degIn Gp1 (insert p O1) p := by
            unfold degIn; congr 1; ext z; simp only [mem_nbrsIn, mem_insert]
            constructor; rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
            rintro ⟨rfl | h1, h2⟩; exact (Gp1.loopless.irrefl _ h2).elim; exact ⟨h1, h2⟩
          have hEq0 : degIn Gp0 O p = degIn Gp0 (insert p O) p := by
            unfold degIn; congr 1; ext z; simp only [mem_nbrsIn, mem_insert]
            constructor; rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
            rintro ⟨rfl | h1, h2⟩; exact (Gp0.loopless.irrefl _ h2).elim; exact ⟨h1, h2⟩
          rw [hEq1]; exact (hDegLeOrig p (mem_insert_self p O1)).trans (hEq0 ▸ hDegP)
        have hCagree1 : ∀ x ∈ insert p O1, ∀ c' ∈ C1, Gp1.Adj x c' ↔ G.Adj x c' := fun x hx c' hc' => by
          rw [hspP x c']; have hcNot : c' ∉ insert p O1 := Finset.disjoint_right.mp hDisjPC1 hc'
          simp only [hcNot, false_and, and_false, or_false]
          exact hCagree x (insert_subset_insert p sdiff_subset hx) c' (mem_of_mem_erase hc')
        have hDegC1 : ∀ c' ∈ C1 \ M, degIn Gp1 (insert p O1) c' ≤ 3 := fun c' hc' => by
          have hsub : nbrsIn Gp1 (insert p O1) c' ⊆ nbrsIn Gp0 (insert p O) c' := fun z hz => by
            obtain ⟨hzD, hcz⟩ := (mem_nbrsIn Gp1).mp hz
            have hczG := (hCagree1 z hzD c' (mem_sdiff.mp hc').1).mp hcz.symm
            exact (mem_nbrsIn Gp0).mpr ⟨insert_subset_insert p sdiff_subset hzD,
              ((hCagree z (insert_subset_insert p sdiff_subset hzD) c' (mem_of_mem_erase (mem_sdiff.mp hc').1)).mpr hczG).symm⟩
          exact (card_le_card hsub).trans (hDegC c' (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hc').1, (mem_sdiff.mp hc').2⟩))
        have hDeg1If2X1 : ∀ w ∈ O1, (∃ c1 ∈ C1, ∃ c2 ∈ C1, c1 ≠ c2 ∧ G.Adj w c1 ∧ G.Adj w c2) →
            usedDouble = false → degIn Gp1 (insert p O1) w ≤ 1 := fun w hw ⟨c1, hc1, c2, hc2, hne12, h1, h2⟩ huF =>
          (hDegLeOrig w (mem_insert_of_mem hw)).trans
            (hDeg1If2X w (sdiff_subset hw) ⟨c1, mem_of_mem_erase hc1, c2, mem_of_mem_erase hc2, hne12, h1, h2⟩ huF)
        have hAgreeO1 : ∀ x ∈ D1 ∩ O1, ∀ y ∈ D1 ∩ O1, Gp1.Adj x y ↔ (splicePair G0 D1 it.u1 it.u2).Adj x y := by
          intro x hx y hy
          obtain ⟨hx1, hxO1⟩ := mem_inter.mp hx; obtain ⟨hy1, hyO1⟩ := mem_inter.mp hy
          rcases hCase0 with ⟨hitEq, h1O', h2O'⟩ | ⟨_, _, _, _, hIso1, hIso2, _, _, _, hOldPen, _⟩
          · rw [hspP x y, hsp0 x y, hitEq]
            have hxy := hAgreeO x (mem_inter.mpr ⟨sdiff_subset hx1, sdiff_subset hxO1⟩)
              y (mem_inter.mpr ⟨sdiff_subset hy1, sdiff_subset hyO1⟩)
            have h1x := hAgreeO it.u1 (mem_inter.mpr ⟨hu1, h1O'⟩) x (mem_inter.mpr ⟨sdiff_subset hx1, sdiff_subset hxO1⟩)
            have h2y := hAgreeO it.u2 (mem_inter.mpr ⟨hu2, h2O'⟩) y (mem_inter.mpr ⟨sdiff_subset hy1, sdiff_subset hyO1⟩)
            have h1y := hAgreeO it.u1 (mem_inter.mpr ⟨hu1, h1O'⟩) y (mem_inter.mpr ⟨sdiff_subset hy1, sdiff_subset hyO1⟩)
            have h2x := hAgreeO it.u2 (mem_inter.mpr ⟨hu2, h2O'⟩) x (mem_inter.mpr ⟨sdiff_subset hx1, sdiff_subset hxO1⟩)
            simp only [hxy, h1x, h2y, h1y, h2x, hx1, hy1, mem_insert_of_mem hxO1, mem_insert_of_mem hyO1, true_and]
          · have hGp1eq : Gp1.Adj x y ↔ Gp0.Adj x y := by
              rw [hspP x y]; constructor
              · rintro (h | ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
                · exact h
                · have : x = it'.u2 := mem_singleton.mp (hIso1 ▸ (mem_nbrsIn Gp0).mpr ⟨sdiff_subset hxO1, h1⟩)
                  exact ((mem_sdiff.mp hxO1).2 (this ▸ mem_insert_of_mem (mem_singleton_self _))).elim
                · have : y = it'.u2 := mem_singleton.mp (hIso1 ▸ (mem_nbrsIn Gp0).mpr ⟨sdiff_subset hyO1, h1⟩)
                  exact ((mem_sdiff.mp hyO1).2 (this ▸ mem_insert_of_mem (mem_singleton_self _))).elim
              · exact Or.inl
            have hG1eq : (splicePair G0 D1 it.u1 it.u2).Adj x y ↔ G0.Adj x y := by
              rw [hsp0 x y]; constructor
              · rintro (h | ⟨_, hxD, hyD, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
                · exact h
                · rcases hOldPen with hp1 | hp2
                  · have : x = it.u2 := mem_singleton.mp (hp1 ((mem_nbrsIn G0).mpr ⟨sdiff_subset hxD, h1⟩))
                    exact ((mem_sdiff.mp hxD).2 (this ▸ mem_insert_of_mem (mem_singleton_self _))).elim
                  · have : y = it.u1 := mem_singleton.mp (hp2 ((mem_nbrsIn G0).mpr ⟨sdiff_subset hyD, h2⟩))
                    exact ((mem_sdiff.mp hyD).2 (this ▸ mem_insert_self _ _)).elim
                · rcases hOldPen with hp1 | hp2
                  · have : y = it.u2 := mem_singleton.mp (hp1 ((mem_nbrsIn G0).mpr ⟨sdiff_subset hyD, h1⟩))
                    exact ((mem_sdiff.mp hyD).2 (this ▸ mem_insert_of_mem (mem_singleton_self _))).elim
                  · have : x = it.u1 := mem_singleton.mp (hp2 ((mem_nbrsIn G0).mpr ⟨sdiff_subset hxD, h2⟩))
                    exact ((mem_sdiff.mp hxD).2 (this ▸ mem_insert_self _ _)).elim
              · exact Or.inl
            rw [hGp1eq, hG1eq]
            exact hAgreeO x (mem_inter.mpr ⟨sdiff_subset hx1, sdiff_subset hxO1⟩)
              y (mem_inter.mpr ⟨sdiff_subset hy1, sdiff_subset hyO1⟩)
        have hReachBefore1 : usedDouble = false → ∀ x ∈ insert p O1, ∀ y ∈ insert p O1, Gp1.Adj x y →
            ReachIn G (insert p Oorig) x y := fun huF x hx y hy hxy => by
          rcases (hspP x y).mp hxy with h0 | ⟨_, _, _, ⟨h1x, h2y⟩ | ⟨h1y, h2x⟩⟩
          · exact hReachBefore huF x (insert_subset_insert p sdiff_subset hx) y (insert_subset_insert p sdiff_subset hy) h0
          · exact reachIn_trans_local
              (reachIn_trans_local
                (hReachBefore huF x (insert_subset_insert p sdiff_subset hx) it'.u1 (mem_insert_of_mem h1O) h1x.symm)
                (hReachBefore huF it'.u1 (mem_insert_of_mem h1O) it'.u2 (mem_insert_of_mem h2O) h12'))
              (hReachBefore huF it'.u2 (mem_insert_of_mem h2O) y (insert_subset_insert p sdiff_subset hy) h2y)
          · exact reachIn_trans_local
              (reachIn_trans_local
                (hReachBefore huF x (insert_subset_insert p sdiff_subset hx) it'.u2 (mem_insert_of_mem h2O) h2x.symm)
                (hReachBefore huF it'.u2 (mem_insert_of_mem h2O) it'.u1 (mem_insert_of_mem h1O) h12'.symm))
              (hReachBefore huF it'.u1 (mem_insert_of_mem h1O) y (insert_subset_insert p sdiff_subset hy) h1y)
        have hRepTl : IsPrescRep G (splicePair G0 D1 it.u1 it.u2) Gp1 D1 O1 C1 p tl tl' := by
          intro j hj hj'
          have hjS := hRep (j + 1) (by simp; omega) (by simp; omega)
          dsimp only [List.getElem_cons_succ] at hjS
          obtain ⟨hjcEq, hjCase⟩ := hjS
          set jt := tl[j]
          set jt' := tl'[j]'(by omega)
          have hjt1D1 : jt.u1 ∈ D1 := hTlVertsD1 (mem_schedVerts.mpr ⟨jt, List.getElem_mem hj, Or.inl rfl⟩)
          have hjt2D1 : jt.u2 ∈ D1 := hTlVertsD1 (mem_schedVerts.mpr ⟨jt, List.getElem_mem hj, Or.inr rfl⟩)
          refine ⟨hjcEq, ?_⟩
          rcases hjCase with ⟨hjEq, hj1O, hj2O⟩ | ⟨hj1O, hj2O, hjne', hj12', hjIso1, hjIso2, hjNotP, hjs1, hjs2, hjOld, hjDisj⟩
          · left
            have hNotT' : jt.u1 ∉ ({it'.u1, it'.u2} : Finset (Fin n)) ∧ jt.u2 ∉ ({it'.u1, it'.u2} : Finset (Fin n)) := by
              rcases hCase0 with ⟨hitEq, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h0Disj⟩
              · rw [hitEq]; exact ⟨(mem_sdiff.mp hjt1D1).2, (mem_sdiff.mp hjt2D1).2⟩
              · have hd := h0Disj (j + 1) (by simp; omega) (by omega)
                dsimp only [List.getElem_cons_succ] at hd
                change it'.u1 ≠ jt'.u1 ∧ it'.u1 ≠ jt'.u2 ∧ it'.u2 ≠ jt'.u1 ∧ it'.u2 ≠ jt'.u2 at hd
                rw [hjEq] at hd
                simp only [mem_insert, mem_singleton]; push Not
                exact ⟨⟨hd.1.symm, hd.2.2.1.symm⟩, ⟨hd.2.1.symm, hd.2.2.2.symm⟩⟩
            exact ⟨hjEq, mem_sdiff.mpr ⟨hj1O, hNotT'.1⟩, mem_sdiff.mpr ⟨hj2O, hNotT'.2⟩⟩
          · right
            have hd0 := hjDisj 0 (by simp) (by omega)
            dsimp only [List.getElem_cons_zero] at hd0
            have hj1O1 : jt'.u1 ∈ O1 := mem_sdiff.mpr ⟨hj1O, by simp [hd0.1, hd0.2.1]⟩
            have hj2O1 : jt'.u2 ∈ O1 := mem_sdiff.mpr ⟨hj2O, by simp [hd0.2.2.1, hd0.2.2.2]⟩
            have hNoT' : ∀ a b, a ∈ O1 → b ∈ O1 → nbrsIn Gp0 O a = {b} →
                ¬ Gp0.Adj it'.u1 a ∧ ¬ Gp0.Adj it'.u2 a := fun a b _ hb hIso =>
              ⟨fun h => (mem_sdiff.mp hb).2 ((mem_singleton.mp (hIso ▸ (mem_nbrsIn Gp0).mpr ⟨h1O, h.symm⟩)) ▸ mem_insert_self _ _),
               fun h => (mem_sdiff.mp hb).2 ((mem_singleton.mp (hIso ▸ (mem_nbrsIn Gp0).mpr ⟨h2O, h.symm⟩)) ▸ mem_insert_of_mem (mem_singleton_self _))⟩
            have h1NoT := hNoT' jt'.u1 jt'.u2 hj1O1 hj2O1 hjIso1
            have h2NoT := hNoT' jt'.u2 jt'.u1 hj2O1 hj1O1 hjIso2
            have hIsoKeep : ∀ a b, a ∈ O1 → b ∈ O1 → nbrsIn Gp0 O a = {b} → nbrsIn Gp1 O1 a = {b} := fun a b ha hb hIso => by
              have hno := hNoT' a b ha hb hIso
              ext z; simp only [mem_nbrsIn, mem_singleton]
              constructor
              · rintro ⟨hz, haz⟩
                rcases (hspP a z).mp haz with h0 | ⟨_, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
                · exact mem_singleton.mp (hIso ▸ (mem_nbrsIn Gp0).mpr ⟨sdiff_subset hz, h0⟩)
                · exact (hno.1 h1).elim
                · exact (hno.2 h2).elim
              · intro hz; rw [hz]
                exact ⟨hb, (hspP a b).mpr (Or.inl ((mem_nbrsIn Gp0).mp (hIso.symm ▸ mem_singleton_self b)).2)⟩
            refine ⟨hj1O1, hj2O1, hjne', (hspP jt'.u1 jt'.u2).mpr (Or.inl hj12'),
              hIsoKeep jt'.u1 jt'.u2 hj1O1 hj2O1 hjIso1,
              hIsoKeep jt'.u2 jt'.u1 hj2O1 hj1O1 hjIso2,
              hjNotP.elim
                (fun h => Or.inl fun h1 => by
                  rcases (hspP p jt'.u1).mp h1 with h0 | ⟨_, _, _, ⟨_, h2⟩ | ⟨h1', _⟩⟩
                  · exact h h0
                  · exact h1NoT.2 h2
                  · exact h1NoT.1 h1')
                (fun h => Or.inr fun h1 => by
                  rcases (hspP p jt'.u2).mp h1 with h0 | ⟨_, _, _, ⟨_, h2⟩ | ⟨h1', _⟩⟩
                  · exact h h0
                  · exact h2NoT.2 h2
                  · exact h2NoT.1 h1'),
              fun c' hc' => hjs1 c' (mem_of_mem_erase hc'),
              fun c' hc' => hjs2 c' (mem_of_mem_erase hc'),
              hjOld.elim (fun h => Or.inl (hOldKeep jt.u1 jt.u2 hjt1D1 hjt2D1 h))
                (fun h => Or.inr (hOldKeep jt.u2 jt.u1 hjt2D1 hjt1D1 h)),
              fun k hk hkj => by
                have h := hjDisj (k + 1) (by simp; omega) (by omega)
                simpa using h⟩
        have hih := ih (usedDouble := usedDouble) hlenTl hst1 hpnotO1 (Subset.trans sdiff_subset hOsubOrig)
            hDisjPC1 hO1card hCind1 hBipO1 hDegO1 hDegP1 hDegC1
            hDeg1If2X1 (fun w hw => hFinHitC w (hO1sdiff ▸ hw)) hAgreeO1 hCagree1 hCagree01
            hReachBefore1 hRepTl
        have hC1eq' : C0.erase it'.c = C1 := by rw [hcEq]
        dsimp only; rw [hC1eq']
        cases hrec : prescribedReplayInd_fn G p Gp1 O1 C1 tl' with
        | fail i itF =>
          rw [hrec] at hih; dsimp only at hih ⊢
          obtain ⟨hi, hF, hiEq, hiPc, hi1K, hi2K, hine, hi1c, hi2c⟩ := hih
          exact ⟨by simp; omega, by simpa using hF, by simpa using hiEq, hiPc, hi1K, hi2K, hine, hi1c, hi2c⟩
        | ok Gfin instFin Ofin recsTl =>
          rw [hrec] at hih; dsimp only at hih ⊢
          obtain ⟨hdelTl, hrecsLen, hOfinEq, hOfinCard, hBipFin, hDegFinLe, hDegFin2, hCagreeFin, hTraceTl⟩ := hih
          have hOfinEq' : Ofin = O \ schedVerts (it' :: tl') := hOfinEq.trans hO1sdiff
          have hDelRec' : DelRecValid ∅ ∅ 2
              { T := {it'.u1, it'.u2}, c := it'.c, Gbefore := Gp0, Gafter := Gp1,
                Dbefore := insert p O, Cbefore := C0, decBefore := instP0 } := by
            rw [hcEq]; exact hDelRec
          refine ⟨delChain_append ⟨hDelRec', rfl, hSdiffIns, by rw [hcEq], ⟨rfl, rfl, rfl⟩⟩ hdelTl,
            by simp [hrecsLen], hOfinEq', by simp only [List.length_cons]; omega, hBipFin,
            fun x hx => (hDegFinLe x hx).trans (hDegO1LeOrig x (sdiff_subset (hOfinEq ▸ hx))),
            hDegFin2, hCagreeFin, fun t ht hpt0 htNoSched hptFin => ?_⟩
          have htNo1 : ¬ Gp0.Adj it'.u1 t := fun h => htNoSched it'.u1 (by simp [schedVerts]) h.symm
          have htNo2 : ¬ Gp0.Adj it'.u2 t := fun h => htNoSched it'.u2 (by simp [schedVerts]) h.symm
          have htSame : ∀ z, Gp1.Adj t z ↔ Gp0.Adj t z := fun z => by
            rw [hspP t z]; simp [htNo1, htNo2]
          have hpt1 : ¬ Gp1.Adj p t := fun h => hpt0 ((htSame p).mp h.symm).symm
          have htNoTl : ∀ u ∈ schedVerts tl', ¬ Gp1.Adj t u := fun u hu htu =>
            htNoSched u (by simp only [schedVerts, List.foldr_cons, mem_insert]; exact Or.inr (Or.inr hu)) ((htSame u).mp htu)
          obtain ⟨i, hi, hiEq, hi1K, hi2K, hict⟩ := hTraceTl t ht hpt1 htNoTl hptFin
          exact ⟨i + 1, by simp; omega, by simpa using hiEq, hi1K, hi2K, hict⟩

/-! ### 5. `pinScheduled_exit_or_k4`: Section 9.9 pinning for scheduled center `c ∉ sv.C` -/

/-- Local degree bound `2 ≤ deg_X(w) → deg_{B1}(w) ≤ 1` from full accessible contacts in `st1`. -/
lemma degB1_le_one_of_twoX {V B1 : Finset (Fin n)} {A : Finset (Fin r)}
    {c1 : Fin n → Fin r} {S X : Fin r}
    (st1 : PhaseState G V A S 2 s c1 B1) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hXA : X ∈ A) (hAllContacts : ∀ x ∈ B1, ∀ k ∈ A, 1 ≤ degIn G (colorClassOn (V \ B1) c1 k) x)
    {w : Fin n} (hwB1 : w ∈ B1) (h2X : 2 ≤ degIn G (colorClassOn (V \ B1) c1 X) w) :
    degIn G B1 w ≤ 1 := by
  set U1 := V \ B1
  have hdisj : Set.PairwiseDisjoint (↑A) (fun k => nbrsIn G (colorClassOn U1 c1 k) w) := by
    intro k1 _ k2 _ hne
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    exact hne ((mem_filter.mp ((mem_nbrsIn G).mp hz1).1).2.symm.trans (mem_filter.mp ((mem_nbrsIn G).mp hz2).1).2)
  have hsubU1 : A.biUnion (fun k => nbrsIn G (colorClassOn U1 c1 k) w) ⊆ nbrsIn G U1 w := by
    intro z hz; obtain ⟨k, _, hzk⟩ := mem_biUnion.mp hz
    exact (mem_nbrsIn G).mpr ⟨(mem_filter.mp ((mem_nbrsIn G).mp hzk).1).1, ((mem_nbrsIn G).mp hzk).2⟩
  have hsum : ∑ k ∈ A, degIn G (colorClassOn U1 c1 k) w ≤ degIn G U1 w := by
    have h1 := card_le_card hsubU1; rwa [card_biUnion hdisj] at h1
  have hsplit : ∑ k ∈ A, degIn G (colorClassOn U1 c1 k) w =
      degIn G (colorClassOn U1 c1 X) w + ∑ k ∈ A.erase X, degIn G (colorClassOn U1 c1 k) w := by
    rw [← add_sum_erase A _ hXA]
  have hrest : (A.erase X).card ≤ ∑ k ∈ A.erase X, degIn G (colorClassOn U1 c1 k) w := by
    simpa using Finset.sum_le_sum fun k hk => hAllContacts w hwB1 k (mem_of_mem_erase hk)
  have hAcard : A.card + 2 = r := st1.hAb
  have hAer : (A.erase X).card + 1 = A.card := by rw [card_erase_of_mem hXA]; have := card_pos.mpr ⟨X, hXA⟩; omega
  have hsp : degIn G U1 w + degIn G B1 w = degIn G V w := degIn_sdiff G st1.sub w
  have hleR := hd w (st1.sub hwB1)
  omega

/-- Computable Section 9.9 pinning test for a scheduled center `c ∉ sd.C` (`pinScheduled_fn`).
Returns `some ex` on exit, or `none` (certified to mean `(p, it.u1, it.u2, c)` is an original `K_4`). -/
def pinScheduled_fn (s : ℕ) (V O : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (H : Fin r) (c1 : Fin n → Fin r)
    (p c : Fin n) (sched' : List (TwoItem n)) : Option (PhaseExit n r) :=
  match oddCycle_missH_exit_fn G s V O A hB sd H c1 p c with
  | some ex => some ex
  | none =>
    match prescribedReplayInd_fn G p G O (sd.X0 V) sched' with
    | .fail _ it =>
      if G.Adj it.u1 it.u2 then
        if G.Adj p it.u1 then
          if G.Adj p it.u2 then none
          else
            let B' := insert c (O.erase it.u2)
            some (pinMarkLift_fn G V (insert p O) A hB sd H c1 [] (mkBalancedThree_fn B' (balanceTwo G B' s)))
        else
          let B' := insert c (O.erase it.u1)
          some (pinMarkLift_fn G V (insert p O) A hB sd H c1 [] (mkBalancedThree_fn B' (balanceTwo G B' s)))
      else
        let bal : Unit → (Fin n → Fin 2) × Option FixedSchedule.CallTree :=
          fun _ => (balanceTwo G (sd.hs.D.erase it.u1) s, none)
        match soloExchange G V sd.hs.D A hB sd.hs.S sd.hs.X (sd.hs.treeOf sd.hs.X) sd.hs.c it.u1 c bal with
        | some (ex, _) => some ex
        | none => some (.equal c1)
    | .ok Gfin _ Ofin recs =>
      some (pinMarkLift_fn G V (insert p O) A hB sd H c1 recs (mkBalancedThree_fn Ofin (balanceTwo Gfin Ofin sd.q)))

set_option maxHeartbeats 2400000 in
theorem pinScheduled_fn_spec {V O K : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {H : Fin r} {c1 : Fin n → Fin r} {p c : Fin n} {sched' : List (TwoItem n)} {sd : SavedTwoData n r}
    (sv : SavedTwo G V A s) (hval : sd.Valid G V A s) (hSync : SavedTwoSync G sv sd)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hH : H ∈ sv.env.Hs)
    (st1 : PhaseState G V A sv.env.S 2 s c1 (insert p O))
    (hpnotO : p ∉ O) (hbipO : IsBipartiteOn G O)
    (hdegB1 : ∀ x ∈ insert p O, degIn G (insert p O) x ≤ 2)
    (hAllContacts : ∀ x ∈ insert p O, ∀ k ∈ A, 1 ≤ degIn G (colorClassOn (V \ insert p O) c1 k) x)
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn (V \ insert p O) c1 k = colorClassOn (V \ sv.env.D) sv.env.c k)
    (hMovKeep : movable G (V \ sv.env.D) sv.env.c A H ⊆ colorClassOn (V \ insert p O) c1 H)
    (hKsub : K ⊆ O)
    (hKconn : ∀ x ∈ K, ∀ y ∈ K, ReachIn G K x y)
    (hQdeg : ∀ x ∈ insert p K, degIn G (insert p K) x = 2 ∧ degIn G (insert p O) x = 2)
    (hQclosed : ∀ x ∈ insert p K, ∀ y ∈ insert p O, G.Adj x y → y ∈ insert p K)
    (hcX : c ∈ sv.X0) (hcNotC : c ∉ sv.C) (hpUniqueX : ∀ x ∈ sv.X0, G.Adj p x ↔ x = c)
    (hCdegOther : ∀ c' ∈ sv.X0 \ sv.M, c' ≠ c → degIn G (insert p O) c' ≤ 3)
    (hlen : sched'.length = sv.exh.sched.length)
    (hFinHitC : ∀ w ∈ O \ schedVerts sched', ∃ c' ∈ sv.C, G.Adj w c')
    (hRep : IsPrescRep G G G sv.B O sv.X0 p sv.exh.sched sched') :
    match pinScheduled_fn G s V O A hB sd H c1 p c sched' with
    | some ex => ex.Valid G V A s
    | none =>
      ∃ (i : ℕ) (hi : i < sv.exh.sched.length),
        let it := sv.exh.sched[i]
        sched'[i]'(by omega) = it ∧ it.c = c ∧ K = {it.u1, it.u2} ∧
        it.u1 ∈ O ∧ it.u2 ∈ O ∧ it.u1 ≠ it.u2 ∧
        G.Adj p it.u1 ∧ G.Adj p it.u2 ∧ G.Adj it.u1 it.u2 ∧
        G.Adj it.u1 c ∧ G.Adj it.u2 c ∧
        (∀ c' ∈ sv.X0, G.Adj it.u1 c' ↔ c' = c) ∧
        (∀ c' ∈ sv.X0, G.Adj it.u2 c' ↔ c' = c) := by
  have hEq := savedTwoSync_eq G hSync
  have hXneH : sv.env.X ≠ H := fun e => sv.env.hXnotHs (e ▸ hH)
  have hXA : sv.env.X ∈ A := mem_of_mem_erase sv.env.hX
  have hXeq1 : colorClassOn (V \ insert p O) c1 sv.env.X = sv.X0 :=
    hOtherEq sv.env.X (mem_erase.mpr ⟨hXneH, hXA⟩)
  have hDisjPC0 : Disjoint (insert p O) sv.X0 :=
    Finset.disjoint_left.mpr fun x hxB hxX => (mem_sdiff.mp (mem_filter.mp (hXeq1.symm ▸ hxX)).1).2 hxB
  have hOcard : O.card = 2 * s := by
    have h1 := st1.dcard; rw [card_insert_of_notMem hpnotO] at h1; omega
  have hSt0 : TwoState G sv.B sv.X0 sv.M s :=
    twoState_of_phase G sv.env.st hd sv.env.hX (sv.env.hStruct.1 rfl)
  unfold pinScheduled_fn
  have hodd := oddCycle_missH_exit_fn_spec G (hB := hB) sv hval hSync hd hH st1 hpnotO hbipO hdegB1 hOtherEq hMovKeep hcX hpUniqueX
  cases hoddRes : oddCycle_missH_exit_fn G s V O A hB sd H c1 p c with
  | some ex => rw [hoddRes] at hodd; exact hodd
  | none =>
    rw [hoddRes] at hodd; dsimp only at hodd ⊢
    obtain ⟨_, hcDegB1⟩ := hodd
    have hcNotM : c ∉ sv.M := fun hm => hcNotC (sv.exh.hst.hMC hm)
    have hDegC : ∀ c' ∈ sv.X0 \ sv.M, degIn G (insert p O) c' ≤ 3 := fun c' hc' => by
      by_cases hcc' : c' = c
      · exact hcc' ▸ hcDegB1 hcNotM
      · exact hCdegOther c' hc' hcc'
    have hDeg1If2X : ∀ w ∈ O, (∃ c1' ∈ sv.X0, ∃ c2' ∈ sv.X0, c1' ≠ c2' ∧ G.Adj w c1' ∧ G.Adj w c2') →
        false = false → degIn G (insert p O) w ≤ 1 := by
      intro w hw ⟨c1', hc1', c2', hc2', hne12, h1, h2⟩ _
      have h2X : 2 ≤ degIn G (colorClassOn (V \ insert p O) c1 sv.env.X) w := by
        rw [hXeq1]
        have hpair : ({c1', c2'} : Finset (Fin n)) ⊆ nbrsIn G sv.X0 w :=
          insert_subset ((mem_nbrsIn G).mpr ⟨hc1', h1⟩) (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hc2', h2⟩))
        have := card_le_card hpair; rwa [card_pair hne12] at this
      exact degB1_le_one_of_twoX G st1 hd hXA hAllContacts (mem_insert_of_mem hw) h2X
    have hDegP : degIn G O p ≤ if false = true then 1 else 2 := by
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (degIn_mono G (subset_insert p O) p).trans (hdegB1 p (mem_insert_self p O))
    have hpri := prescribedReplayInd_fn_spec G (usedDouble := false) sv.exh.hchain hlen hSt0 hpnotO Subset.rfl
        hDisjPC0 hOcard hSt0.hCind hbipO (fun x hx => hdegB1 x (mem_insert_of_mem hx))
        hDegP hDegC hDeg1If2X hFinHitC (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
        (fun _ _ _ _ => Iff.rfl) hQclosed (fun _ x hx y hy hxy => ReachIn.step (ReachIn.refl hx) hy hxy) hRep
    have hX0sd : sd.X0 V = colorClassOn (V \ sv.env.D) sv.env.c sv.env.X := hEq.2.2.1.symm
    rw [hX0sd]
    cases hpriRes : prescribedReplayInd_fn G p G O (colorClassOn (V \ sv.env.D) sv.env.c sv.env.X) sched' with
    | fail i itF =>
      rw [hpriRes] at hpri; dsimp only at hpri ⊢
      obtain ⟨hi, hitFeq, hiEq, hipc, hi1K, hi2K, hine, hi1c, hi2c⟩ := hpri
      subst itF
      set it := sv.exh.sched[i]
      have hItem := twoChain_item_adj_center G sv.exh.hchain hSt0.hDC (fun _ _ _ _ => Iff.rfl) it (List.getElem_mem hi)
      have hicEq : it.c = c := (hpUniqueX it.c hItem.1).mp hipc
      have hi1O : it.u1 ∈ O := hKsub hi1K
      have hi2O : it.u2 ∈ O := hKsub hi2K
      -- Both `it.u1, it.u2` have `degIn G (insert p O) = 2`, hence are solo at `c` in `sv.X0`!
      have hSoloOfK : ∀ u ∈ K, G.Adj u c → ∀ c' ∈ sv.X0, G.Adj u c' ↔ c' = c := by
        intro u huK huc c' hc'
        constructor
        · intro huc'
          by_contra hneC
          have h2X : 2 ≤ degIn G (colorClassOn (V \ insert p O) c1 sv.env.X) u := by
            rw [hXeq1]
            have hpair : ({c, c'} : Finset (Fin n)) ⊆ nbrsIn G sv.X0 u :=
              insert_subset ((mem_nbrsIn G).mpr ⟨hcX, huc⟩) (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hc', huc'⟩))
            have := card_le_card hpair; rwa [card_pair (Ne.symm hneC)] at this
          have h1 := degB1_le_one_of_twoX G st1 hd hXA hAllContacts (mem_insert_of_mem (hKsub huK)) h2X
          have h2 := (hQdeg u (mem_insert_of_mem huK)).2; omega
        · rintro rfl; exact huc
      have hs1Orig : ∀ c' ∈ sv.X0, G.Adj it.u1 c' ↔ c' = c := hSoloOfK it.u1 hi1K (hicEq ▸ hi1c)
      have hs2Orig : ∀ c' ∈ sv.X0, G.Adj it.u2 c' ↔ c' = c := hSoloOfK it.u2 hi2K (hicEq ▸ hi2c)
      -- TEST 1: `G.Adj it.u1 it.u2` via `soloExchange` in `sv.env.st`!
      by_cases h12orig : G.Adj it.u1 it.u2
      · -- TEST 2: `G.Adj p it.u1` and `G.Adj p it.u2` via `pinMarkLift` (`recs = []`)!
        have hcDeg3 : degIn G (insert p O) c ≤ 3 := hcDegB1 hcNotM
        have hcNbrs : nbrsIn G (insert p O) c = {p, it.u1, it.u2} := by
          have hsub : ({p, it.u1, it.u2} : Finset (Fin n)) ⊆ nbrsIn G (insert p O) c :=
            insert_subset ((mem_nbrsIn G).mpr ⟨mem_insert_self p O, ((hpUniqueX c hcX).mpr rfl).symm⟩)
              (insert_subset ((mem_nbrsIn G).mpr ⟨mem_insert_of_mem hi1O, (hicEq ▸ hi1c).symm⟩)
                (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨mem_insert_of_mem hi2O, (hicEq ▸ hi2c).symm⟩)))
          have hp1 : p ≠ it.u1 := fun e => hpnotO (e ▸ hi1O)
          have hp2 : p ≠ it.u2 := fun e => hpnotO (e ▸ hi2O)
          have h3 : ({p, it.u1, it.u2} : Finset (Fin n)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hp1, hp2]), card_pair hine]
          exact (eq_of_subset_of_card_le hsub (by rw [h3]; unfold degIn at hcDeg3; omega)).symm
        -- Symmetric helper: if `¬ G.Adj p u` for `u ∈ {it.u1, it.u2}` (with partner `v`), exit via `pinMarkLift`!
        have hMissPExit : ∀ u v : Fin n, u ∈ O → v ∈ O → u ≠ v → G.Adj u v →
            ({p, u, v} : Finset (Fin n)) = {p, it.u1, it.u2} →
            (∀ c' ∈ sv.X0, G.Adj u c' ↔ c' = c) → ¬ G.Adj p u →
            (pinMarkLift_fn G V (insert p O) A hB sd H c1 []
              (mkBalancedThree_fn (insert c (O.erase u)) (balanceTwo G (insert c (O.erase u)) s))).Valid G V A s := by
          intro u v huO hvO huvNe huv hSetEq huSolo hpuNot
          refine pinMarkLift_fn_spec G (hB := hB) sv hval hSync hH st1 hOtherEq (Gfin := G) (Dfin := insert p O)
            (Cfin := sv.X0) (recs := []) (q := s) ⟨rfl, rfl, rfl⟩ (by simp)
            (fun m hm => (mem_filter.mp hm).1) fun m hmM => ?_
          have hmcNe : m ≠ c := fun e => hcNotM (e ▸ hmM)
          set B' := insert c (O.erase u)
          set I := insert p (insert u ((sv.X0.erase m).erase c))
          have hcNotO : c ∉ O := fun h => Finset.disjoint_left.mp hDisjPC0 (mem_insert_of_mem h) hcX
          have hB'card : B'.card = 2 * s := by
            rw [card_insert_of_notMem (fun h => hcNotO (mem_of_mem_erase h)), card_erase_of_mem huO, hOcard]
            have h1 : 1 ≤ O.card := card_pos.mpr ⟨u, huO⟩; omega
          have hIcard : I.card = s := by
            have hmX0 : m ∈ sv.X0 := (mem_filter.mp hmM).1
            have hcInEm : c ∈ sv.X0.erase m := mem_erase.mpr ⟨hmcNe.symm, hcX⟩
            have huNotXe : u ∉ (sv.X0.erase m).erase c := fun h =>
              Finset.disjoint_left.mp hDisjPC0 (mem_insert_of_mem huO) (mem_of_mem_erase (mem_of_mem_erase h))
            have hpNotRest : p ∉ insert u ((sv.X0.erase m).erase c) := fun h => by
              rcases mem_insert.mp h with rfl | h2
              · exact hpnotO huO
              · exact Finset.disjoint_left.mp hDisjPC0 (mem_insert_self p O) (mem_of_mem_erase (mem_of_mem_erase h2))
            rw [card_insert_of_notMem hpNotRest, card_insert_of_notMem huNotXe,
              card_erase_of_mem hcInEm, card_erase_of_mem hmX0]
            have hXcard : sv.X0.card = s := sv.env.st.full sv.env.X sv.env.hX
            have h2le : 2 ≤ sv.X0.card := by
              have hpair : ({m, c} : Finset (Fin n)) ⊆ sv.X0 := insert_subset hmX0 (singleton_subset_iff.mpr hcX)
              have := card_le_card hpair; rwa [card_pair hmcNe] at this
            omega
          have hcDegOE : degIn G (O.erase u) c ≤ 1 := by
            have hsub : nbrsIn G (O.erase u) c ⊆ {v} := fun z hz => by
              obtain ⟨hzE, hcz⟩ := (mem_nbrsIn G).mp hz
              have hmem : z ∈ ({p, u, v} : Finset (Fin n)) := by
                rw [hSetEq, ← hcNbrs]; exact (mem_nbrsIn G).mpr ⟨mem_insert_of_mem (mem_of_mem_erase hzE), hcz⟩
              rcases mem_insert.mp hmem with rfl | h2
              · exact (hpnotO (mem_of_mem_erase hzE)).elim
              · rcases mem_insert.mp h2 with rfl | h3
                · exact ((mem_erase.mp hzE).1 rfl).elim
                · exact h3
            have := card_le_card hsub; simpa [degIn] using this
          have hB'bip : IsBipartiteOn G B' :=
            isBipartiteOn_insert_le_one G (isBipartiteOn_subset G (erase_subset u O) hbipO) hcDegOE
          have hB'deg : ∀ x ∈ B', degIn G B' x ≤ 2 := fun x hx => by
            rcases mem_insert.mp hx with hxc | hxE
            · rw [hxc]
              have hEq : degIn G B' c = degIn G (O.erase u) c := by
                unfold degIn; congr 1; ext z; simp only [B', mem_nbrsIn, mem_insert]
                constructor; rintro ⟨rfl | h1, h2⟩; exact (G.loopless.irrefl _ h2).elim; exact ⟨h1, h2⟩
                rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
              omega
            · by_cases hxv : x = v
              · subst x
                have hsp : degIn G (O.erase u) v + degIn G ({u} : Finset (Fin n)) v = degIn G O v := by
                  have hEr : O.erase u = O \ {u} := by ext z; simp [mem_erase, mem_sdiff, and_comm]
                  rw [hEr]; exact degIn_sdiff G (singleton_subset_iff.mpr huO) v
                have h1 : 1 ≤ degIn G ({u} : Finset (Fin n)) v :=
                  card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨mem_singleton_self u, huv.symm⟩⟩
                have h2 : degIn G O v ≤ 2 := (degIn_mono G (subset_insert p O) v).trans (hdegB1 v (mem_insert_of_mem hvO))
                have hsub : nbrsIn G B' v ⊆ insert c (nbrsIn G (O.erase u) v) := fun z hz => by
                  obtain ⟨hzB, hvz⟩ := (mem_nbrsIn G).mp hz
                  rcases mem_insert.mp hzB with hzc | hzE
                  · rw [hzc]; exact mem_insert_self c _
                  · exact mem_insert_of_mem ((mem_nbrsIn G).mpr ⟨hzE, hvz⟩)
                have h3 := (card_le_card hsub).trans (card_insert_le c _)
                unfold degIn at h3 hsp h1 h2 ⊢; omega
              · have hxcNot : ¬ G.Adj x c := fun hxc => by
                  have hmem : x ∈ ({p, u, v} : Finset (Fin n)) := by
                    rw [hSetEq, ← hcNbrs]; exact (mem_nbrsIn G).mpr ⟨mem_insert_of_mem (mem_of_mem_erase hxE), hxc.symm⟩
                  rcases mem_insert.mp hmem with rfl | h2
                  · exact hpnotO (mem_of_mem_erase hxE)
                  · rcases mem_insert.mp h2 with rfl | h3
                    · exact (mem_erase.mp hxE).1 rfl
                    · exact hxv (mem_singleton.mp h3)
                have hsub : nbrsIn G B' x ⊆ nbrsIn G (insert p O) x := fun z hz => by
                  obtain ⟨hzB, hxz⟩ := (mem_nbrsIn G).mp hz
                  rcases mem_insert.mp hzB with rfl | hzE
                  · exact (hxcNot hxz).elim
                  · exact (mem_nbrsIn G).mpr ⟨mem_insert_of_mem (mem_of_mem_erase hzE), hxz⟩
                exact (card_le_card hsub).trans (hdegB1 x (mem_insert_of_mem (mem_of_mem_erase hxE)))
          have hDisjBI : Disjoint B' I := Finset.disjoint_left.mpr fun x hxB hxI => by
            rcases mem_insert.mp hxB with rfl | hxE
            · rcases mem_insert.mp hxI with h1 | h2
              · exact Finset.disjoint_left.mp hDisjPC0 (mem_insert_self p O) (h1 ▸ hcX)
              · rcases mem_insert.mp h2 with h3 | h4
                · exact Finset.disjoint_left.mp hDisjPC0 (mem_insert_of_mem huO) (h3 ▸ hcX)
                · exact (mem_erase.mp h4).1 rfl
            · rcases mem_insert.mp hxI with rfl | h2
              · exact hpnotO (mem_of_mem_erase hxE)
              · rcases mem_insert.mp h2 with rfl | h4
                · exact (mem_erase.mp hxE).1 rfl
                · exact Finset.disjoint_left.mp hDisjPC0 (mem_insert_of_mem (mem_of_mem_erase hxE)) (mem_of_mem_erase (mem_of_mem_erase h4))
          have hIind : IsIndep G I := fun x hx y hy hxy => by
            rcases mem_insert.mp hx with rfl | hx1 <;> rcases mem_insert.mp hy with rfl | hy1
            · exact G.loopless.irrefl _ hxy
            · rcases mem_insert.mp hy1 with rfl | hy2
              · exact hpuNot hxy
              · exact (mem_erase.mp hy2).1 ((hpUniqueX y (mem_of_mem_erase (mem_of_mem_erase hy2))).mp hxy)
            · rcases mem_insert.mp hx1 with rfl | hx2
              · exact hpuNot hxy.symm
              · exact (mem_erase.mp hx2).1 ((hpUniqueX x (mem_of_mem_erase (mem_of_mem_erase hx2))).mp hxy.symm)
            · rcases mem_insert.mp hx1 with rfl | hx2 <;> rcases mem_insert.mp hy1 with rfl | hy2
              · exact G.loopless.irrefl _ hxy
              · exact (mem_erase.mp hy2).1 ((huSolo y (mem_of_mem_erase (mem_of_mem_erase hy2))).mp hxy)
              · exact (mem_erase.mp hx2).1 ((huSolo x (mem_of_mem_erase (mem_of_mem_erase hx2))).mp hxy.symm)
              · exact hSt0.hCind x (mem_of_mem_erase (mem_of_mem_erase hx2)) y (mem_of_mem_erase (mem_of_mem_erase hy2)) hxy
          have hUnion : B' ∪ I = insert p O ∪ sv.X0.erase m := by
            ext x; simp only [B', I, mem_union, mem_insert, mem_erase]
            by_cases hxc : x = c
            · subst x; simp [hmcNe.symm, hcX]
            · by_cases hxp : x = p
              · subst x; simp
              · by_cases hxu : x = u
                · subst x; simp [huO]
                · simp [hxc, hxp, hxu]
          rw [← hUnion]
          exact mkBalancedThree_fn_spec hDisjBI hB'card hIcard (balanceTwo_spec G hB'card hB'bip hB'deg) hIind
        rw [ite_eq_left h12orig]
        by_cases hp1 : G.Adj p it.u1
        · rw [ite_eq_left hp1]
          by_cases hp2 : G.Adj p it.u2
          · rw [ite_eq_left hp2]; dsimp only
            -- ALL 6 EDGES OF `K_4` HOLD! Prove `K = {it.u1, it.u2}`!
            have hKeq : K = {it.u1, it.u2} := by
              have hsub : ({it.u1, it.u2} : Finset (Fin n)) ⊆ K := insert_subset hi1K (singleton_subset_iff.mpr hi2K)
              have hTriClosed : ∀ x ∈ ({it.u1, it.u2} : Finset (Fin n)), ∀ y ∈ K, G.Adj x y → y ∈ ({it.u1, it.u2} : Finset (Fin n)) := by
                intro x hx y hy hxy
                have h2deg := (hQdeg x (mem_insert_of_mem (hsub hx))).1
                rcases mem_insert.mp hx with hxu | hx2
                · rw [hxu] at h2deg hxy
                  have hpair : ({p, it.u2} : Finset (Fin n)) ⊆ nbrsIn G (insert p K) it.u1 :=
                    insert_subset ((mem_nbrsIn G).mpr ⟨mem_insert_self p K, hp1.symm⟩)
                      (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨mem_insert_of_mem hi2K, h12orig⟩))
                  have hpne2 : p ≠ it.u2 := fun e => hpnotO (e ▸ hi2O)
                  have heq := (eq_of_subset_of_card_le hpair (by rw [card_pair hpne2]; unfold degIn at h2deg; omega)).symm
                  have hyMem : y ∈ ({p, it.u2} : Finset (Fin n)) := heq ▸ (mem_nbrsIn G).mpr ⟨mem_insert_of_mem hy, hxy⟩
                  rcases mem_insert.mp hyMem with hyp | hy2
                  · exact (hpnotO (hyp ▸ hKsub hy)).elim
                  · exact mem_insert_of_mem hy2
                · have hxu := mem_singleton.mp hx2; rw [hxu] at h2deg hxy
                  have hpair : ({p, it.u1} : Finset (Fin n)) ⊆ nbrsIn G (insert p K) it.u2 :=
                    insert_subset ((mem_nbrsIn G).mpr ⟨mem_insert_self p K, hp2.symm⟩)
                      (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨mem_insert_of_mem hi1K, h12orig.symm⟩))
                  have hpne1 : p ≠ it.u1 := fun e => hpnotO (e ▸ hi1O)
                  have heq := (eq_of_subset_of_card_le hpair (by rw [card_pair hpne1]; unfold degIn at h2deg; omega)).symm
                  have hyMem : y ∈ ({p, it.u1} : Finset (Fin n)) := heq ▸ (mem_nbrsIn G).mpr ⟨mem_insert_of_mem hy, hxy⟩
                  rcases mem_insert.mp hyMem with hyp | hy1
                  · exact (hpnotO (hyp ▸ hKsub hy)).elim
                  · exact (mem_singleton.mp hy1) ▸ mem_insert_self _ _
              refine Subset.antisymm (fun x hxK => ?_) hsub
              have hr := hKconn it.u1 hi1K x hxK
              clear hxK
              induction hr with
              | refl _ => exact mem_insert_self _ _
              | step _ hmem hadj ihR => exact hTriClosed _ ihR _ hmem hadj
            exact ⟨i, hi, hiEq, hicEq, hKeq, hi1O, hi2O, hine, hp1, hp2, h12orig,
              hicEq ▸ hi1c, hicEq ▸ hi2c, hs1Orig, hs2Orig⟩
          · rw [ite_eq_right hp2]; dsimp only
            exact hMissPExit it.u2 it.u1 hi2O hi1O hine.symm h12orig.symm
              (by ext z; simp only [mem_insert, mem_singleton]; tauto) hs2Orig hp2
        · rw [ite_eq_right hp1]; dsimp only
          exact hMissPExit it.u1 it.u2 hi1O hi2O hine h12orig rfl hs1Orig hp1
      · rw [ite_eq_right h12orig]
        -- `¬ G.Adj it.u1 it.u2`: apply `soloExchange` in `sv.env.st` with `bal := balanceTwo`!
        obtain ⟨hS, hc, hD, hX, _, _, _, _, _, _, _⟩ := hSync
        obtain ⟨htX, hXleaf⟩ := hval.1.2.2 sd.hs.X (mem_insert_self _ _)
        rw [← hS, ← hc, ← hD] at htX
        have hXleaf' : sv.env.X ∉ internal A sv.env.S (sd.hs.treeOf sd.hs.X) := by rw [hS, hX]; exact hXleaf
        have hsolo1 : nbrsIn G sv.X0 it.u1 = {c} := by
          ext z; simp only [mem_nbrsIn, mem_singleton]
          exact ⟨fun ⟨hz, hadj⟩ => (hs1Orig z hz).mp hadj, fun h => h ▸ ⟨hcX, (hs1Orig c hcX).mpr rfl⟩⟩
        have hsolo2 : nbrsIn G sv.X0 it.u2 = {c} := by
          ext z; simp only [mem_nbrsIn, mem_singleton]
          exact ⟨fun ⟨hz, hadj⟩ => (hs2Orig z hz).mp hadj, fun h => h ▸ ⟨hcX, (hs2Orig c hcX).mpr rfl⟩⟩
        have hItem1D : it.u1 ∈ sv.env.D := hItem.2.1
        have hBerc : (sv.env.D.erase it.u1).card = 2 * s := by
          rw [card_erase_of_mem hItem1D, sv.env.st.dcard]; omega
        have hbal : IsEqualOn G (sv.env.D.erase it.u1) 2 (balanceTwo G (sv.env.D.erase it.u1) s) :=
          balanceTwo_spec G hBerc (isBipartiteOn_subset G (erase_subset _ _) (sv.env.hStruct.1 rfl))
            (fun x hx => (degIn_mono G (erase_subset _ _) x).trans (hSt0.hDdeg x (mem_of_mem_erase hx)))
        let bal : Unit → (Fin n → Fin 2) × Option FixedSchedule.CallTree :=
          fun _ => (balanceTwo G (sv.env.D.erase it.u1) s, none)
        set tX := sd.hs.treeOf sd.hs.X
        have hspec := soloExchange_spec G (hB := hB) (bal := bal) sv.env.st hd (Or.inr ⟨sv.env.hX, htX, hXleaf'⟩)
          hItem1D hcX hsolo1 ⟨hbal, oracleTreeOk_none 2 sv.env.D.card s⟩
        rw [← hD, ← hS, ← hc]
        have hXArg : sd.hs.X = sv.env.X := hX.symm
        cases hres : soloExchange G V sv.env.D A hB sv.env.S sd.hs.X tX sv.env.c it.u1 c bal with
        | some p' =>
          dsimp only; rw [hXArg] at hres
          exact (hspec.1 p'.1 p'.2 hres).1
        | none =>
          rw [hXArg] at hres
          have h12 := (hspec.2 hres).2.1 it.u2 (mem_erase.mpr ⟨hine.symm, hItem.2.2.1⟩) hsolo2
          exact (h12orig h12).elim
    | ok Gfin instFin Ofin recs =>
      rw [hpriRes] at hpri; dsimp only at hpri ⊢
      let : DecidableRel Gfin.Adj := instFin
      obtain ⟨hdel, hrecsLen, hOfinEq, hOfinCardSum, hBipFin, _, hDegFin2, hCagreeFin, _⟩ := hpri
      have hOfinCard : Ofin.card = 2 * sv.q := by
        have h1 : sv.q + sv.exh.sched.length = s := sv.exh.hq; omega
      have hpnotOfin : p ∉ Ofin := fun h => hpnotO (sdiff_subset (hOfinEq ▸ h))
      rw [← hEq.2.2.2.2.2.2.1]
      refine pinMarkLift_fn_spec G (hB := hB) sv hval hSync hH st1 hOtherEq hdel (by rw [hrecsLen]; exact sv.exh.hq)
        sv.exh.hst.hMC fun m hmM => ?_
      set I := insert p (sv.C.erase m)
      have hDisjOI : Disjoint Ofin I := Finset.disjoint_left.mpr fun x hxO hxI => by
        rcases mem_insert.mp hxI with rfl | hxC
        · exact hpnotOfin hxO
        · exact Finset.disjoint_left.mp hDisjPC0 (mem_insert_of_mem (sdiff_subset (hOfinEq ▸ hxO)))
            (sv.exh.hCsub (mem_of_mem_erase hxC))
      have hIcard : I.card = sv.q := by
        have hpNotC : p ∉ sv.C.erase m := fun h =>
          Finset.disjoint_left.mp hDisjPC0 (mem_insert_self p O) (sv.exh.hCsub (mem_of_mem_erase h))
        have hmC : m ∈ sv.C := sv.exh.hst.hMC hmM
        have hCcard : sv.C.card = sv.q := sv.exh.hst.hCcard
        have hpos : 1 ≤ sv.C.card := card_pos.mpr ⟨m, hmC⟩
        rw [card_insert_of_notMem hpNotC, card_erase_of_mem hmC]; omega
      have hOfinDeg : ∀ x ∈ Ofin, degIn Gfin Ofin x ≤ 2 := fun x hx =>
        (degIn_mono Gfin (subset_insert p Ofin) x).trans (hDegFin2 x hx)
      have hIind : IsIndep Gfin I := fun x hx y hy hxy => by
        rcases mem_insert.mp hx with hxp | hxC <;> rcases mem_insert.mp hy with hyp | hyC
        · exact Gfin.loopless.irrefl _ (hxp ▸ hyp ▸ hxy)
        · rw [hxp] at hxy
          have hyC' := mem_of_mem_erase hyC
          have hpyG := (hCagreeFin p (mem_insert_self p Ofin) y hyC').mp hxy
          exact hcNotC (((hpUniqueX y (sv.exh.hCsub hyC')).mp hpyG) ▸ hyC')
        · rw [hyp] at hxy
          have hxC' := mem_of_mem_erase hxC
          have hpxG := (hCagreeFin p (mem_insert_self p Ofin) x hxC').mp hxy.symm
          exact hcNotC (((hpUniqueX x (sv.exh.hCsub hxC')).mp hpxG) ▸ hxC')
        · have hxC' := mem_of_mem_erase hxC; have hyC' := mem_of_mem_erase hyC
          have hCfinInd : ∀ x' ∈ sv.C, ∀ y' ∈ sv.C, ¬ Gfin.Adj x' y' := by
            have hIndStep : ∀ (rs : List (DelRec n)) {Ga Gb : SimpleGraph (Fin n)} {Da Db Ca Cb : Finset (Fin n)},
                DelChainValid ∅ ∅ 2 Ga Gb Da Db Ca Cb rs → IsIndep Ga Ca → IsIndep Gb Cb := by
              intro rs; induction rs with
              | nil => intro Ga Gb Da Db Ca Cb ⟨rfl, _, rfl⟩ h; exact h
              | cons dr tl ih' =>
                intro Ga Gb Da Db Ca Cb ⟨hrec, rfl, rfl, rfl, htl⟩ hInd0 x' hx' y' hy' hxy'
                have hcb := ih' htl hInd0
                have h1 := (hrec.2.2.2.2.2.2.2.2.2.2.2.1 x' (by simp [hx']) y' hy').mp hxy'
                exact hcb x' (mem_of_mem_erase hx') y' (mem_of_mem_erase hy') h1
            exact hIndStep recs hdel hSt0.hCind
          exact hCfinInd x hxC' y hyC' hxy
      have hUnion : Ofin ∪ I = insert p Ofin ∪ sv.exh.Ccur.erase m := by
        ext x; simp only [I, mem_union, mem_insert]; tauto
      rw [← hUnion]
      exact mkBalancedThree_fn_spec hDisjOI hOfinCard hIcard (balanceTwo_spec Gfin hOfinCard hBipFin hOfinDeg) hIind

/-! ### 6. Lemma 9.11 (`lem:pay`) Pinning for Surviving Center `c = sv.cT G t ∈ sv.U` -/

/-- Computable Lemma 9.11 (`d_X(t) = 1`) pinning test (`pinSurviving_deg1_fn`). -/
def pinSurviving_deg1_fn (s : ℕ) (V O : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (H : Fin r) (c1 : Fin n → Fin r) (p t : Fin n) : Option (PhaseExit n r) :=
  if G.Adj p t then none
  else
    let c := sd.cT G t
    match oddCycle_missH_exit_fn G s V O A hB sd H c1 p c with
    | some ex => some ex
    | none =>
      let B' := insert c (O.erase t)
      some (pinMarkLift_fn G V (insert p O) A hB sd H c1 [] (mkBalancedThree_fn B' (balanceTwo G B' s)))

set_option maxHeartbeats 1800000 in
theorem pinSurviving_deg1_fn_spec {V O : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {H : Fin r} {c1 : Fin n → Fin r} {p t : Fin n} {sd : SavedTwoData n r}
    (sv : SavedTwo G V A s) (hval : sd.Valid G V A s) (hSync : SavedTwoSync G sv sd)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hH : H ∈ sv.env.Hs)
    (st1 : PhaseState G V A sv.env.S 2 s c1 (insert p O))
    (hpnotO : p ∉ O) (hbipO : IsBipartiteOn G O)
    (hdegB1 : ∀ x ∈ insert p O, degIn G (insert p O) x ≤ 2)
    (hAllContacts : ∀ x ∈ insert p O, ∀ k ∈ A, 1 ≤ degIn G (colorClassOn (V \ insert p O) c1 k) x)
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn (V \ insert p O) c1 k = colorClassOn (V \ sv.env.D) sv.env.c k)
    (hMovKeep : movable G (V \ sv.env.D) sv.env.c A H ⊆ colorClassOn (V \ insert p O) c1 H)
    (htT : t ∈ sv.T) (htO : t ∈ O)
    (hpUniqueX : ∀ x ∈ sv.X0, G.Adj p x ↔ x = sv.cT G t)
    (htSoloX : ∀ x ∈ sv.X0, G.Adj t x ↔ x = sv.cT G t)
    (hcNbrsInD : ∀ z ∈ O, G.Adj (sv.cT G t) z → z ∈ sv.D) :
    match pinSurviving_deg1_fn G s V O A hB sd H c1 p t with
    | some ex => ex.Valid G V A s
    | none => G.Adj p t := by
  have hEq := savedTwoSync_eq G hSync
  unfold pinSurviving_deg1_fn
  by_cases hpt : G.Adj p t
  · rw [ite_eq_left hpt]; exact hpt
  · rw [ite_eq_right hpt]
    set c := sv.cT G t
    have hcEq : sd.cT G t = c := congrFun hEq.2.2.2.2.2.2.2.2.2.symm t
    dsimp only; rw [hcEq]
    have hcSpec := sv.cT_spec G htT
    have hcC : c ∈ sv.C := (mem_sdiff.mp hcSpec.1).1
    have hcNotM : c ∉ sv.M := (mem_sdiff.mp hcSpec.1).2
    have hcX : c ∈ sv.X0 := sv.exh.hCsub hcC
    have hXneH : sv.env.X ≠ H := fun e => sv.env.hXnotHs (e ▸ hH)
    have hXA : sv.env.X ∈ A := mem_of_mem_erase sv.env.hX
    have hXeq1 : colorClassOn (V \ insert p O) c1 sv.env.X = sv.X0 :=
      hOtherEq sv.env.X (mem_erase.mpr ⟨hXneH, hXA⟩)
    have hDisjPC0 : Disjoint (insert p O) sv.X0 :=
      Finset.disjoint_left.mpr fun x hxB hxX => (mem_sdiff.mp (mem_filter.mp (hXeq1.symm ▸ hxX)).1).2 hxB
    have hOcard : O.card = 2 * s := by have h1 := st1.dcard; rw [card_insert_of_notMem hpnotO] at h1; omega
    have hSt0 : TwoState G sv.B sv.X0 sv.M s :=
      twoState_of_phase G sv.env.st hd sv.env.hX (sv.env.hStruct.1 rfl)
    have hodd := oddCycle_missH_exit_fn_spec G (hB := hB) sv hval hSync hd hH st1 hpnotO hbipO hdegB1 hOtherEq hMovKeep hcX hpUniqueX
    cases hoddRes : oddCycle_missH_exit_fn G s V O A hB sd H c1 p c with
    | some ex => rw [hoddRes] at hodd; exact hodd
    | none =>
      rw [hoddRes] at hodd; dsimp only at hodd ⊢
      obtain ⟨_, hcDegB1⟩ := hodd
      have hcDeg3 : degIn G (insert p O) c ≤ 3 := hcDegB1 hcNotM
      have htSoloC : ∀ c' ∈ sv.C.erase c, ¬ G.Adj t c' := fun c' hc' htc' =>
        (mem_erase.mp hc').1 (mem_singleton.mp (hcSpec.2.1 ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', htc'⟩))
      have hcDegOE : degIn G (O.erase t) c ≤ 1 := by
        have hpair : ({p, t} : Finset (Fin n)) ⊆ nbrsIn G (insert p O) c :=
          insert_subset ((mem_nbrsIn G).mpr ⟨mem_insert_self p O, ((hpUniqueX c hcX).mpr rfl).symm⟩)
            (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨mem_insert_of_mem htO, hcSpec.2.2.symm⟩))
        have hptNe : p ≠ t := fun e => hpnotO (e ▸ htO)
        have hdisj : Disjoint ({p, t} : Finset (Fin n)) (nbrsIn G (O.erase t) c) :=
          Finset.disjoint_left.mpr fun z hz1 hz2 => by
            have hzE := ((mem_nbrsIn G).mp hz2).1
            rcases mem_insert.mp hz1 with rfl | h2
            · exact hpnotO (mem_of_mem_erase hzE)
            · exact (mem_erase.mp hzE).1 (mem_singleton.mp h2)
        have hsub : ({p, t} : Finset (Fin n)) ∪ nbrsIn G (O.erase t) c ⊆ nbrsIn G (insert p O) c :=
          union_subset hpair fun z hz => (mem_nbrsIn G).mpr ⟨mem_insert_of_mem (mem_of_mem_erase ((mem_nbrsIn G).mp hz).1), ((mem_nbrsIn G).mp hz).2⟩
        have h1 := card_le_card hsub; rw [card_union_of_disjoint hdisj, card_pair hptNe] at h1
        unfold degIn at hcDeg3 ⊢; omega
      refine pinMarkLift_fn_spec G (hB := hB) sv hval hSync hH st1 hOtherEq (Gfin := G) (Dfin := insert p O)
        (Cfin := sv.X0) (recs := []) (q := s) ⟨rfl, rfl, rfl⟩ (by simp)
        (fun m hm => (mem_filter.mp hm).1) fun m hmM => ?_
      have hmcNe : m ≠ c := fun e => hcNotM (e ▸ hmM)
      set B' := insert c (O.erase t)
      set I := insert p (insert t ((sv.X0.erase m).erase c))
      have hcNotO : c ∉ O := fun h => Finset.disjoint_left.mp hDisjPC0 (mem_insert_of_mem h) hcX
      have hB'card : B'.card = 2 * s := by
        rw [card_insert_of_notMem (fun h => hcNotO (mem_of_mem_erase h)), card_erase_of_mem htO, hOcard]
        have := card_pos.mpr ⟨t, htO⟩; omega
      have hIcard : I.card = s := by
        have hmX0 : m ∈ sv.X0 := (mem_filter.mp hmM).1
        have hcInEm : c ∈ sv.X0.erase m := mem_erase.mpr ⟨hmcNe.symm, hcX⟩
        have htNotXe : t ∉ (sv.X0.erase m).erase c := fun h =>
          Finset.disjoint_left.mp hDisjPC0 (mem_insert_of_mem htO) (mem_of_mem_erase (mem_of_mem_erase h))
        have hpNotRest : p ∉ insert t ((sv.X0.erase m).erase c) := fun h => by
          rcases mem_insert.mp h with rfl | h2; exact hpnotO htO
          exact Finset.disjoint_left.mp hDisjPC0 (mem_insert_self p O) (mem_of_mem_erase (mem_of_mem_erase h2))
        rw [card_insert_of_notMem hpNotRest, card_insert_of_notMem htNotXe,
          card_erase_of_mem hcInEm, card_erase_of_mem hmX0]
        have hXcard : sv.X0.card = s := sv.env.st.full sv.env.X sv.env.hX
        have h2le : 2 ≤ sv.X0.card := by
          have := card_le_card (insert_subset hmX0 (singleton_subset_iff.mpr hcX)); rwa [card_pair hmcNe] at this
        omega
      have hB'bip : IsBipartiteOn G B' :=
        isBipartiteOn_insert_le_one G (isBipartiteOn_subset G (erase_subset t O) hbipO) hcDegOE
      have hB'deg : ∀ x ∈ B', degIn G B' x ≤ 2 := fun x hx => by
        rcases mem_insert.mp hx with rfl | hxE
        · have hEq : degIn G B' c = degIn G (O.erase t) c := by
            unfold degIn; congr 1; ext z; simp only [B', mem_nbrsIn, mem_insert]
            constructor; rintro ⟨rfl | h1, h2⟩; exact (G.loopless.irrefl _ h2).elim; exact ⟨h1, h2⟩
            rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
          omega
        · by_cases hxc : G.Adj x c
          · -- `x ∈ O.erase t` is adjacent to `c`, so `x ∈ sv.D` and `x ≠ t` → `x ∈ sv.Y` → `2 ≤ deg_X(x)` → `deg_{B1}(x) ≤ 1`!
            have hxD : x ∈ sv.D := hcNbrsInD x (mem_of_mem_erase hxE) hxc.symm
            have hx2C : 2 ≤ degIn G sv.C x := by
              by_contra hlt; push Not at hlt
              have hxSolo : ∀ c' ∈ sv.C.erase c, ¬ G.Adj x c' := fun c' hc' hxc' => by
                have hpair : ({c, c'} : Finset (Fin n)) ⊆ nbrsIn G sv.C x :=
                  insert_subset ((mem_nbrsIn G).mpr ⟨hcC, hxc⟩) (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', hxc'⟩))
                have := card_le_card hpair; rw [card_pair (mem_erase.mp hc').1.symm] at this; unfold degIn at hlt; omega
              have hboth : ({x, t} : Finset (Fin n)) ⊆ sv.D.filter (fun y => G.Adj y c ∧ ∀ c' ∈ sv.C.erase c, ¬ G.Adj y c') :=
                insert_subset (mem_filter.mpr ⟨hxD, hxc, hxSolo⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp htT).1, hcSpec.2.2, htSoloC⟩))
              have h1 := card_le_card hboth; rw [card_pair (mem_erase.mp hxE).1] at h1
              have h2 : (sv.D.filter (fun y => G.Adj y c ∧ ∀ c' ∈ sv.C.erase c, ¬ G.Adj y c')).card ≤ 1 :=
                sv.exh.hUnmSolos c hcSpec.1
              omega
            have hx2X : 2 ≤ degIn G (colorClassOn (V \ insert p O) c1 sv.env.X) x :=
              hx2C.trans (by rw [hXeq1]; exact degIn_mono G sv.exh.hCsub x)
            have hxDeg1 : degIn G (insert p O) x ≤ 1 :=
              degB1_le_one_of_twoX G st1 hd hXA hAllContacts (mem_insert_of_mem (mem_of_mem_erase hxE)) hx2X
            have hsub : nbrsIn G B' x ⊆ insert c (nbrsIn G (insert p O) x) := fun z hz => by
              obtain ⟨hzB, hxz⟩ := (mem_nbrsIn G).mp hz
              rcases mem_insert.mp hzB with rfl | hzE
              · exact mem_insert_self c _
              · exact mem_insert_of_mem ((mem_nbrsIn G).mpr ⟨mem_insert_of_mem (mem_of_mem_erase hzE), hxz⟩)
            have h1 := (card_le_card hsub).trans (card_insert_le c _); unfold degIn at hxDeg1 ⊢; omega
          · have hsub : nbrsIn G B' x ⊆ nbrsIn G (insert p O) x := fun z hz => by
              obtain ⟨hzB, hxz⟩ := (mem_nbrsIn G).mp hz
              rcases mem_insert.mp hzB with rfl | hzE
              · exact (hxc hxz).elim
              · exact (mem_nbrsIn G).mpr ⟨mem_insert_of_mem (mem_of_mem_erase hzE), hxz⟩
            exact (card_le_card hsub).trans (hdegB1 x (mem_insert_of_mem (mem_of_mem_erase hxE)))
      have hDisjBI : Disjoint B' I := Finset.disjoint_left.mpr fun x hxB hxI => by
        rcases mem_insert.mp hxB with rfl | hxE
        · rcases mem_insert.mp hxI with h1 | h2
          · exact Finset.disjoint_left.mp hDisjPC0 (mem_insert_self p O) (h1 ▸ hcX)
          · rcases mem_insert.mp h2 with h3 | h4
            · exact Finset.disjoint_left.mp hDisjPC0 (mem_insert_of_mem htO) (h3 ▸ hcX)
            · exact (mem_erase.mp h4).1 rfl
        · rcases mem_insert.mp hxI with rfl | h2
          · exact hpnotO (mem_of_mem_erase hxE)
          · rcases mem_insert.mp h2 with rfl | h4
            · exact (mem_erase.mp hxE).1 rfl
            · exact Finset.disjoint_left.mp hDisjPC0 (mem_insert_of_mem (mem_of_mem_erase hxE)) (mem_of_mem_erase (mem_of_mem_erase h4))
      have hIind : IsIndep G I := fun x hx y hy hxy => by
        rcases mem_insert.mp hx with rfl | hx1 <;> rcases mem_insert.mp hy with rfl | hy1
        · exact G.loopless.irrefl _ hxy
        · rcases mem_insert.mp hy1 with rfl | hy2
          · exact hpt hxy
          · exact (mem_erase.mp hy2).1 ((hpUniqueX y (mem_of_mem_erase (mem_of_mem_erase hy2))).mp hxy)
        · rcases mem_insert.mp hx1 with rfl | hx2
          · exact hpt hxy.symm
          · exact (mem_erase.mp hx2).1 ((hpUniqueX x (mem_of_mem_erase (mem_of_mem_erase hx2))).mp hxy.symm)
        · rcases mem_insert.mp hx1 with rfl | hx2 <;> rcases mem_insert.mp hy1 with rfl | hy2
          · exact G.loopless.irrefl _ hxy
          · exact (mem_erase.mp hy2).1 ((htSoloX y (mem_of_mem_erase (mem_of_mem_erase hy2))).mp hxy)
          · exact (mem_erase.mp hx2).1 ((htSoloX x (mem_of_mem_erase (mem_of_mem_erase hx2))).mp hxy.symm)
          · exact hSt0.hCind x (mem_of_mem_erase (mem_of_mem_erase hx2)) y (mem_of_mem_erase (mem_of_mem_erase hy2)) hxy
      have hUnion : B' ∪ I = insert p O ∪ sv.X0.erase m := by
        ext x; simp only [B', I, mem_union, mem_insert, mem_erase]
        by_cases hxc : x = c
        · subst x; simp [hmcNe.symm, hcX]
        · by_cases hxp : x = p
          · subst x; simp
          · by_cases hxt : x = t
            · subst x; simp [htO]
            · simp [hxc, hxp, hxt]
      rw [← hUnion]
      exact mkBalancedThree_fn_spec hDisjBI hB'card hIcard (balanceTwo_spec G hB'card hB'bip hB'deg) hIind

/-- Computable Lemma 9.11 (`d_X(t) ≥ 2` with `N_B(t) ⊆ D`) pinning test (`pinSurviving_deg2_fn`). -/
def pinSurviving_deg2_fn (s : ℕ) (V O : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (H : Fin r) (c1 : Fin n → Fin r)
    (p t : Fin n) (sched' : List (TwoItem n)) : Option (PhaseExit n r) :=
  let c := sd.cT G t
  match oddCycle_missH_exit_fn G s V O A hB sd H c1 p c with
  | some ex => some ex
  | none =>
    match prescribedReplayInd_fn G p G O (sd.X0 V) sched' with
    | .fail _ _ => some (.equal c1)
    | .ok Gfin instFin Ofin recs =>
      letI : DecidableRel Gfin.Adj := instFin
      if Gfin.Adj p t then none
      else
        let B' := insert c (Ofin.erase t)
        some (pinMarkLift_fn G V (insert p O) A hB sd H c1 recs (mkBalancedThree_fn B' (balanceTwo Gfin B' sd.q)))

set_option maxHeartbeats 2400000 in
theorem pinSurviving_deg2_fn_spec {V O K : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {H : Fin r} {c1 : Fin n → Fin r} {p t : Fin n} {sched' : List (TwoItem n)} {sd : SavedTwoData n r}
    (sv : SavedTwo G V A s) (hval : sd.Valid G V A s) (hSync : SavedTwoSync G sv sd)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hH : H ∈ sv.env.Hs)
    (st1 : PhaseState G V A sv.env.S 2 s c1 (insert p O))
    (hpnotO : p ∉ O) (hbipO : IsBipartiteOn G O)
    (hdegB1 : ∀ x ∈ insert p O, degIn G (insert p O) x ≤ 2)
    (hAllContacts : ∀ x ∈ insert p O, ∀ k ∈ A, 1 ≤ degIn G (colorClassOn (V \ insert p O) c1 k) x)
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn (V \ insert p O) c1 k = colorClassOn (V \ sv.env.D) sv.env.c k)
    (hMovKeep : movable G (V \ sv.env.D) sv.env.c A H ⊆ colorClassOn (V \ insert p O) c1 H)
    (hQclosed : ∀ x ∈ insert p K, ∀ y ∈ insert p O, G.Adj x y → y ∈ insert p K)
    (htT : t ∈ sv.T) (htOfin : t ∈ O \ schedVerts sched')
    (hptNot : ¬ G.Adj p t) (htNoSched : ∀ u ∈ schedVerts sched', ¬ G.Adj t u)
    (hpUniqueX : ∀ x ∈ sv.X0, G.Adj p x ↔ x = sv.cT G t)
    (hCdegOther : ∀ c' ∈ sv.X0 \ sv.M, c' ≠ sv.cT G t → degIn G (insert p O) c' ≤ 3)
    (hlen : sched'.length = sv.exh.sched.length)
    (hOfinSubD : O \ schedVerts sched' ⊆ sv.D)
    (hRep : IsPrescRep G G G sv.B O sv.X0 p sv.exh.sched sched') :
    match pinSurviving_deg2_fn G s V O A hB sd H c1 p t sched' with
    | some ex => ex.Valid G V A s
    | none =>
      ∃ (i : ℕ) (hi : i < sv.exh.sched.length),
        sched'[i]'(by omega) = sv.exh.sched[i] ∧
        sv.exh.sched[i].u1 ∈ K ∧ sv.exh.sched[i].u2 ∈ K ∧ G.Adj sv.exh.sched[i].c t := by
  have hEq := savedTwoSync_eq G hSync
  set c := sv.cT G t
  have hcEq : sd.cT G t = c := congrFun hEq.2.2.2.2.2.2.2.2.2.symm t
  have hcSpec := sv.cT_spec G htT
  have hcC : c ∈ sv.C := (mem_sdiff.mp hcSpec.1).1
  have hcNotM : c ∉ sv.M := (mem_sdiff.mp hcSpec.1).2
  have hcX : c ∈ sv.X0 := sv.exh.hCsub hcC
  have hXneH : sv.env.X ≠ H := fun e => sv.env.hXnotHs (e ▸ hH)
  have hXA : sv.env.X ∈ A := mem_of_mem_erase sv.env.hX
  have hXeq1 : colorClassOn (V \ insert p O) c1 sv.env.X = sv.X0 :=
    hOtherEq sv.env.X (mem_erase.mpr ⟨hXneH, hXA⟩)
  have hDisjPC0 : Disjoint (insert p O) sv.X0 :=
    Finset.disjoint_left.mpr fun x hxB hxX => (mem_sdiff.mp (mem_filter.mp (hXeq1.symm ▸ hxX)).1).2 hxB
  have hOcard : O.card = 2 * s := by have h1 := st1.dcard; rw [card_insert_of_notMem hpnotO] at h1; omega
  have hSt0 : TwoState G sv.B sv.X0 sv.M s :=
    twoState_of_phase G sv.env.st hd sv.env.hX (sv.env.hStruct.1 rfl)
  unfold pinSurviving_deg2_fn
  dsimp only; rw [hcEq]
  have hodd := oddCycle_missH_exit_fn_spec G (hB := hB) sv hval hSync hd hH st1 hpnotO hbipO hdegB1 hOtherEq hMovKeep hcX hpUniqueX
  cases hoddRes : oddCycle_missH_exit_fn G s V O A hB sd H c1 p c with
  | some ex => rw [hoddRes] at hodd; exact hodd
  | none =>
    rw [hoddRes] at hodd; dsimp only at hodd ⊢
    obtain ⟨_, hcDegB1⟩ := hodd
    have hcDeg3 : degIn G (insert p O) c ≤ 3 := hcDegB1 hcNotM
    have hDegC : ∀ c' ∈ sv.X0 \ sv.M, degIn G (insert p O) c' ≤ 3 := fun c' hc' => by
      by_cases hcc' : c' = c; exact hcc' ▸ hcDeg3; exact hCdegOther c' hc' hcc'
    have hDeg1If2X : ∀ w ∈ O, (∃ c1' ∈ sv.X0, ∃ c2' ∈ sv.X0, c1' ≠ c2' ∧ G.Adj w c1' ∧ G.Adj w c2') →
        false = false → degIn G (insert p O) w ≤ 1 := by
      intro w hw ⟨c1', hc1', c2', hc2', hne12, h1, h2⟩ _
      have h2X : 2 ≤ degIn G (colorClassOn (V \ insert p O) c1 sv.env.X) w := by
        rw [hXeq1]
        have := card_le_card (insert_subset ((mem_nbrsIn G).mpr ⟨hc1', h1⟩)
          (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hc2', h2⟩)))
        rwa [card_pair hne12] at this
      exact degB1_le_one_of_twoX G st1 hd hXA hAllContacts (mem_insert_of_mem hw) h2X
    have hDegP : degIn G O p ≤ if false = true then 1 else 2 := by
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (degIn_mono G (subset_insert p O) p).trans (hdegB1 p (mem_insert_self p O))
    have hFinHitC : ∀ w ∈ O \ schedVerts sched', ∃ c' ∈ sv.C, G.Adj w c' := fun w hw =>
      sv.exh.hAllHit w (hOfinSubD hw)
    have hpri := prescribedReplayInd_fn_spec G (usedDouble := false) sv.exh.hchain hlen hSt0 hpnotO Subset.rfl
        hDisjPC0 hOcard hSt0.hCind hbipO (fun x hx => hdegB1 x (mem_insert_of_mem hx))
        hDegP hDegC hDeg1If2X hFinHitC (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
        (fun _ _ _ _ => Iff.rfl) hQclosed (fun _ x hx y hy hxy => ReachIn.step (ReachIn.refl hx) hy hxy) hRep
    have hX0sd : sd.X0 V = colorClassOn (V \ sv.env.D) sv.env.c sv.env.X := hEq.2.2.1.symm
    rw [hX0sd]
    cases hpriRes : prescribedReplayInd_fn G p G O (colorClassOn (V \ sv.env.D) sv.env.c sv.env.X) sched' with
    | fail i itF =>
      rw [hpriRes] at hpri; dsimp only at hpri ⊢
      obtain ⟨hi, hitFeq, _, hipc, _, _, _, _, _⟩ := hpri
      subst itF
      exfalso
      have hItem := twoChain_item_adj_center G sv.exh.hchain hSt0.hDC (fun _ _ _ _ => Iff.rfl)
        sv.exh.sched[i] (List.getElem_mem hi)
      have hicEq : sv.exh.sched[i].c = c := (hpUniqueX _ hItem.1).mp hipc
      -- Every center in `sv.exh.sched` is erased from `sv.C`!
      have hCsubCh : ∀ {M' : Finset (Fin n)} {Ga Gb : SimpleGraph (Fin n)} {Da Db Ca Cb : Finset (Fin n)} {sc : List (TwoItem n)},
          TwoChain M' Ga Gb Da Db Ca Cb sc → Cb ⊆ Ca := by
        intro M' Ga Gb Da Db Ca Cb sc hch'
        induction hch' with
        | nil => exact Subset.rfl
        | cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih2 => exact Subset.trans ih2 (erase_subset _ _)
      have hNotInC : ∀ {M' : Finset (Fin n)} {Ga Gb : SimpleGraph (Fin n)} {Da Db Ca Cb : Finset (Fin n)} {sc : List (TwoItem n)},
          TwoChain M' Ga Gb Da Db Ca Cb sc → ∀ it' ∈ sc, it'.c ∉ Cb := by
        intro M' Ga Gb Da Db Ca Cb sc hch'
        induction hch' with
        | nil => intro _ h; simp at h
        | @cons _ _ _ _ _ Ca' Cb' it0 tl0 _ _ _ _ _ _ _ _ _ _ htl0 ih' =>
          intro jt hjt
          rcases List.mem_cons.mp hjt with hjtEq | htl
          · subst jt; exact fun hm => (mem_erase.mp (hCsubCh htl0 hm)).1 rfl
          · exact ih' jt htl
      exact (hNotInC sv.exh.hchain sv.exh.sched[i] (List.getElem_mem hi) (hicEq.symm ▸ hcC)).elim
    | ok Gfin instFin Ofin recs =>
      rw [hpriRes] at hpri; dsimp only at hpri ⊢
      let : DecidableRel Gfin.Adj := instFin
      obtain ⟨hdel, hrecsLen, hOfinEq, hOfinCardSum, hBipFin, hDegFinLe, hDegFin2, hCagreeFin, hTrace⟩ := hpri
      have htFinMem : t ∈ Ofin := hOfinEq.symm ▸ htOfin
      by_cases hptFin : Gfin.Adj p t
      · rw [ite_eq_left hptFin]; exact hTrace t htFinMem hptNot htNoSched hptFin
      · rw [ite_eq_right hptFin]; dsimp only
        have hOfinCard : Ofin.card = 2 * sv.q := by
          have h1 : sv.q + sv.exh.sched.length = s := sv.exh.hq; omega
        have hpnotOfin : p ∉ Ofin := fun h => hpnotO (sdiff_subset (hOfinEq ▸ h))
        have hCfinInd : IsIndep Gfin sv.C := by
          have hIndStep : ∀ (rs : List (DelRec n)) {Ga Gb : SimpleGraph (Fin n)} {Da Db Ca Cb : Finset (Fin n)},
              DelChainValid ∅ ∅ 2 Ga Gb Da Db Ca Cb rs → IsIndep Ga Ca → IsIndep Gb Cb := by
            intro rs; induction rs with
            | nil => intro Ga Gb Da Db Ca Cb ⟨rfl, _, rfl⟩ h; exact h
            | cons dr tl ih' =>
              intro Ga Gb Da Db Ca Cb ⟨hrec, rfl, rfl, rfl, htl⟩ hInd0 x' hx' y' hy' hxy'
              exact ih' htl hInd0 x' (mem_of_mem_erase hx') y' (mem_of_mem_erase hy')
                ((hrec.2.2.2.2.2.2.2.2.2.2.2.1 x' (by simp [hx']) y' hy').mp hxy')
          exact hIndStep recs hdel hSt0.hCind
        have hcDegOfinE : degIn Gfin (Ofin.erase t) c ≤ 1 := by
          have hcDegFin : degIn Gfin (insert p Ofin) c ≤ 3 := by
            have hsub : nbrsIn Gfin (insert p Ofin) c ⊆ nbrsIn G (insert p O) c := fun z hz => by
              obtain ⟨hzD, hcz⟩ := (mem_nbrsIn Gfin).mp hz
              exact (mem_nbrsIn G).mpr ⟨insert_subset_insert p (hOfinEq ▸ sdiff_subset) hzD,
                ((hCagreeFin z hzD c hcC).mp hcz.symm).symm⟩
            exact (card_le_card hsub).trans hcDeg3
          have htSoloC : ∀ c' ∈ sv.C.erase c, ¬ G.Adj t c' := fun c' hc' htc' =>
            (mem_erase.mp hc').1 (mem_singleton.mp (hcSpec.2.1 ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', htc'⟩))
          have hpcFin : Gfin.Adj c p := ((hCagreeFin p (mem_insert_self p Ofin) c hcC).mpr ((hpUniqueX c hcX).mpr rfl)).symm
          have htcFin : Gfin.Adj c t := ((hCagreeFin t (mem_insert_of_mem htFinMem) c hcC).mpr hcSpec.2.2).symm
          have hpair : ({p, t} : Finset (Fin n)) ⊆ nbrsIn Gfin (insert p Ofin) c :=
            insert_subset ((mem_nbrsIn Gfin).mpr ⟨mem_insert_self p Ofin, hpcFin⟩)
              (singleton_subset_iff.mpr ((mem_nbrsIn Gfin).mpr ⟨mem_insert_of_mem htFinMem, htcFin⟩))
          have hptNe : p ≠ t := fun e => hpnotOfin (e ▸ htFinMem)
          have hdisj : Disjoint ({p, t} : Finset (Fin n)) (nbrsIn Gfin (Ofin.erase t) c) :=
            Finset.disjoint_left.mpr fun z hz1 hz2 => by
              have hzE := ((mem_nbrsIn Gfin).mp hz2).1
              rcases mem_insert.mp hz1 with rfl | h2
              · exact hpnotOfin (mem_of_mem_erase hzE)
              · exact (mem_erase.mp hzE).1 (mem_singleton.mp h2)
          have hsub : ({p, t} : Finset (Fin n)) ∪ nbrsIn Gfin (Ofin.erase t) c ⊆ nbrsIn Gfin (insert p Ofin) c :=
            union_subset hpair fun z hz => (mem_nbrsIn Gfin).mpr ⟨mem_insert_of_mem (mem_of_mem_erase ((mem_nbrsIn Gfin).mp hz).1), ((mem_nbrsIn Gfin).mp hz).2⟩
          have h1 := card_le_card hsub; rw [card_union_of_disjoint hdisj, card_pair hptNe] at h1
          unfold degIn at hcDegFin ⊢; omega
        rw [← hEq.2.2.2.2.2.2.1]
        refine pinMarkLift_fn_spec G (hB := hB) sv hval hSync hH st1 hOtherEq hdel (by rw [hrecsLen]; exact sv.exh.hq)
          sv.exh.hst.hMC fun m hmM => ?_
        have hmcNe : m ≠ c := fun e => hcNotM (e ▸ hmM)
        set B' := insert c (Ofin.erase t)
        set I := insert p (insert t ((sv.C.erase m).erase c))
        have hcNotOfin : c ∉ Ofin := fun h => Finset.disjoint_left.mp hDisjPC0 (mem_insert_of_mem (sdiff_subset (hOfinEq ▸ h))) hcX
        have hB'card : B'.card = 2 * sv.q := by
          rw [card_insert_of_notMem (fun h => hcNotOfin (mem_of_mem_erase h)), card_erase_of_mem htFinMem, hOfinCard]
          have := card_pos.mpr ⟨t, htFinMem⟩; omega
        have hIcard : I.card = sv.q := by
          have hmC : m ∈ sv.C := sv.exh.hst.hMC hmM
          have hcInEm : c ∈ sv.C.erase m := mem_erase.mpr ⟨hmcNe.symm, hcC⟩
          have htNotCe : t ∉ (sv.C.erase m).erase c := fun h =>
            Finset.disjoint_left.mp hDisjPC0 (mem_insert_of_mem (sdiff_subset (hOfinEq ▸ htFinMem))) (sv.exh.hCsub (mem_of_mem_erase (mem_of_mem_erase h)))
          have hpNotRest : p ∉ insert t ((sv.C.erase m).erase c) := fun h => by
            rcases mem_insert.mp h with rfl | h2; exact hpnotOfin htFinMem
            exact Finset.disjoint_left.mp hDisjPC0 (mem_insert_self p O) (sv.exh.hCsub (mem_of_mem_erase (mem_of_mem_erase h2)))
          rw [card_insert_of_notMem hpNotRest, card_insert_of_notMem htNotCe,
            card_erase_of_mem hcInEm, card_erase_of_mem hmC]
          have hCcard : sv.C.card = sv.q := sv.exh.hst.hCcard
          have h2le : 2 ≤ sv.C.card := by
            have := card_le_card (insert_subset hmC (singleton_subset_iff.mpr hcC)); rwa [card_pair hmcNe] at this
          omega
        have hB'bip : IsBipartiteOn Gfin B' :=
          isBipartiteOn_insert_le_one Gfin (isBipartiteOn_subset Gfin (erase_subset t Ofin) hBipFin) hcDegOfinE
        have hB'deg : ∀ x ∈ B', degIn Gfin B' x ≤ 2 := fun x hx => by
          rcases mem_insert.mp hx with hxc' | hxE
          · rw [hxc']
            have hEq : degIn Gfin B' c = degIn Gfin (Ofin.erase t) c := by
              unfold degIn; congr 1; ext z; simp only [B', mem_nbrsIn, mem_insert]
              constructor; rintro ⟨rfl | h1, h2⟩; exact (Gfin.loopless.irrefl _ h2).elim; exact ⟨h1, h2⟩
              rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
            omega
          · by_cases hxc : Gfin.Adj x c
            · have hxFin := mem_of_mem_erase hxE
              have hxG : G.Adj x c := (hCagreeFin x (mem_insert_of_mem hxFin) c hcC).mp hxc
              have hxD : x ∈ sv.D := hOfinSubD (hOfinEq ▸ hxFin)
              have hx2C : 2 ≤ degIn G sv.C x := by
                by_contra hlt; push Not at hlt
                have hxSolo : ∀ c' ∈ sv.C.erase c, ¬ G.Adj x c' := fun c' hc' hxc' => by
                  have := card_le_card (insert_subset ((mem_nbrsIn G).mpr ⟨hcC, hxG⟩)
                    (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', hxc'⟩)))
                  rw [card_pair (mem_erase.mp hc').1.symm] at this; unfold degIn at hlt; omega
                have hboth : ({x, t} : Finset (Fin n)) ⊆ sv.D.filter (fun y => G.Adj y c ∧ ∀ c' ∈ sv.C.erase c, ¬ G.Adj y c') :=
                  insert_subset (mem_filter.mpr ⟨hxD, hxG, hxSolo⟩)
                    (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp htT).1, hcSpec.2.2,
                      fun c' hc' htc' => (mem_erase.mp hc').1 (mem_singleton.mp (hcSpec.2.1 ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', htc'⟩))⟩))
                have h1 := card_le_card hboth; rw [card_pair (mem_erase.mp hxE).1] at h1
                have h2 : (sv.D.filter (fun y => G.Adj y c ∧ ∀ c' ∈ sv.C.erase c, ¬ G.Adj y c')).card ≤ 1 :=
                  sv.exh.hUnmSolos c hcSpec.1
                omega
              have hx2X : 2 ≤ degIn G (colorClassOn (V \ insert p O) c1 sv.env.X) x :=
                hx2C.trans (by rw [hXeq1]; exact degIn_mono G sv.exh.hCsub x)
              have hxDeg1 : degIn G (insert p O) x ≤ 1 :=
                degB1_le_one_of_twoX G st1 hd hXA hAllContacts (mem_insert_of_mem (sdiff_subset (hOfinEq ▸ hxFin))) hx2X
              have hxDegFinO1 : degIn Gfin Ofin x ≤ 1 :=
                (hDegFinLe x hxFin).trans ((degIn_mono G (subset_insert p O) x).trans hxDeg1)
              have hsub : nbrsIn Gfin B' x ⊆ insert c (nbrsIn Gfin Ofin x) := fun z hz => by
                obtain ⟨hzB, hxz⟩ := (mem_nbrsIn Gfin).mp hz
                rcases mem_insert.mp hzB with hzc | hzE
                · rw [hzc]; exact mem_insert_self c _
                · exact mem_insert_of_mem ((mem_nbrsIn Gfin).mpr ⟨mem_of_mem_erase hzE, hxz⟩)
              have h1 := (card_le_card hsub).trans (card_insert_le c _); unfold degIn at hxDegFinO1 ⊢; omega
            · have hsub : nbrsIn Gfin B' x ⊆ nbrsIn Gfin (insert p Ofin) x := fun z hz => by
                obtain ⟨hzB, hxz⟩ := (mem_nbrsIn Gfin).mp hz
                rcases mem_insert.mp hzB with rfl | hzE
                · exact (hxc hxz).elim
                · exact (mem_nbrsIn Gfin).mpr ⟨mem_insert_of_mem (mem_of_mem_erase hzE), hxz⟩
              exact (card_le_card hsub).trans (hDegFin2 x (mem_of_mem_erase hxE))
        have hDisjBI : Disjoint B' I := Finset.disjoint_left.mpr fun x hxB hxI => by
          rcases mem_insert.mp hxB with rfl | hxE
          · rcases mem_insert.mp hxI with h1 | h2
            · exact Finset.disjoint_left.mp hDisjPC0 (mem_insert_self p O) (h1 ▸ hcX)
            · rcases mem_insert.mp h2 with h3 | h4
              · exact Finset.disjoint_left.mp hDisjPC0 (mem_insert_of_mem (sdiff_subset (hOfinEq ▸ htFinMem))) (h3 ▸ hcX)
              · exact (mem_erase.mp h4).1 rfl
          · rcases mem_insert.mp hxI with rfl | h2
            · exact hpnotOfin (mem_of_mem_erase hxE)
            · rcases mem_insert.mp h2 with rfl | h4
              · exact (mem_erase.mp hxE).1 rfl
              · exact Finset.disjoint_left.mp hDisjPC0 (mem_insert_of_mem (sdiff_subset (hOfinEq ▸ mem_of_mem_erase hxE)))
                  (sv.exh.hCsub (mem_of_mem_erase (mem_of_mem_erase h4)))
        have hIind : IsIndep Gfin I := fun x hx y hy hxy => by
          rcases mem_insert.mp hx with hxp | hx1 <;> rcases mem_insert.mp hy with hyp | hy1
          · exact Gfin.loopless.irrefl _ (hxp ▸ hyp ▸ hxy)
          · rw [hxp] at hxy
            rcases mem_insert.mp hy1 with hyt | hy2
            · exact hptFin (hyt ▸ hxy)
            · have hyC := mem_of_mem_erase (mem_of_mem_erase hy2)
              exact (mem_erase.mp hy2).1 ((hpUniqueX y (sv.exh.hCsub hyC)).mp ((hCagreeFin p (mem_insert_self p Ofin) y hyC).mp hxy))
          · rw [hyp] at hxy
            rcases mem_insert.mp hx1 with hxt | hx2
            · exact hptFin (hxt ▸ hxy.symm)
            · have hxC := mem_of_mem_erase (mem_of_mem_erase hx2)
              exact (mem_erase.mp hx2).1 ((hpUniqueX x (sv.exh.hCsub hxC)).mp ((hCagreeFin p (mem_insert_self p Ofin) x hxC).mp hxy.symm))
          · rcases mem_insert.mp hx1 with hxt | hx2 <;> rcases mem_insert.mp hy1 with hyt | hy2
            · exact Gfin.loopless.irrefl _ (hxt ▸ hyt ▸ hxy)
            · rw [hxt] at hxy
              have hyC := mem_of_mem_erase (mem_of_mem_erase hy2)
              exact (mem_erase.mp hy2).1 (mem_singleton.mp (hcSpec.2.1 ▸ (mem_nbrsIn G).mpr ⟨hyC, (hCagreeFin t (mem_insert_of_mem htFinMem) y hyC).mp hxy⟩))
            · rw [hyt] at hxy
              have hxC := mem_of_mem_erase (mem_of_mem_erase hx2)
              exact (mem_erase.mp hx2).1 (mem_singleton.mp (hcSpec.2.1 ▸ (mem_nbrsIn G).mpr ⟨hxC, (hCagreeFin t (mem_insert_of_mem htFinMem) x hxC).mp hxy.symm⟩))
            · exact hCfinInd x (mem_of_mem_erase (mem_of_mem_erase hx2)) y (mem_of_mem_erase (mem_of_mem_erase hy2)) hxy
        have hUnion : B' ∪ I = insert p Ofin ∪ sv.exh.Ccur.erase m := by
          ext x; simp only [B', I, SavedTwo.C, mem_union, mem_insert, mem_erase]
          by_cases hxc : x = c
          · subst x; simp [hmcNe.symm, show c ∈ sv.exh.Ccur from hcC]
          · by_cases hxp : x = p
            · subst x; simp
            · by_cases hxt : x = t
              · subst x; simp [htFinMem]
              · simp [hxc, hxp, hxt]
        rw [← hUnion]
        exact mkBalancedThree_fn_spec hDisjBI hB'card hIcard (balanceTwo_spec Gfin hB'card hB'bip hB'deg) hIind

end KKMS.FixedReplayPin
