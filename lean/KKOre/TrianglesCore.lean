module

public import KKOre.LocalCount
public import KKOre.Capacity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Sections 9.1–9.2: First Contact with a Prescribed Pair, Third Solo, Substitution & Triangle Stop

Formalizes Sections 9.1 and 9.2 of `main.tex` (lines 1538–1703):
- Part 1: Properties of `LocalCount.Trace` (`trace_subsets`, `trace_take`, `trace_edge_expand`),
  root survival (`root_not_deleted`), and Section 9.1 earliest prescribed pair meeting a hard cycle
  (`earliest_prescribed_pair_on_cycle`), showing `G.Adj u u'` is original and `{u, u'} ⊆ Q \ {p}`.
- Part 2: Path survival on an extra interchange (`SurvivesXSwap` + automatic constructors),
  `HelperState.center_meets_Hcur_of_deletable_solo`, `HelperState.two_entrants_into_X`,
  and the Section 9.1 Third Solo Lemma (`third_solo_adj`).
- Part 3: Section 9.2 Continuation (`G.Adj p c`: triangle `Q = {p, u, u'}`, substitution `uu' ↦ pu'`,
  `N_in G B₀ u_pick = {u_keep}`, `portEdge = none`) AND Stopping (`¬ G.Adj p c`: extra interchange
  `u ↔ c` at `X`, excluding `|Q| > 3` and proving the exact eq. (11) triangle-stop loss inequality
  for `|Q| = 3`).
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate
open KKOre.Poly
open KKOre.LocalCount
open KKOre.TermState

namespace KKOre

/-! ## Part 1: `LocalCount.Trace` Walk Expansion & Earliest Prescribed Pair on a Hard Cycle -/

section TraceTools
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r b : ℕ} {M C₀ D₀ : Finset V}

/-- Basic subset and disjointness invariants of a `LocalCount.Trace`. -/
lemma trace_invariants {l : List (CliqueStep V)} {C D : Finset V} {H : SimpleGraph V}
    {R : Finset V} (tr : Trace G r b M C₀ D₀ l C D H R) :
    C ⊆ C₀ ∧ D ⊆ D₀ ∧
    (∀ st ∈ l, st.center ∈ C₀ ∧ st.center ∉ C ∧ st.center ∉ M ∧ IsRegular G r st.center ∧
      st.clique.card = b ∧ st.clique ⊆ D₀ ∧ Disjoint st.clique D) ∧
    (∀ w ∈ D₀, w ∈ D ↔ ∀ st ∈ l, w ∉ st.clique) ∧
    (∀ x ∈ C₀, x ∈ C ↔ ∀ st ∈ l, x ≠ st.center) := by
  induction tr with
  | start =>
    refine ⟨Finset.Subset.rfl, Finset.Subset.rfl, fun _ h => by simp at h,
      fun _ h => by simp [h], fun _ h => by simp [h]⟩
  | @snoc cs cent pay logs deleted P Q _ _ i edgeData prev step ih =>
    rcases ih with ⟨hC0, hD0, hst, hD_iff, hC_iff⟩
    have hC' : cent.erase i ⊆ C₀ := (Finset.erase_subset i cent).trans hC0
    have hD' : pay \ deleted ⊆ D₀ := Finset.sdiff_subset.trans hD0
    refine ⟨hC', hD', ?_, ?_, ?_⟩
    · intro st hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · rcases hst st h1 with ⟨hc0, hnc, hnm, hreg, hsz, hcl0, hdisj⟩
        exact ⟨hc0, fun h => hnc (Finset.mem_erase.mp h).2, hnm, hreg, hsz, hcl0,
          Disjoint.mono_right Finset.sdiff_subset hdisj⟩
      · rcases List.mem_singleton.mp h2 with rfl
        exact ⟨hC0 step.cut.center, Finset.notMem_erase i cent, step.cut.unmarked,
          step.cut.regular, step.cut.size, step.cut.sub.trans hD0, Finset.disjoint_sdiff⟩
    · intro w hw0
      simp only [Finset.mem_sdiff, List.mem_append, List.mem_singleton]
      rw [hD_iff w hw0]
      constructor
      · rintro ⟨h1, h2⟩ st (hs1 | rfl)
        · exact h1 st hs1
        · exact h2
      · intro h
        exact ⟨fun st h1 => h st (Or.inl h1), h _ (Or.inr rfl)⟩
    · intro x hx0
      simp only [Finset.mem_erase, List.mem_append, List.mem_singleton]
      rw [hC_iff x hx0]
      constructor
      · rintro ⟨hne, h1⟩ st (hs1 | rfl)
        · exact h1 st hs1
        · exact hne
      · intro h
        exact ⟨h _ (Or.inr rfl), fun st h1 => h st (Or.inl h1)⟩

/-- Every step in a `Trace` has a valid prefix trace just before it, and `Step` transition at it! -/
lemma trace_step_at {l : List (CliqueStep V)} {C D : Finset V} {H : SimpleGraph V}
    {R : Finset V} (tr : Trace G r b M C₀ D₀ l C D H R)
    {k : ℕ} (hk : k < l.length) :
    ∃ (C_k D_k : Finset V) (H_k H_next : SimpleGraph V) (dec_k : DecidableRel H_k.Adj)
      (dec_next : DecidableRel H_next.Adj) (R_k : Finset V),
      Trace G r b M C₀ D₀ (l.take k) C_k D_k H_k R_k ∧
      @Step V _ G _ r b M C_k D_k H_k dec_k H_next dec_next
        (l[k]'hk).center (l[k]'hk).clique (l[k]'hk).portEdge := by
  induction tr generalizing k with
  | start => simp at hk
  | @snoc cs cent pay logs deleted P Q decP decQ i edgeData prev step ih =>
    have hlen : (cs ++ [CliqueStep.mk i deleted edgeData]).length = cs.length + 1 := by simp
    by_cases hlt : k < cs.length
    · rcases ih hlt with ⟨Ck, Dk, Hk, Hn, d1, d2, Rk, htr, hst⟩
      have htake : (cs ++ [CliqueStep.mk i deleted edgeData]).take k = cs.take k := by
        rw [List.take_append_of_le_length (le_of_lt hlt)]
      have hget : (cs ++ [CliqueStep.mk i deleted edgeData])[k]'hk = cs[k]'hlt :=
        List.getElem_append_left hlt
      refine ⟨Ck, Dk, Hk, Hn, d1, d2, Rk, ?_, ?_⟩
      · rwa [htake]
      · rwa [hget]
    · have hkeq : k = cs.length := by omega
      subst hkeq
      have htake : (cs ++ [CliqueStep.mk i deleted edgeData]).take cs.length = cs := by simp
      have hget : (cs ++ [CliqueStep.mk i deleted edgeData])[cs.length]'hk = CliqueStep.mk i deleted edgeData := by simp
      refine ⟨cent, pay, P, Q, decP, decQ, logs, ?_, ?_⟩
      · rwa [htake]
      · rw [hget]; exact step

/-- **Walk expansion of any edge in `H` back to `G[D₀]`**:
For any `a b' ∈ D` with `H.Adj a b'`, there is a walk `q : G.Walk a b'` in `G` whose every vertex
lies in `D₀` and every internal vertex (`w ≠ a ∧ w ≠ b'`) belongs to `st.clique` for some `st ∈ l`! -/
lemma trace_edge_expand {l : List (CliqueStep V)} {C D : Finset V} {H : SimpleGraph V}
    {R : Finset V} (tr : Trace G r b M C₀ D₀ l C D H R)
    {a b' : V} (ha : a ∈ D) (hb' : b' ∈ D) (hadj : H.Adj a b') :
    ∃ q : G.Walk a b',
      (∀ w ∈ q.support, w ∈ D₀) ∧
      (∀ w ∈ q.support, w ≠ a → w ≠ b' → ∃ st ∈ l, w ∈ st.clique) := by
  induction tr generalizing a b' with
  | start =>
    refine ⟨Walk.cons hadj .nil, ?_, ?_⟩
    · intro w hw; simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption
    · intro w hw hwa hwb; simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact False.elim (hwa rfl)
      · exact False.elim (hwb rfl)
  | @snoc cs cent pay logs deleted P Q _ _ i edgeData prev step ih =>
    have ha_pay : a ∈ pay := (Finset.mem_sdiff.mp ha).1
    have hb_pay : b' ∈ pay := (Finset.mem_sdiff.mp hb').1
    rcases step.update with ⟨f, _, hupd⟩
    cases hupd with
    | missing _ _ _ =>
      rcases ih ha_pay hb_pay hadj with ⟨q, hD0, hint⟩
      exact ⟨q, hD0, fun w hw hwa hwb =>
        let ⟨st, hst, hwst⟩ := hint w hw hwa hwb
        ⟨st, List.mem_append.mpr (Or.inl hst), hwst⟩⟩
    | @edge firstT firstP secondT secondP pair =>
      have hmem_app : ∀ {x y z : V} (w₁ : G.Walk x y) (w₂ : G.Walk y z) (q : V),
          q ∈ (w₁.append w₂).support → q ∈ w₁.support ∨ q ∈ w₂.support := by
        intro x y z w₁ w₂ q hq
        rw [Walk.support_append, List.mem_append] at hq
        rcases hq with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_of_mem_tail h2)
      rcases hadj with hP | ⟨_, ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩⟩
      · rcases ih ha_pay hb_pay hP with ⟨q, hD0, hint⟩
        exact ⟨q, hD0, fun w hw hwa hwb =>
          let ⟨st, hst, hwst⟩ := hint w hw hwa hwb
          ⟨st, List.mem_append.mpr (Or.inl hst), hwst⟩⟩
      · -- New edge `firstP ~ secondP` (`a = firstP`, `b' = secondP`):
        have h1P : P.Adj a firstT := ha1 ▸ pair.e.symm
        have h2P : P.Adj firstT secondT := step.cut.clique firstT pair.ht secondT pair.ht' pair.tt
        have h3P : P.Adj secondT b' := hb1 ▸ pair.e'
        rcases ih ha_pay (step.cut.sub pair.ht) h1P with ⟨q1, h1D, h1I⟩
        rcases ih (step.cut.sub pair.ht) (step.cut.sub pair.ht') h2P with ⟨q2, h2D, h2I⟩
        rcases ih (step.cut.sub pair.ht') hb_pay h3P with ⟨q3, h3D, h3I⟩
        refine ⟨q1.append (q2.append q3), ?_, ?_⟩
        · intro w hw
          rcases hmem_app q1 (q2.append q3) w hw with hw1 | hw23
          · exact h1D w hw1
          · rcases hmem_app q2 q3 w hw23 with hw2 | hw3
            · exact h2D w hw2
            · exact h3D w hw3
        · intro w hw hwa hwb
          by_cases hw1t : w = firstT
          · exact ⟨CliqueStep.mk i deleted (some ⟨firstT, firstP, secondT, secondP⟩),
              List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), hw1t ▸ pair.ht⟩
          · by_cases hw2t : w = secondT
            · exact ⟨CliqueStep.mk i deleted (some ⟨firstT, firstP, secondT, secondP⟩),
                List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), hw2t ▸ pair.ht'⟩
            · rcases hmem_app q1 (q2.append q3) w hw with hw1 | hw23
              · rcases h1I w hw1 hwa hw1t with ⟨st, hst, hwst⟩
                exact ⟨st, List.mem_append.mpr (Or.inl hst), hwst⟩
              · rcases hmem_app q2 q3 w hw23 with hw2 | hw3
                · rcases h2I w hw2 hw1t hw2t with ⟨st, hst, hwst⟩
                  exact ⟨st, List.mem_append.mpr (Or.inl hst), hwst⟩
                · rcases h3I w hw3 hw2t hwb with ⟨st, hst, hwst⟩
                  exact ⟨st, List.mem_append.mpr (Or.inl hst), hwst⟩
      · -- Symmetric new edge `secondP ~ firstP` (`a = secondP`, `b' = firstP`)!
        have h1P : P.Adj a secondT := ha1 ▸ pair.e'.symm
        have h2P : P.Adj secondT firstT := (step.cut.clique firstT pair.ht secondT pair.ht' pair.tt).symm
        have h3P : P.Adj firstT b' := hb1 ▸ pair.e
        rcases ih ha_pay (step.cut.sub pair.ht') h1P with ⟨q1, h1D, h1I⟩
        rcases ih (step.cut.sub pair.ht') (step.cut.sub pair.ht) h2P with ⟨q2, h2D, h2I⟩
        rcases ih (step.cut.sub pair.ht) hb_pay h3P with ⟨q3, h3D, h3I⟩
        refine ⟨q1.append (q2.append q3), ?_, ?_⟩
        · intro w hw
          rcases hmem_app q1 (q2.append q3) w hw with hw1 | hw23
          · exact h1D w hw1
          · rcases hmem_app q2 q3 w hw23 with hw2 | hw3
            · exact h2D w hw2
            · exact h3D w hw3
        · intro w hw hwa hwb
          by_cases hw1t : w = firstT
          · exact ⟨CliqueStep.mk i deleted (some ⟨firstT, firstP, secondT, secondP⟩),
              List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), hw1t ▸ pair.ht⟩
          · by_cases hw2t : w = secondT
            · exact ⟨CliqueStep.mk i deleted (some ⟨firstT, firstP, secondT, secondP⟩),
                List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), hw2t ▸ pair.ht'⟩
            · rcases hmem_app q1 (q2.append q3) w hw with hw1 | hw23
              · rcases h1I w hw1 hwa hw2t with ⟨st, hst, hwst⟩
                exact ⟨st, List.mem_append.mpr (Or.inl hst), hwst⟩
              · rcases hmem_app q2 q3 w hw23 with hw2 | hw3
                · rcases h2I w hw2 hw2t hw1t with ⟨st, hst, hwst⟩
                  exact ⟨st, List.mem_append.mpr (Or.inl hst), hwst⟩
                · rcases h3I w hw3 hw1t hwb with ⟨st, hst, hwst⟩
                  exact ⟨st, List.mem_append.mpr (Or.inl hst), hwst⟩

/-- **Root survival in `red.steps`**: if `v ∈ B₀` sees any `x ∈ red.C_fin` (for instance any
vertex of payer degree `≥ b + 2`, as happens whenever `0 < λ(v)`!), then `v` is NEVER deleted
in any step of `red.steps` (`v ∈ red.D_fin`)! -/
lemma root_survives_reduction {s : ℕ} {c₀ : V → Fin r} {iS X : Fin r}
    (red : ReductionData G s c₀ iS X)
    {v : V} (hvB : v ∈ Bset G c₀ iS)
    (hsees : ∃ x ∈ red.C_fin, G.Adj v x) :
    v ∈ red.D_fin ∧ ∀ st ∈ red.steps, v ∉ st.clique := by
  rcases hsees with ⟨x, hxC, hvx⟩
  have hnot_del : ∀ st ∈ red.steps, v ∉ st.clique := by
    intro st hst hvst
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hst
    rcases trace_step_at red.hsteps_props hk with ⟨Ck, Dk, Hk, Hn, _, _, Rk, htr_k, hstep_k⟩
    -- `x ∈ red.C_fin ⊆ Ck` because `x` is never deleted in any step!
    have hxC0 : x ∈ colorClass c₀ X := (trace_invariants red.hsteps_props).1 hxC
    have hx_never : ∀ s' ∈ red.steps, x ≠ s'.center := (trace_invariants red.hsteps_props).2.2.2.2 x hxC0 |>.mp hxC
    have hx_Ck : x ∈ Ck := (trace_invariants htr_k).2.2.2.2 x hxC0 |>.mpr (fun s' hs' => hx_never s' (List.mem_of_mem_take hs'))
    have hsolo := hstep_k.cut.solo v hvst
    have hx_in_N : x ∈ N_in G Ck v := mem_N_in.mpr ⟨hvx, hx_Ck⟩
    rw [hsolo] at hx_in_N
    exact hx_never _ (List.getElem_mem hk) (Finset.mem_singleton.mp hx_in_N)
  exact ⟨(trace_invariants red.hsteps_props).2.2.2.1 v hvB |>.mpr hnot_del, hnot_del⟩

/-- **Section 9.1 Earliest Prescribed Pair Meeting a Hard Cycle `Q` at `b = 2`**:
If `Q \ {ar.p_last}` meets `st.clique` for some `st ∈ red.steps`, then at the EARLIEST such
step `k < red.steps.length` (`c := st_k.center`, `st_k.clique = {u, u'}`):
1. `G.Adj u u'` is an **ORIGINAL** edge of `G`,
2. BOTH `u, u'` lie in `Q \ {ar.p_last}` (and are disjoint from all earlier `rp.Q`),
3. BOTH `u, u'` are original solos at `c` (`N_in G X₀ u = {c}`, `N_in G X₀ u' = {c}`),
4. `c ∈ colorClass c₀ X`, `¬ IsMovable G c₀ iS c`, `IsRegular G r c`,
5. No strictly earlier step `j < k` meets `Q \ {ar.p_last}`! -/
theorem earliest_prescribed_pair_on_cycle {s : ℕ} {c₀ : V → Fin r} {iS iL X H : Fin r} {v : V}
    {he : HelperExitData G c₀ iS X H v} (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G) (hnear : IsNearColoring G r s c₀ iS iL)
    (hb_eq : inaccCount G c₀ iS = 2)
    (red : ReductionData G s c₀ iS X)
    (hv_surv : ∀ st ∈ red.steps, v ∉ st.clique)
    (C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent)
    (hC : IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    (hmeet : ∃ st ∈ red.steps, ∃ w ∈ (compFinset G ar.hs.Dcur C).erase ar.p_last, w ∈ st.clique) :
    let Q := compFinset G ar.hs.Dcur C
    ∃ (k : ℕ) (hk : k < red.steps.length) (u u' : V),
      let st := red.steps[k]'hk
      u ≠ u' ∧ st.clique = {u, u'} ∧ G.Adj u u' ∧
      u ∈ Q.erase ar.p_last ∧ u' ∈ Q.erase ar.p_last ∧
      st.center ∈ colorClass c₀ X ∧ ¬ IsMovable G c₀ iS st.center ∧ IsRegular G r st.center ∧
      N_in G (colorClass c₀ X) u = {st.center} ∧
      N_in G (colorClass c₀ X) u' = {st.center} ∧
      (∀ (j : ℕ) (hj : j < k), Disjoint (red.steps[j]'(lt_trans hj hk)).clique (Q.erase ar.p_last)) := by
  let Q := compFinset G ar.hs.Dcur C
  let P_path := Q.erase ar.p_last
  have hb2 : 2 ≤ inaccCount G c₀ iS := by omega
  have hX_er : X ∈ (accClasses G c₀ iS).erase H := by
    cases he with
    | terminal d => exact Finset.mem_erase.mpr ⟨d.hH_ne_X.symm, d.hX_term.1⟩
    | onlyExit d => exact d.h𝒰_sub d.hX_mem
  rcases ar.fresh_hardComp hmin hnear hb2 C hC with ⟨hp_Q, _, _, hP_comp⟩
  have hex_idx : ∃ k : ℕ, ∃ hk : k < red.steps.length, ∃ w ∈ P_path, w ∈ (red.steps[k]'hk).clique := by
    rcases hmeet with ⟨st, hst, w, hwP, hwst⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hst
    exact ⟨k, hk, w, hwP, hwst⟩
  let k : ℕ := Nat.find hex_idx
  rcases Nat.find_spec hex_idx with ⟨hk, u, huP, hu_cl⟩
  have hmin_k : ∀ (j : ℕ) (hj : j < k), Disjoint (red.steps[j]'(lt_trans hj hk)).clique P_path := by
    intro j hj
    rw [Finset.disjoint_left]
    intro w hwj hwP
    exact Nat.find_min hex_idx hj ⟨lt_trans hj hk, w, hwP, hwj⟩
  let st := red.steps[k]'hk
  have hst_mem : st ∈ red.steps := List.getElem_mem hk
  rcases trace_step_at red.hsteps_props hk with ⟨Ck, Dk, Hk, Hn, _, _, Rk, htr_k, hstep_k⟩
  have hcl_card : st.clique.card = 2 := by rw [← hb_eq]; exact hstep_k.cut.size
  -- Since `st.clique.card = 2` and `u ∈ st.clique`, `st.clique = {u, u'}` for some `u' ≠ u`!
  obtain ⟨u', hu'_er⟩ := Finset.card_pos.mp (show 0 < (st.clique.erase u).card by
    have h1 := Finset.card_erase_add_one hu_cl; change (st.clique.erase u).card + 1 = st.clique.card at h1; omega)
  have hu'_ne : u' ≠ u := (Finset.mem_erase.mp hu'_er).1
  have hu'_cl : u' ∈ st.clique := (Finset.mem_erase.mp hu'_er).2
  have hcl_eq : st.clique = {u, u'} := by
    refine (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hu_cl, Finset.singleton_subset_iff.mpr hu'_cl⟩) ?_).symm
    rw [Finset.card_pair hu'_ne.symm, hcl_card]
  -- Expand `Hk.Adj u u'` back to a walk `q` in `G[B₀.erase v]`!
  have hHk_adj : Hk.Adj u u' := hstep_k.cut.clique u hu_cl u' hu'_cl hu'_ne.symm
  obtain ⟨q, hq_B0, hq_int⟩ := trace_edge_expand htr_k (hstep_k.cut.sub hu_cl) (hstep_k.cut.sub hu'_cl) hHk_adj
  -- Every vertex on `q` is `≠ v` (since `u, u' ∈ st.clique` miss `v` and every internal vertex lies in some earlier `st_j.clique`!),
  -- hence every vertex on `q` lies in `P_path` (since `u ∈ P_path` and `P_path` is closed in `B₀.erase v`!)!
  have hq_in_P : ∀ w ∈ q.support, w ∈ P_path := by
    have hwalk : ∀ {a b' : V} (p' : G.Walk a b'),
        (∀ w ∈ p'.support, w ∈ (Bset G c₀ iS).erase v) → a ∈ P_path → ∀ w ∈ p'.support, w ∈ P_path := by
      intro a b' p'; induction p' with
      | nil => intro _ ha w hw; simp only [Walk.support_nil, List.mem_singleton] at hw; subst hw; exact ha
      | @cons a₁ a₂ _ h12 p'' ih =>
        intro hsub ha1 w hw
        have ha2_B : a₂ ∈ (Bset G c₀ iS).erase v := hsub a₂ (List.mem_cons_of_mem _ (Walk.start_mem_support p''))
        have ha2_P : a₂ ∈ P_path := hP_comp.2.2.2 a₁ ha1 a₂ ha2_B h12
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ha1
        · exact ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) ha2_P w hw'
    refine hwalk q (fun w hw => Finset.mem_erase.mpr ⟨?_, hq_B0 w hw⟩) huP
    intro hwv
    by_cases h1 : w = u
    · exact hv_surv st hst_mem ((hwv.symm.trans h1) ▸ hu_cl)
    · by_cases h2 : w = u'
      · exact hv_surv st hst_mem ((hwv.symm.trans h2) ▸ hu'_cl)
      · rcases hq_int w hw h1 h2 with ⟨st', hst', hvst'⟩
        exact hv_surv st' (List.mem_of_mem_take hst') (hwv ▸ hvst')
  -- No internal vertex can exist on `q` (else it lies in `P_path ∩ (red.steps[j]).clique` for some `j < k`!)!
  have hq_no_int : ∀ w ∈ q.support, w = u ∨ w = u' := by
    intro w hw
    by_contra hne; push Not at hne
    rcases hq_int w hw hne.1 hne.2 with ⟨st', hst', hwst'⟩
    obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hst'
    have hj_lt_k : j < k := by rw [List.length_take] at hj_len; omega
    have hst'_eq : st' = red.steps[j]'(lt_trans hj_lt_k hk) := by
      rw [← hj_eq, List.getElem_take]
    exact Finset.disjoint_left.mp (hmin_k j hj_lt_k) (hst'_eq ▸ hwst') (hq_in_P w hw)
  -- Since `u ≠ u'` and every vertex in `q.support` is `u` or `u'`, `G.Adj u u'`!
  have hG_adj : G.Adj u u' := by
    have haux : ∀ {a b' : V} (p' : G.Walk a b'), a ≠ b' → (∀ w ∈ p'.support, w = a ∨ w = b') → G.Adj a b' := by
      intro a b' p'; induction p' with
      | nil => intro hne _; exact False.elim (hne rfl)
      | @cons a₁ a₂ a₃ h12 p'' ih =>
        intro h13 hall
        rcases hall a₂ (List.mem_cons_of_mem _ (Walk.start_mem_support p'')) with h21 | h23
        · exact False.elim (h12.ne h21.symm)
        · exact h23 ▸ h12
    exact haux q hu'_ne.symm hq_no_int
  have hu'_P : u' ∈ P_path := hq_in_P u' (Walk.end_mem_support q)
  -- Both `u, u'` lie in `Q`, so by `hardComp_props` each has `(N_in G X₀ ·).card = 1`, hence `= {st.center}`!
  have hst_inv := (trace_invariants red.hsteps_props).2.2.1 st hst_mem
  have hc_X0 : st.center ∈ colorClass c₀ X := hst_inv.1
  have hc_immov : ¬ IsMovable G c₀ iS st.center := fun hm => hst_inv.2.2.1 (Finset.mem_filter.mpr ⟨hc_X0, hm⟩)
  have hu_c : G.Adj u st.center := (mem_N_in.mp (by rw [hstep_k.cut.solo u hu_cl]; exact Finset.mem_singleton_self _)).1
  have hu'_c : G.Adj u' st.center := (mem_N_in.mp (by rw [hstep_k.cut.solo u' hu'_cl]; exact Finset.mem_singleton_self _)).1
  have hu_soloX : N_in G (colorClass c₀ X) u = {st.center} := by
    have h1 := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC (Finset.mem_erase.mp huP).2).2.2.2.1 X hX_er
    rcases Finset.card_eq_one.mp h1 with ⟨y, hy⟩
    have hm : st.center ∈ N_in G (colorClass c₀ X) u := mem_N_in.mpr ⟨hu_c, hc_X0⟩
    rw [hy] at hm ⊢; rw [Finset.mem_singleton.mp hm]
  have hu'_soloX : N_in G (colorClass c₀ X) u' = {st.center} := by
    have h1 := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC (Finset.mem_erase.mp hu'_P).2).2.2.2.1 X hX_er
    rcases Finset.card_eq_one.mp h1 with ⟨y, hy⟩
    have hm : st.center ∈ N_in G (colorClass c₀ X) u' := mem_N_in.mpr ⟨hu'_c, hc_X0⟩
    rw [hy] at hm ⊢; rw [Finset.mem_singleton.mp hm]
  exact ⟨k, hk, u, u', hu'_ne.symm, hcl_eq, hG_adj, huP, hu'_P, hc_X0, hc_immov, hst_inv.2.2.2.1,
    hu_soloX, hu'_soloX, hmin_k⟩

end TraceTools

/-! ## Part 2: Path Survival (`SurvivesXSwap`), Center-to-Helper Export & Third Solo Lemma -/

section ThirdSoloSection
open Classical

private lemma fin2_other_ne (k : Fin 2) : (if k = 0 then (1 : Fin 2) else 0) ≠ k := by
  fin_cases k <;> decide

private lemma fin2_cases_other (k m : Fin 2) : m = k ∨ m = (if k = 0 then (1 : Fin 2) else 0) := by
  fin_cases k <;> fin_cases m <;> decide

private lemma fin2_ne_eq_other {k m : Fin 2} (h : m ≠ k) : m = (if k = 0 then (1 : Fin 2) else 0) :=
  (fin2_cases_other k m).resolve_left h

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ} {c₀ : V → Fin r} {iS iL X H : Fin r} {v : V}
variable {he : HelperExitData G c₀ iS X H v}

/-- **Path-survival condition for the extra `u ↔ c` interchange at `X` (`b = 2`)**:
Every `Y ∈ acc₀` still reaches `iS` in `acc₀` under any coloring `c'` that keeps `acc₀ \ {H, X}`
unchanged, sets `H` to `hs.Hcur`, and replaces an immovable `c ∈ X₀` by a `u ∈ B₀` that was solo
in every unchanged class `U ∈ acc₀.erase H`. -/
def HelperState.SurvivesXSwap (hs : HelperState G c₀ iS X H v he) : Prop :=
  ∀ (c u : V), c ∈ colorClass c₀ X → ¬ IsMovable G c₀ iS c →
    u ∈ Bset G c₀ iS →
    (∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) u).card = 1) →
    ∀ (c' : V → Fin r),
      (∀ Y ∈ ((accClasses G c₀ iS).erase H).erase X, colorClass c' Y = colorClass c₀ Y) →
      colorClass c' H = hs.Hcur →
      colorClass c' X = insert u ((colorClass c₀ X).erase c) →
      ∀ Y ∈ accClasses G c₀ iS, ReachesIn G c' (accClasses G c₀ iS) Y iS

/-- Helper: in a clean coloring `c₀`, if `U ∈ acc₀` is terminal, then any payer `u ∈ B₀` solo in `U`
misses EVERY movable vertex `w ∈ colorClass c₀ U`! -/
lemma solo_misses_movable_of_terminal (hmin : IsMinCounterexample r s G)
    (hmax : HasMaxAccess G r s c₀ iS iL) (hb2 : 2 ≤ inaccCount G c₀ iS)
    (ha2 : 2 ≤ accCount G c₀ iS) (hclean : IsClean G c₀ iS)
    {U : Fin r} (hU_term : IsTerminal G c₀ iS U)
    {u : V} (huB : u ∈ Bset G c₀ iS) (hu_soloU : (N_in G (colorClass c₀ U) u).card = 1)
    {w : V} (hwU : w ∈ colorClass c₀ U) (hw_mov : IsMovable G c₀ iS w) :
    ¬ G.Adj u w := by
  intro hadj
  rcases Finset.card_eq_one.mp hu_soloU with ⟨y, hy⟩
  have hwN : w ∈ N_in G (colorClass c₀ U) u := mem_N_in.mpr ⟨hadj, hwU⟩
  have hwy : w = y := Finset.mem_singleton.mp (hy ▸ hwN)
  have hu_solo_w : N_in G (colorClass c₀ U) u = {w} := hwy ▸ hy
  have hnear := hmax.1
  let st₀ := TermState.ofBase hnear hU_term.1
  have hD0 : st₀.D = Bset G c₀ iS := TermState.D_ofBase hnear hU_term.1
  have htarg : IsTargetClass G c₀ iS U := Or.inr ⟨ha2, hU_term⟩
  let b := inaccCount G c₀ iS
  have hbr : b < r := by have := accCount_pos G c₀ iS; have := accCount_add_inaccCount G c₀ iS; omega
  have hcardB : Fintype.card ↥(Bset G c₀ iS : Set V) = b * s + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact (card_Aset_and_Bset hnear hmin.hfail).2
  have horeB : HasOreDegreeLe (G.induce (Bset G c₀ iS : Set V)) (2 * b) := by
    have h1 := st₀.ore_D hmin.hadm.1 hU_term.1
    let eB : G.induce (st₀.D : Set V) ≃g G.induce (Bset G c₀ iS : Set V) :=
      { toFun := fun q => ⟨q.1, hD0 ▸ q.2⟩
        invFun := fun q => ⟨q.1, hD0.symm ▸ q.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    intro x₁ x₂ h12
    have h3 := h1 (eB.symm x₁) (eB.symm x₂) (eB.symm.map_adj_iff.mpr h12)
    rw [eB.symm.degree_eq x₁, eB.symm.degree_eq x₂] at h3; exact h3
  have hcolB : (G.induce (Bset G c₀ iS : Set V)).Colorable b := by
    let eB : inaccClasses G c₀ iS ≃ Fin b := Fintype.equivFinOfCardEq (Fintype.card_coe _)
    refine ⟨Coloring.mk (fun q : ↥(Bset G c₀ iS : Set V) => eB ⟨c₀ q.1, (Finset.mem_filter.mp q.2).2⟩) ?_⟩
    intro x₁ x₂ h12 hEq; exact hnear.2.1 x₁.1 x₂.1 h12 (congrArg Subtype.val (eB.injective hEq))
  have hbal := balance_delete_from_clean hmin (G.induce (Bset G c₀ iS : Set V)) hb2 hbr hcardB horeB hcolB hclean ⟨u, huB⟩
  let eDel : G.induce (st₀.D.erase u : Set V) ≃g
      ((G.induce (Bset G c₀ iS : Set V)).induce {q : ↥(Bset G c₀ iS : Set V) | q ≠ ⟨u, huB⟩}) :=
    { toFun := fun q => ⟨⟨q.1, hD0 ▸ (Finset.mem_erase.mp q.2).2⟩, fun h => (Finset.mem_erase.mp q.2).1 (congrArg Subtype.val h)⟩
      invFun := fun q => ⟨q.1.1, Finset.mem_erase.mpr ⟨fun h => q.2 (Subtype.ext h), hD0.symm ▸ q.1.2⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  have hu_del : st₀.IsDeletable u := ⟨hD0.symm ▸ huB, equitablyColorableFin_of_iso_cast' eDel hbal⟩
  have hsolo_st : st₀.IsSolo u w := ⟨hD0.symm ▸ huB, hwU, hu_solo_w⟩
  rcases hw_mov with ⟨_, Y, hYacc, hYU, hmiss⟩
  have hcw : c₀ w = U := (Finset.mem_filter.mp hwU).2
  rw [hcw] at hYU
  exact st₀.solo_immovable hnear hmin.hfail htarg hu_del hsolo_st
    ⟨hU_term.2.1, hwU, Y, Finset.mem_erase.mpr ⟨hYU, hYacc⟩, hmiss⟩

/-- **Automatic Constructor for `SurvivesXSwap`**:
Holds whenever every unchanged class `U ∈ (acc₀.erase H).erase X` is EITHER terminal in `c₀`
OR already reaches `iS` inside `(acc₀.erase H).erase X` (OR reaches `H` via a witness missing `hs.Hcur`
when `H` reaches `iS` avoiding `X`)! Covers ALL applications in Sections 11, 12, and 13! -/
theorem survivesXSwap_of_terminal_or_outside (hs : HelperState G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G) (hmax : HasMaxAccess G r s c₀ iS iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (ha2 : 2 ≤ accCount G c₀ iS) (hclean : IsClean G c₀ iS)
    (hU_ok : ∀ U ∈ ((accClasses G c₀ iS).erase H).erase X,
      IsTerminal G c₀ iS U ∨
      ReachesIn G c₀ (((accClasses G c₀ iS).erase H).erase X) U iS ∨
      (∃ w ∈ colorClass c₀ U, ¬ Meets G hs.Hcur w)) :
    hs.SurvivesXSwap := by
  intro c u hcX hc_immov huB hu_solo c' hc'_oth hc'_H hc'_X
  have hHacc := he.hH_acc
  have hHneX := he.hH_ne_X
  have hXacc : X ∈ accClasses G c₀ iS := by
    cases he with
    | terminal d => exact d.hX_term.1
    | onlyExit d => exact (Finset.mem_erase.mp (d.h𝒰_sub d.hX_mem)).2
  have hX_er : X ∈ (accClasses G c₀ iS).erase H := Finset.mem_erase.mpr ⟨hHneX.symm, hXacc⟩
  -- Helper 1: Any `ReachesIn G c₀ S_dom` inside `S_dom ⊆ (acc₀.erase H).erase X` transfers unchanged to `c'`!
  have htrans_pure : ∀ {S_dom : Finset (Fin r)}, S_dom ⊆ ((accClasses G c₀ iS).erase H).erase X →
      ∀ {A B : Fin r}, ReachesIn G c₀ S_dom A B → ReachesIn G c' (accClasses G c₀ iS) A B := by
    intro S_dom hS A B hr
    rcases hr with ⟨hA, hrt⟩
    refine ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hS hA)).2).2, ?_⟩
    induction hrt with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases hstep with ⟨h1, h2, ⟨w, hne, hcw, hmiss⟩⟩
      have hcw_in : w ∈ colorClass c₀ _ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩
      rw [← hc'_oth _ (hS h1)] at hcw_in
      refine Relation.ReflTransGen.tail ih
        ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hS h1)).2).2,
         (Finset.mem_erase.mp (Finset.mem_erase.mp (hS h2)).2).2,
         ⟨w, hne, (Finset.mem_filter.mp hcw_in).2, fun z hz => hmiss z (by rw [← hc'_oth _ (hS h2)]; exact hz)⟩⟩
  -- Helper 2: Any single original arc `A → B` with `A, B ∈ acc₀.erase H` where `A ≠ X → (B = X → IsTerminal A)` transfers to `c'`!
  have hstep_noH : ∀ {A B : Fin r}, A ∈ (accClasses G c₀ iS).erase H → B ∈ (accClasses G c₀ iS).erase H →
      MoveArc G c₀ A B → (B = X → IsTerminal G c₀ iS A) →
      ReachesIn G c' (accClasses G c₀ iS) A B := by
    intro A B hA hB ⟨w, hAB, hcw, hmiss⟩ hterm_if_X
    have hwA : w ∈ colorClass c₀ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩
    have hw_mov : IsMovable G c₀ iS w := ⟨hcw.symm ▸ (Finset.mem_erase.mp hA).2, B, (Finset.mem_erase.mp hB).2,
      by rw [hcw]; exact hAB.symm, hmiss⟩
    have hw_in_c'A : w ∈ colorClass c' A := by
      by_cases hAX : A = X
      · subst hAX; rw [hc'_X]
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨fun h => hc_immov (h ▸ hw_mov), hwA⟩))
      · rw [hc'_oth A (Finset.mem_erase.mpr ⟨hAX, hA⟩)]; exact hwA
    have hw_miss_c'B : ∀ z ∈ colorClass c' B, ¬ G.Adj w z := by
      intro z hz
      by_cases hBX : B = X
      · subst hBX; rw [hc'_X] at hz
        rcases Finset.mem_insert.mp hz with rfl | hzX
        · exact fun hadj => solo_misses_movable_of_terminal hmin hmax hb2 ha2 hclean (hterm_if_X rfl)
            huB (hu_solo A hA) hwA hw_mov hadj.symm
        · exact hmiss z (Finset.mem_erase.mp hzX).2
      · rw [hc'_oth B (Finset.mem_erase.mpr ⟨hBX, hB⟩)] at hz; exact hmiss z hz
    exact reachesIn_step (Finset.mem_erase.mp hA).2 (Finset.mem_erase.mp hB).2
      ⟨w, hAB, (Finset.mem_filter.mp hw_in_c'A).2, hw_miss_c'B⟩
  -- Helper 3: `H` reaches `iS` in `c'`!
  have hH_reach : ReachesIn G c' (accClasses G c₀ iS) H iS := by
    cases he with
    | terminal d =>
      -- `X` is terminal, so `H` reaches `iS` inside `acc₀.erase X` (`d.hX_term.2.2 H`)!
      have hH_to_S := d.hX_term.2.2 H hHacc hHneX
      obtain ⟨p_lst, hp_nd, hp_mem, hp_head, hp_last, hp_ch⟩ := exists_simple_path_of_reachesIn hH_to_S
      cases p_lst with
      | nil => simp at hp_head
      | cons A rest =>
        simp only [List.head?_cons, Option.some.injEq] at hp_head; subst A
        cases rest with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hp_last; exact False.elim (d.hH_ne_S hp_last)
        | cons U₁ rest' =>
          rw [List.isChain_cons_cons] at hp_ch
          rcases hp_ch.1 with ⟨w, hHU, hcw, hmiss⟩
          have hU1_in_erX : U₁ ∈ (accClasses G c₀ iS).erase X := hp_mem U₁ (by simp)
          have hU1_pure : U₁ ∈ ((accClasses G c₀ iS).erase H).erase X :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hU1_in_erX).1,
              Finset.mem_erase.mpr ⟨hHU.symm, (Finset.mem_erase.mp hU1_in_erX).2⟩⟩
          have hw_notOut : w ∉ hs.OutH := fun h => by
            rcases hs.hOut_immov w h U₁ (Finset.mem_erase.mp hU1_pure).2 with ⟨z, hz, hadj⟩
            exact hmiss z hz hadj
          have hw_c'H : w ∈ colorClass c' H := by
            rw [hc'_H]; exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩, hw_notOut⟩))
          have hrest_pure : ∀ K ∈ U₁ :: rest', K ∈ ((accClasses G c₀ iS).erase H).erase X := by
            intro K hK
            have hK_erX := hp_mem K (List.mem_cons_of_mem _ hK)
            have hK_neH : K ≠ H := fun h => (List.nodup_cons.mp hp_nd).1 (h ▸ hK)
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hK_erX).1,
              Finset.mem_erase.mpr ⟨hK_neH, (Finset.mem_erase.mp hK_erX).2⟩⟩
          have hU1_reach : ReachesIn G c₀ (((accClasses G c₀ iS).erase H).erase X) U₁ iS :=
            reachesIn_of_chain hrest_pure (by simp) (by simpa [List.getLast?_cons_cons] using hp_last) hp_ch.2
          exact reachesIn_trans
            (reachesIn_step hHacc (Finset.mem_erase.mp hU1_in_erX).2
              ⟨w, hHU, (Finset.mem_filter.mp hw_c'H).2, fun z hz => hmiss z (by rw [← hc'_oth U₁ hU1_pure]; exact hz)⟩)
            (htrans_pure Finset.Subset.rfl hU1_reach)
    | onlyExit d =>
      by_cases hHS : H = iS
      · subst hHS; exact reachesIn_refl hHacc
      · rcases d.hfull_exit hHS with ⟨⟨w_out, hw_out_mem, Z_out, hZ_out_mem, hw_out_miss⟩, hreach_out⟩
        have hSub_out : (accClasses G c₀ iS) \ insert H d.𝒰 ⊆ ((accClasses G c₀ iS).erase H).erase X := by
          intro Y hY
          have hYacc := (Finset.mem_sdiff.mp hY).1
          have hYnot := (Finset.mem_sdiff.mp hY).2
          exact Finset.mem_erase.mpr ⟨fun h => hYnot (Finset.mem_insert.mpr (Or.inr (h ▸ d.hX_mem))),
            Finset.mem_erase.mpr ⟨fun h => hYnot (by rw [h]; exact Finset.mem_insert_self _ _), hYacc⟩⟩
        have hZ_pure := hSub_out hZ_out_mem
        have hw_notOut : w_out ∉ hs.OutH := fun h => by
          rcases hs.hOut_immov w_out h Z_out (Finset.mem_erase.mp hZ_pure).2 with ⟨z, hz, hadj⟩
          exact hw_out_miss ⟨z, hz, hadj⟩
        have hw_c'H : w_out ∈ colorClass c' H := by
          rw [hc'_H]; exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hw_out_mem, hw_notOut⟩))
        exact reachesIn_trans
          (reachesIn_step hHacc (Finset.mem_erase.mp (Finset.mem_erase.mp hZ_pure).2).2
            ⟨w_out, (Finset.mem_erase.mp (Finset.mem_erase.mp hZ_pure).2).1.symm,
              (Finset.mem_filter.mp hw_c'H).2,
              fun z hz hadj => hw_out_miss ⟨z, by rw [← hc'_oth Z_out hZ_pure]; exact hz, hadj⟩⟩)
          (htrans_pure hSub_out (hreach_out Z_out hZ_out_mem))
  -- Helper 4: For any simple path `p` in `acc₀.erase H` whose last class `B` already reaches `iS` in `c'`,
  -- its start class `A` ALSO reaches `iS` in `c'`!
  have hpath_lift : ∀ (p : List (Fin r)), p.Nodup →
      (∀ K ∈ p, K ∈ (accClasses G c₀ iS).erase H) →
      p.IsChain (MoveArc G c₀) →
      ∀ (h : p ≠ []), ReachesIn G c' (accClasses G c₀ iS) (p.getLast h) iS →
        ReachesIn G c' (accClasses G c₀ iS) (p.head h) iS := by
    intro p; induction p with
    | nil => intro _ _ _ h; exact False.elim (h rfl)
    | cons A rest ih =>
      intro hnd hmem hch _ hlast
      cases rest with
      | nil => simpa using hlast
      | cons B rest' =>
        rw [List.isChain_cons_cons] at hch
        have hB_reach : ReachesIn G c' (accClasses G c₀ iS) B iS :=
          ih (List.nodup_cons.mp hnd).2 (fun K hK => hmem K (List.mem_cons_of_mem _ hK)) hch.2
            (List.cons_ne_nil _ _) (by simpa using hlast)
        have hA_er := hmem A (by simp)
        have hB_er := hmem B (by simp)
        by_cases hBX : B = X
        · have hAX : A ≠ X := fun h => (List.nodup_cons.mp hnd).1 (by rw [h, ← hBX]; simp)
          rcases hU_ok A (Finset.mem_erase.mpr ⟨hAX, hA_er⟩) with htermA | hpureA | ⟨wH, hwH_mem, hwH_miss⟩
          · exact reachesIn_trans (hstep_noH hA_er hB_er hch.1 (fun _ => htermA)) hB_reach
          · exact htrans_pure Finset.Subset.rfl hpureA
          · have hwH_c' : wH ∈ colorClass c' A := by rw [hc'_oth A (Finset.mem_erase.mpr ⟨hAX, hA_er⟩)]; exact hwH_mem
            exact reachesIn_trans (reachesIn_step (Finset.mem_erase.mp hA_er).2 hHacc
              ⟨wH, (Finset.mem_erase.mp hA_er).1, (Finset.mem_filter.mp hwH_c').2,
                fun z hz hadj => hwH_miss ⟨z, hc'_H ▸ hz, hadj⟩⟩) hH_reach
        · exact reachesIn_trans (hstep_noH hA_er hB_er hch.1 (fun h => False.elim (hBX h))) hB_reach
  -- Now prove `∀ Y ∈ acc₀, ReachesIn G c' acc₀ Y iS`!
  intro Y hY
  by_cases hYH : Y = H
  · subst hYH; exact hH_reach
  · have hY_er : Y ∈ (accClasses G c₀ iS).erase H := Finset.mem_erase.mpr ⟨hYH, hY⟩
    cases he with
    | terminal d =>
      obtain ⟨p, hp_nd, hp_mem, hp_hd, hp_ls, hp_ch⟩ := exists_simple_path_of_reachesIn (d.hH_term.2.2 Y hY hYH)
      have hp_ne : p ≠ [] := fun h => by simp [h] at hp_hd
      have hhd_eq : p.head hp_ne = Y := by
        have := List.head?_eq_some_head hp_ne; rw [this] at hp_hd; exact Option.some.inj hp_hd
      have hls_eq : p.getLast hp_ne = iS := by
        have := List.getLast?_eq_some_getLast hp_ne; rw [this] at hp_ls; exact Option.some.inj hp_ls
      rw [← hhd_eq]
      exact hpath_lift p hp_nd hp_mem hp_ch hp_ne (by rw [hls_eq]; exact reachesIn_refl (mem_accClasses_self G c₀ iS))
    | onlyExit d =>
      by_cases hYU : Y ∈ d.𝒰
      · rcases d.hpath_test Y hYU with ⟨U_last, hU_last, hreach_in, w_last, hw_last_mem, hw_last_miss, hw_last_v, hw_last_ns⟩
        have hUlast_er : U_last ∈ (accClasses G c₀ iS).erase H := d.h𝒰_sub hU_last
        have hw_last_mov : IsMovable G c₀ iS w_last :=
          ⟨(Finset.mem_filter.mp hw_last_mem).2.symm ▸ (Finset.mem_erase.mp hUlast_er).2, H, hHacc, by rw [(Finset.mem_filter.mp hw_last_mem).2]; exact (Finset.mem_erase.mp hUlast_er).1.symm,
            fun z hz hadj => hw_last_miss ⟨z, hz, hadj⟩⟩
        have hw_c'U : w_last ∈ colorClass c' U_last := by
          by_cases hUX : U_last = X
          · subst hUX; rw [hc'_X]
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨fun h => hc_immov (h ▸ hw_last_mov), hw_last_mem⟩))
          · rw [hc'_oth U_last (Finset.mem_erase.mpr ⟨hUX, hUlast_er⟩)]; exact hw_last_mem
        have hw_miss_c'H : ∀ z ∈ colorClass c' H, ¬ G.Adj w_last z := by
          intro z hz hadj; rw [hc'_H] at hz
          rcases Finset.mem_union.mp hz with hH0 | hIn
          · exact hw_last_miss ⟨z, (Finset.mem_sdiff.mp hH0).1, hadj⟩
          · rcases hs.hIn_solo_or_v z hIn with rfl | hsolo_z
            · exact hw_last_v hadj
            · have hcard1 := hsolo_z U_last hUlast_er
              have hwN : w_last ∈ N_in G (colorClass c₀ U_last) z := mem_N_in.mpr ⟨hadj.symm, hw_last_mem⟩
              rcases Finset.card_eq_one.mp hcard1 with ⟨q, hq⟩
              exact hw_last_ns z (hs.hIn_sub hIn) (by rw [hq] at hwN ⊢; rw [Finset.mem_singleton.mp hwN])
        have hUlast_reach : ReachesIn G c' (accClasses G c₀ iS) U_last iS :=
          reachesIn_trans (reachesIn_step (Finset.mem_erase.mp hUlast_er).2 hHacc
            ⟨w_last, (Finset.mem_erase.mp hUlast_er).1, (Finset.mem_filter.mp hw_c'U).2, hw_miss_c'H⟩) hH_reach
        obtain ⟨p, hp_nd, hp_mem, hp_hd, hp_ls, hp_ch⟩ := exists_simple_path_of_reachesIn hreach_in
        have hp_ne : p ≠ [] := fun h => by simp [h] at hp_hd
        have hhd_eq : p.head hp_ne = Y := by
          have := List.head?_eq_some_head hp_ne; rw [this] at hp_hd; exact Option.some.inj hp_hd
        have hls_eq : p.getLast hp_ne = U_last := by
          have := List.getLast?_eq_some_getLast hp_ne; rw [this] at hp_ls; exact Option.some.inj hp_ls
        rw [← hhd_eq]
        exact hpath_lift p hp_nd (fun K hK => d.h𝒰_sub (hp_mem K hK)) hp_ch hp_ne (hls_eq ▸ hUlast_reach)
      · by_cases hHS : H = iS
        · exfalso; exact hYU (d.hshort_full hHS ▸ Finset.mem_erase.mpr ⟨hHS ▸ hYH, hY⟩)
        · have hSub_out : (accClasses G c₀ iS) \ insert H d.𝒰 ⊆ ((accClasses G c₀ iS).erase H).erase X := by
            intro Z hZ
            exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hZ).2 (Finset.mem_insert.mpr (Or.inr (h ▸ d.hX_mem))),
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hZ).2 (by rw [h]; exact Finset.mem_insert_self _ _), (Finset.mem_sdiff.mp hZ).1⟩⟩
          exact htrans_pure hSub_out ((d.hfull_exit hHS).2 Y (Finset.mem_sdiff.mpr ⟨hY, fun h => by
            rcases Finset.mem_insert.mp h with rfl | h'
            · exact hYH rfl
            · exact hYU h'⟩))

/-- **Operation 1 (`center_meets_Hcur_of_deletable_solo`)**:
In any `HelperState hs`, if `c ∈ colorClass c₀ X` has a deletable solo `u ∈ hs.Dcur`
(`N_in G (colorClass c₀ X) u = {c}`, `EquitablyColorableFin (G.induce (hs.Dcur.erase u)) b`),
then `c` MUST meet `hs.Hcur`!
(Otherwise move `c` into `hs.Hcur`, shift along `H → ... → iS` avoiding `X`, put `u` into `X` for `c`,
and balance `hs.Dcur.erase u` → equal `r`-coloring contradicting `hmin.hfail`!) -/
theorem HelperState.center_meets_Hcur_of_deletable_solo (hs : HelperState G c₀ iS X H v he)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    {c u : V} (hcX : c ∈ colorClass c₀ X) (huD : u ∈ hs.Dcur)
    (hu_soloX : N_in G (colorClass c₀ X) u = {c})
    (hu_del : EquitablyColorableFin (G.induce (hs.Dcur.erase u : Set V)) (inaccCount G c₀ iS)) :
    Meets G hs.Hcur c := by
  by_contra hmiss_H
  have hHacc := he.hH_acc
  have hHneX := he.hH_ne_X
  have hXacc : X ∈ accClasses G c₀ iS := by
    cases he with
    | terminal d => exact d.hX_term.1
    | onlyExit d => exact (Finset.mem_erase.mp (d.h𝒰_sub d.hX_mem)).2
  have hX_er : X ∈ (accClasses G c₀ iS).erase H := Finset.mem_erase.mpr ⟨hHneX.symm, hXacc⟩
  have hXL : X ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hXacc)
  have hHL : H ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hHacc)
  have hXS : X ≠ iS := by
    cases he with
    | terminal d => exact d.hX_term.2.1
    | onlyExit d => exact fun h => d.hS_not_mem (h ▸ d.hX_mem)
  -- Define base accessible set `A_new := insert u hs.Acur` (= `univ \ hs.Dcur.erase u`)!
  let A_new : Finset V := insert u hs.Acur
  have hu_notA : u ∉ hs.Acur := by rw [hs.Acur_eq_compl_Dcur]; simp [huD]
  have hc_notH : c ∉ hs.Hcur := by
    have hcO : c ∈ otherAcc G c₀ iS H := mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hcX).2.symm ▸ hX_er)
    exact Finset.disjoint_left.mp hs.disj_otherAcc_Hcur hcO
  have hc_inA : c ∈ hs.Acur := Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hcX).2.symm ▸ hX_er)))
  have hcu_ne : c ≠ u := fun h => hu_notA (h ▸ hc_inA)
  -- Put `u` in `X` and `c` in `H` on `A_new`: `f0 : ↥(A_new : Set V) → Fin r`!
  let f0 : ↥(A_new : Set V) → Fin r := fun z =>
    if z.1 = u then X
    else if z.1 = c then H
    else if z.1 ∈ hs.Hcur then H
    else c₀ z.1
  have hf0_prop : IsProper (G.induce (A_new : Set V)) f0 := by
    intro a b' hab hEq
    have ha_ne_b : a.1 ≠ b'.1 := fun h => hab.ne (Subtype.ext h)
    have hcase_mem : ∀ z : ↥(A_new : Set V),
        (z.1 = u ∧ f0 z = X) ∨
        (z.1 = c ∧ f0 z = H) ∨
        (z.1 ∈ hs.Hcur ∧ f0 z = H) ∨
        (z.1 ≠ u ∧ z.1 ≠ c ∧ z.1 ∉ hs.Hcur ∧ z.1 ∈ otherAcc G c₀ iS H ∧ f0 z = c₀ z.1) := by
      intro z
      by_cases h1 : z.1 = u
      · exact Or.inl ⟨h1, by simp only [f0, h1, ↓reduceIte]⟩
      · by_cases h2 : z.1 = c
        · exact Or.inr (Or.inl ⟨h2, by dsimp only [f0]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]⟩)
        · by_cases h3 : z.1 ∈ hs.Hcur
          · exact Or.inr (Or.inr (Or.inl ⟨h3, by simp only [f0, h1, h2, h3, ↓reduceIte]⟩))
          · have hzA : z.1 ∈ hs.Acur := (Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left h1
            exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, (Finset.mem_union.mp hzA).resolve_right h3, by simp only [f0, h1, h2, h3, ↓reduceIte]⟩))
    have hu_miss_Xer : ∀ y ∈ colorClass c₀ X, y ≠ c → ¬ G.Adj u y := fun y hy hne hadj => by
      have hm : y ∈ N_in G (colorClass c₀ X) u := mem_N_in.mpr ⟨hadj, hy⟩
      rw [hu_soloX] at hm; exact hne (Finset.mem_singleton.mp hm)
    rcases hcase_mem a with ⟨ha_u, hfa⟩ | ⟨ha_c, hfa⟩ | ⟨ha_H, hfa⟩ | ⟨_, ha_nc, _, ha_O, hfa⟩ <;>
    rcases hcase_mem b' with ⟨hb_u, hfb⟩ | ⟨hb_c, hfb⟩ | ⟨hb_H, hfb⟩ | ⟨_, hb_nc, _, hb_O, hfb⟩ <;>
    rw [hfa, hfb] at hEq
    · exact ha_ne_b (ha_u.trans hb_u.symm)
    · exact hHneX.symm hEq
    · exact hHneX.symm hEq
    · exact hu_miss_Xer b'.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩) hb_nc (ha_u ▸ hab)
    · exact hHneX hEq
    · exact ha_ne_b (ha_c.trans hb_c.symm)
    · exact hmiss_H ⟨b'.1, hb_H, ha_c ▸ hab⟩
    · exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp hb_O)).1 hEq.symm
    · exact hHneX hEq
    · exact hmiss_H ⟨a.1, ha_H, hb_c ▸ hab.symm⟩
    · exact hs.hH_indep a.1 ha_H b'.1 hb_H hab
    · exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp hb_O)).1 hEq.symm
    · exact hu_miss_Xer a.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩) ha_nc (hb_u ▸ hab.symm)
    · exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp ha_O)).1 hEq
    · exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp ha_O)).1 hEq
    · exact hnear.2.1 a.1 b'.1 hab hEq
  -- Fiber sizes of `f0`: `H` has `|H₀| + 1`, every other `Y ∈ acc₀.erase H` has `|Y₀|`!
  have hf0_fiber_H : (colorClass f0 H).card = (colorClass c₀ H).card + 1 := by
    have hbij : (colorClass f0 H).card = (insert c hs.Hcur).card := by
      refine Finset.card_bij (fun z _ => z.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro z hz
        have hf := (Finset.mem_filter.mp hz).2
        by_cases h1 : z.1 = u
        · simp [f0, h1] at hf; exact False.elim (hHneX hf.symm)
        · by_cases h2 : z.1 = c
          · exact Finset.mem_insert.mpr (Or.inl h2)
          · by_cases h3 : z.1 ∈ hs.Hcur
            · exact Finset.mem_insert.mpr (Or.inr h3)
            · simp only [f0, h1, h2, h3, ↓reduceIte] at hf
              have hzA := (Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left h1
              exact False.elim ((Finset.mem_erase.mp (mem_otherAcc_iff.mp ((Finset.mem_union.mp hzA).resolve_right h3))).1 hf)
      · intro w hw
        rcases Finset.mem_insert.mp hw with hwc | hwH
        · exact ⟨⟨c, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr hc_inA))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [f0, hcu_ne, ↓reduceIte]⟩, hwc.symm⟩
        · have hwu : w ≠ u := fun h => hu_notA (h ▸ Finset.mem_union.mpr (Or.inr hwH))
          have hwc : w ≠ c := fun h => hc_notH (h ▸ hwH)
          exact ⟨⟨w, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hwH))))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [f0, hwu, hwc, hwH, ↓reduceIte]⟩, rfl⟩
    rw [hbij, Finset.card_insert_of_notMem hc_notH, hs.card_Hcur]
  have hf0_fiber_X : (colorClass f0 X).card = (colorClass c₀ X).card := by
    have hbij : (colorClass f0 X).card = (insert u ((colorClass c₀ X).erase c)).card := by
      refine Finset.card_bij (fun z _ => z.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro z hz
        have hf := (Finset.mem_filter.mp hz).2
        by_cases h1 : z.1 = u
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · by_cases h2 : z.1 = c
          · dsimp only [f0] at hf; simp only [h1, ↓reduceIte] at hf; simp only [h2, ↓reduceIte] at hf; exact False.elim (hHneX hf)
          · by_cases h3 : z.1 ∈ hs.Hcur
            · simp only [f0, h1, h2, h3, ↓reduceIte] at hf; exact False.elim (hHneX hf)
            · simp only [f0, h1, h2, h3, ↓reduceIte] at hf
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩))
      · intro w hw
        rcases Finset.mem_insert.mp hw with hwu | hwX
        · exact ⟨⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [f0, ↓reduceIte]⟩, hwu.symm⟩
        · have hwc := (Finset.mem_erase.mp hwX).1
          have hwX0 := (Finset.mem_erase.mp hwX).2
          have hwO : w ∈ otherAcc G c₀ iS H := mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hwX0).2.symm ▸ hX_er)
          have hwu : w ≠ u := fun h => hu_notA (h ▸ Finset.mem_union.mpr (Or.inl hwO))
          have hw_notH : w ∉ hs.Hcur := Finset.disjoint_left.mp hs.disj_otherAcc_Hcur hwO
          exact ⟨⟨w, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hwO))))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [f0, hwu, hwc, hw_notH, ↓reduceIte]; exact (Finset.mem_filter.mp hwX0).2⟩, rfl⟩
    have hu_notX : u ∉ (colorClass c₀ X).erase c := fun h =>
      hu_notA (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2.symm ▸ hX_er))))
    rw [hbij, Finset.card_insert_of_notMem hu_notX, Finset.card_erase_add_one hcX]
  have hf0_fiber_pure : ∀ Y ∈ ((accClasses G c₀ iS).erase H).erase X,
      (∀ z : ↥(A_new : Set V), f0 z = Y ↔ z.1 ∈ colorClass c₀ Y) ∧ (colorClass f0 Y).card = (colorClass c₀ Y).card := by
    intro Y hY
    have hYX := (Finset.mem_erase.mp hY).1
    have hY_erH := (Finset.mem_erase.mp hY).2
    have hYH := (Finset.mem_erase.mp hY_erH).1
    have hiff : ∀ z : ↥(A_new : Set V), f0 z = Y ↔ z.1 ∈ colorClass c₀ Y := by
      intro z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : z.1 = u
      · simp only [f0, h1, ↓reduceIte]
        exact ⟨fun h => False.elim (hYX h.symm), fun h => False.elim (hu_notA (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr (by rw [h]; exact hY_erH)))))⟩
      · by_cases h2 : z.1 = c
        · have hf0_c : f0 z = H := by dsimp only [f0]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
          rw [hf0_c]
          exact ⟨fun h => False.elim (hYH h.symm), fun h => False.elim (hYX (by rw [← h, h2]; exact (Finset.mem_filter.mp hcX).2))⟩
        · by_cases h3 : z.1 ∈ hs.Hcur
          · simp only [f0, h1, h2, h3, ↓reduceIte]
            exact ⟨fun h => False.elim (hYH h.symm), fun h => False.elim (Finset.disjoint_left.mp hs.disj_otherAcc_Hcur (mem_otherAcc_iff.mpr (h.symm ▸ hY_erH)) h3)⟩
          · simp only [f0, h1, h2, h3, ↓reduceIte]
    refine ⟨hiff, Finset.card_bij (fun z _ => z.1)
      (fun z hz => (hiff z).mp (Finset.mem_filter.mp hz).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun w hw => ⟨⟨w, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hw).2.symm ▸ hY_erH))))))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr hw⟩, rfl⟩)⟩
  have hf0_in_acc : ∀ z : ↥(A_new : Set V), f0 z ∈ accClasses G c₀ iS := by
    intro z
    by_cases h1 : z.1 = u
    · simp only [f0, h1, ↓reduceIte]; exact hXacc
    · by_cases h2 : z.1 = c
      · have hf0_c : f0 z = H := by dsimp only [f0]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
        rw [hf0_c]; exact hHacc
      · by_cases h3 : z.1 ∈ hs.Hcur
        · simp only [f0, h1, h2, h3, ↓reduceIte]; exact hHacc
        · simp only [f0, h1, h2, h3, ↓reduceIte]
          have hzA := (Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left h1
          exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp ((Finset.mem_union.mp hzA).resolve_right h3))).2
  -- Helper: assemble equal `r`-coloring from any proper `g : ↥(A_new : Set V) → Fin r` with all `acc₀` classes of size `s`!
  have hfinish : ∀ (g : ↥(A_new : Set V) → Fin r), IsProper (G.induce (A_new : Set V)) g →
      (∀ z, g z ∈ accClasses G c₀ iS) → (∀ U ∈ accClasses G c₀ iS, (colorClass g U).card = s) → False := by
    intro g hg_prop hg_acc hg_sz
    have hcompl : Finset.univ \ hs.Dcur.erase u = A_new := by
      dsimp only [A_new]; rw [hs.Acur_eq_compl_Dcur]; ext z
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert]
      by_cases hzu : z = u
      · subst hzu; simp
      · simp [hzu]
    have hcard_Du : (hs.Dcur.erase u).card = inaccCount G c₀ iS * s := by
      have h1 := Finset.card_erase_add_one huD
      have h2 := hs.card_Dcur; have h3 := (card_Aset_and_Bset hnear hfail).2; omega
    let fA : ↥(Finset.univ \ hs.Dcur.erase u : Finset V) → Fin r := fun z => g ⟨z.1, hcompl ▸ z.2⟩
    have hfA_card : ∀ U ∈ accClasses G c₀ iS, (Finset.univ.filter (fun z => fA z = U)).card = s := fun U hU => by
      have hbij : (Finset.univ.filter (fun z => fA z = U)).card = (colorClass g U).card :=
        Finset.card_bij (fun z _ => ⟨z.1, hcompl ▸ z.2⟩) (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
          (fun _ _ _ _ h => Subtype.ext (congrArg (fun q : ↥(A_new : Set V) => q.1) h))
          (fun q hq => ⟨⟨q.1, hcompl.symm ▸ q.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, Subtype.ext rfl⟩)
      rw [hbij, hg_sz U hU]
    exact hfail (equal_coloring_of_split hcard_Du hu_del fA (fun a b' hab hEq => hg_prop ⟨a.1, hcompl ▸ a.2⟩ ⟨b'.1, hcompl ▸ b'.2⟩ hab hEq) (fun z => hg_acc _) hfA_card)
  -- Case 1: `H = iS` — `f0` ALREADY has every class in `acc₀` of size `s`!
  by_cases hHS : H = iS
  · refine hfinish f0 hf0_prop hf0_in_acc (fun U hU => ?_)
    by_cases hUH : U = H
    · subst U; rw [hf0_fiber_H, hHS]; have := hnear.2.2.1; omega
    · by_cases hUX : U = X
      · subst U; rw [hf0_fiber_X]; exact hnear.2.2.2.2 X hXS hXL
      · rw [(hf0_fiber_pure U (Finset.mem_erase.mpr ⟨hUX, Finset.mem_erase.mpr ⟨hUH, hU⟩⟩)).2]
        exact hnear.2.2.2.2 U (fun h => hUH (h.trans hHS.symm))
          (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hU))
  -- Case 2: `H ≠ iS` — shift `H → U_next → ... → iS` avoiding `X` (`U_next ∈ (acc₀.erase H).erase X`)!
  have hreach_H_to_S : ReachesIn (G.induce (A_new : Set V)) f0 (accClasses G c₀ iS) H iS := by
    have htrans_f0 : ∀ {S_dom : Finset (Fin r)}, S_dom ⊆ ((accClasses G c₀ iS).erase H).erase X →
        ∀ {A B : Fin r}, ReachesIn G c₀ S_dom A B → ReachesIn (G.induce (A_new : Set V)) f0 (accClasses G c₀ iS) A B := by
      intro S_dom hS A B hr
      rcases hr with ⟨hA, hrt⟩
      refine ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hS hA)).2).2, ?_⟩
      induction hrt with
      | refl => exact .refl
      | tail _ hstep ih =>
        rcases hstep with ⟨h1, h2, ⟨w, hne, hcw, hmiss⟩⟩
        have hw1 : w ∈ colorClass c₀ _ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩
        have hwO : w ∈ otherAcc G c₀ iS H := mem_otherAcc_iff.mpr (hcw.symm ▸ (Finset.mem_erase.mp (hS h1)).2)
        let wA : ↥(A_new : Set V) := ⟨w, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hwO))))⟩
        have hfw : f0 wA = _ := (hf0_fiber_pure _ (hS h1)).1 wA |>.mpr hw1
        refine Relation.ReflTransGen.tail ih
          ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hS h1)).2).2,
           (Finset.mem_erase.mp (Finset.mem_erase.mp (hS h2)).2).2,
           ⟨wA, hne, hfw, fun z hz => hmiss z.1 ((hf0_fiber_pure _ (hS h2)).1 z |>.mp (Finset.mem_filter.mp hz).2)⟩⟩
    cases he with
    | terminal d =>
      obtain ⟨p_lst, hp_nd, hp_mem, hp_hd, hp_ls, hp_ch⟩ := exists_simple_path_of_reachesIn (d.hX_term.2.2 H hHacc hHneX)
      cases p_lst with
      | nil => simp at hp_hd
      | cons A rest =>
        simp only [List.head?_cons, Option.some.injEq] at hp_hd; subst A
        cases rest with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hp_ls; exact False.elim (hHS hp_ls)
        | cons U₁ rest' =>
          rw [List.isChain_cons_cons] at hp_ch
          rcases hp_ch.1 with ⟨w, hHU, hcw, hmiss⟩
          have hU1_erX := hp_mem U₁ (by simp)
          have hU1_pure : U₁ ∈ ((accClasses G c₀ iS).erase H).erase X :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hU1_erX).1, Finset.mem_erase.mpr ⟨hHU.symm, (Finset.mem_erase.mp hU1_erX).2⟩⟩
          have hw_notOut : w ∉ hs.OutH := fun h => by
            rcases hs.hOut_immov w h U₁ (Finset.mem_erase.mp hU1_pure).2 with ⟨z, hz, hadj⟩
            exact hmiss z hz hadj
          have hw_Hcur : w ∈ hs.Hcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩, hw_notOut⟩))
          let wA : ↥(A_new : Set V) := ⟨w, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hw_Hcur))))⟩
          have hfw : f0 wA = H := by
            have hwu : w ≠ u := fun h => hu_notA (h ▸ Finset.mem_union.mpr (Or.inr hw_Hcur))
            have hwc : w ≠ c := fun h => hc_notH (h ▸ hw_Hcur)
            simp [f0, wA, hwu, hwc, hw_Hcur]
          have hrest_pure : ∀ K ∈ U₁ :: rest', K ∈ ((accClasses G c₀ iS).erase H).erase X := fun K hK =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hp_mem K (List.mem_cons_of_mem _ hK))).1,
              Finset.mem_erase.mpr ⟨fun h => (List.nodup_cons.mp hp_nd).1 (h ▸ hK),
                (Finset.mem_erase.mp (hp_mem K (List.mem_cons_of_mem _ hK))).2⟩⟩
          exact reachesIn_trans
            (reachesIn_step hHacc (Finset.mem_erase.mp hU1_erX).2
              ⟨wA, hHU, hfw, fun z hz => hmiss z.1 ((hf0_fiber_pure U₁ hU1_pure).1 z |>.mp (Finset.mem_filter.mp hz).2)⟩)
            (htrans_f0 Finset.Subset.rfl (reachesIn_of_chain hrest_pure (by simp) (by simpa [List.getLast?_cons_cons] using hp_ls) hp_ch.2))
    | onlyExit d =>
      rcases d.hfull_exit hHS with ⟨⟨w_out, hw_out_mem, Z_out, hZ_out_mem, hw_out_miss⟩, hreach_out⟩
      have hSub_out : (accClasses G c₀ iS) \ insert H d.𝒰 ⊆ ((accClasses G c₀ iS).erase H).erase X := fun Y hY =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hY).2 (Finset.mem_insert.mpr (Or.inr (h ▸ d.hX_mem))),
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hY).2 (by rw [h]; exact Finset.mem_insert_self _ _), (Finset.mem_sdiff.mp hY).1⟩⟩
      have hZ_pure := hSub_out hZ_out_mem
      have hw_notOut : w_out ∉ hs.OutH := fun h => by
        rcases hs.hOut_immov w_out h Z_out (Finset.mem_erase.mp hZ_pure).2 with ⟨z, hz, hadj⟩
        exact hw_out_miss ⟨z, hz, hadj⟩
      have hw_Hcur : w_out ∈ hs.Hcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hw_out_mem, hw_notOut⟩))
      let wA : ↥(A_new : Set V) := ⟨w_out, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hw_Hcur))))⟩
      have hfw : f0 wA = H := by
        have hwu : w_out ≠ u := fun h => hu_notA (h ▸ Finset.mem_union.mpr (Or.inr hw_Hcur))
        have hwc : w_out ≠ c := fun h => hc_notH (h ▸ hw_Hcur)
        simp [f0, wA, hwu, hwc, hw_Hcur]
      exact reachesIn_trans
        (reachesIn_step hHacc (Finset.mem_erase.mp (Finset.mem_erase.mp hZ_pure).2).2
          ⟨wA, (Finset.mem_erase.mp (Finset.mem_erase.mp hZ_pure).2).1.symm, hfw,
            fun z hz hadj => hw_out_miss ⟨z.1, (hf0_fiber_pure Z_out hZ_pure).1 z |>.mp (Finset.mem_filter.mp hz).2, hadj⟩⟩)
        (htrans_f0 hSub_out (hreach_out Z_out hZ_out_mem))
  obtain ⟨q, hq_nd, hq_mem, hq_hd, hq_ls, hq_ch⟩ := exists_simple_path_of_reachesIn hreach_H_to_S
  obtain ⟨f1, hf1_prop, _, _, _, hf1_moved, _, hf1_sizes⟩ := shift_simple_path_keep_last hf0_prop hq_nd hq_hd hq_ls hq_ch
  refine hfinish f1 hf1_prop (fun z => ?_) (fun U hU => ?_)
  · by_cases hEq : f1 z = f0 z
    · rw [hEq]; exact hf0_in_acc z
    · exact hq_mem _ (hf1_moved z hEq).2.2
  · have hsz0 : ∀ K ∈ accClasses G c₀ iS, (colorClass f0 K).card =
        if K = H then s + 1 else if K = iS then s - 1 else s := by
      intro K hK
      by_cases hKH : K = H
      · subst K; simp only [↓reduceIte]; rw [hf0_fiber_H, hnear.2.2.2.2 H hHS hHL]
      · simp only [hKH, ↓reduceIte]
        by_cases hKX : K = X
        · subst K; simp only [hXS, ↓reduceIte]; rw [hf0_fiber_X, hnear.2.2.2.2 X hXS hXL]
        · rw [(hf0_fiber_pure K (Finset.mem_erase.mpr ⟨hKX, Finset.mem_erase.mpr ⟨hKH, hK⟩⟩)).2]
          by_cases hKS : K = iS
          · subst K; simp only [↓reduceIte]; have := hnear.2.2.1; omega
          · simp only [hKS, ↓reduceIte]
            exact hnear.2.2.2.2 K hKS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hK))
    rcases hf1_sizes hHS with ⟨hsH, hsS, hsOth⟩
    have hs0 := hsz0 U hU
    by_cases hUH : U = H
    · subst U; simp only [↓reduceIte] at hs0; omega
    · by_cases hUS : U = iS
      · subst U; simp only [hUH, ↓reduceIte] at hs0; have := hnear.2.2.1; omega
      · simp only [hUH, hUS, ↓reduceIte] at hs0; rw [hsOth U hUH hUS, hs0]

/-- **Operation 2 (`two_entrants_into_X`)**:
If `u, w ∈ hs.Dcur` (`u ≠ w`, `¬ G.Adj u w`) are BOTH solo at an originally immovable `c ∈ colorClass c₀ X`,
and `D' := insert c ((hs.Dcur.erase u).erase w)` balances into `b` equal classes, then `G` admits an
equal `r`-coloring (contradiction!)! -/
theorem HelperState.two_entrants_into_X (hs : HelperState G c₀ iS X H v he)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    {c u w : V} (hcX : c ∈ colorClass c₀ X) (hc_immov : ¬ IsMovable G c₀ iS c)
    (hc_meets_H : Meets G hs.Hcur c)
    (huD : u ∈ hs.Dcur) (hwD : w ∈ hs.Dcur) (huw_ne : u ≠ w) (huw_nadj : ¬ G.Adj u w)
    (hu_soloX : N_in G (colorClass c₀ X) u = {c}) (hw_soloX : N_in G (colorClass c₀ X) w = {c})
    (hbal : EquitablyColorableFin (G.induce ((insert c ((hs.Dcur.erase u).erase w) : Finset V) : Set V)) (inaccCount G c₀ iS)) :
    False := by
  have hHacc := he.hH_acc
  have hHneX := he.hH_ne_X
  have hXacc : X ∈ accClasses G c₀ iS := by
    cases he with
    | terminal d => exact d.hX_term.1
    | onlyExit d => exact (Finset.mem_erase.mp (d.h𝒰_sub d.hX_mem)).2
  have hX_er : X ∈ (accClasses G c₀ iS).erase H := Finset.mem_erase.mpr ⟨hHneX.symm, hXacc⟩
  have hXL : X ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hXacc)
  have hXS : X ≠ iS := by
    cases he with
    | terminal d => exact d.hX_term.2.1
    | onlyExit d => exact fun h => d.hS_not_mem (h ▸ d.hX_mem)
  let D_new : Finset V := insert c ((hs.Dcur.erase u).erase w)
  let A_new : Finset V := insert u (insert w (hs.Acur.erase c))
  have hc_inA : c ∈ hs.Acur := Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hcX).2.symm ▸ hX_er)))
  have hc_notD : c ∉ hs.Dcur := fun h => by rw [hs.Acur_eq_compl_Dcur] at hc_inA; exact (Finset.mem_sdiff.mp hc_inA).2 h
  have hu_notA : u ∉ hs.Acur := by rw [hs.Acur_eq_compl_Dcur]; simp [huD]
  have hw_notA : w ∉ hs.Acur := by rw [hs.Acur_eq_compl_Dcur]; simp [hwD]
  have hcompl : Finset.univ \ D_new = A_new := by
    dsimp only [D_new, A_new]; rw [hs.Acur_eq_compl_Dcur]
    ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    have hcu : u ≠ c := fun h => hc_notD (h ▸ huD)
    have hcw : w ≠ c := fun h => hc_notD (h ▸ hwD)
    by_cases hzu : z = u
    · subst hzu; simp [hcu]
    · by_cases hzw : z = w
      · subst hzw; simp [hzu, hcw]
      · by_cases hzc : z = c
        · subst hzc; simp [hzu, hzw]
        · simp [hzu, hzw, hzc]
  have hcard_Dnew : D_new.card = inaccCount G c₀ iS * s := by
    have h1 : c ∉ (hs.Dcur.erase u).erase w := fun h => hc_notD (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    have h2 := Finset.card_insert_of_notMem h1
    have h3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨huw_ne.symm, hwD⟩ : w ∈ hs.Dcur.erase u)
    have h4 := Finset.card_erase_add_one huD
    have h5 := hs.card_Dcur; have h6 := (card_Aset_and_Bset hnear hfail).2
    dsimp only [D_new]; omega
  -- Put `{u, w}` in `X` and remove `c`, leaving all other classes of `acc₀` untouched!
  let f0 : ↥(A_new : Set V) → Fin r := fun z =>
    if z.1 = u ∨ z.1 = w then X
    else if z.1 ∈ hs.Hcur then H
    else c₀ z.1
  have hf0_prop : IsProper (G.induce (A_new : Set V)) f0 := by
    intro a b' hab hEq
    have hcase : ∀ z : ↥(A_new : Set V),
        ((z.1 = u ∨ z.1 = w) ∧ f0 z = X) ∨
        (z.1 ∈ hs.Hcur ∧ f0 z = H) ∨
        (z.1 ≠ u ∧ z.1 ≠ w ∧ z.1 ≠ c ∧ z.1 ∉ hs.Hcur ∧ z.1 ∈ otherAcc G c₀ iS H ∧ f0 z = c₀ z.1) := by
      intro z
      by_cases h1 : z.1 = u ∨ z.1 = w
      · exact Or.inl ⟨h1, by simp [f0, h1]⟩
      · push Not at h1
        have hzA_er : z.1 ∈ hs.Acur.erase c :=
          ((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left h1.1 |> Finset.mem_insert.mp).resolve_left h1.2
        have hzc := (Finset.mem_erase.mp hzA_er).1
        have hzA := (Finset.mem_erase.mp hzA_er).2
        by_cases h3 : z.1 ∈ hs.Hcur
        · exact Or.inr (Or.inl ⟨h3, by simp [f0, h1.1, h1.2, h3]⟩)
        · exact Or.inr (Or.inr ⟨h1.1, h1.2, hzc, h3, (Finset.mem_union.mp hzA).resolve_right h3, by simp [f0, h1.1, h1.2, h3]⟩)
    have hmiss_Xer : ∀ q, (q = u ∨ q = w) → ∀ y ∈ colorClass c₀ X, y ≠ c → ¬ G.Adj q y := by
      intro q hq y hy hne hadj
      rcases hq with hqu | hqw
      · have hm : y ∈ N_in G (colorClass c₀ X) u := mem_N_in.mpr ⟨hqu ▸ hadj, hy⟩
        rw [hu_soloX] at hm; exact hne (Finset.mem_singleton.mp hm)
      · have hm : y ∈ N_in G (colorClass c₀ X) w := mem_N_in.mpr ⟨hqw ▸ hadj, hy⟩
        rw [hw_soloX] at hm; exact hne (Finset.mem_singleton.mp hm)
    rcases hcase a with ⟨ha_uw, hfa⟩ | ⟨ha_H, hfa⟩ | ⟨_, _, ha_nc, _, ha_O, hfa⟩ <;>
    rcases hcase b' with ⟨hb_uw, hfb⟩ | ⟨hb_H, hfb⟩ | ⟨_, _, hb_nc, _, hb_O, hfb⟩ <;>
    rw [hfa, hfb] at hEq
    · rcases ha_uw with ha | ha <;> rcases hb_uw with hb | hb
      · exact hab.ne (Subtype.ext (ha.trans hb.symm))
      · exact huw_nadj (ha ▸ hb ▸ hab)
      · exact huw_nadj (ha ▸ hb ▸ hab.symm)
      · exact hab.ne (Subtype.ext (ha.trans hb.symm))
    · exact hHneX.symm hEq
    · exact hmiss_Xer a.1 ha_uw b'.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩) hb_nc hab
    · exact hHneX hEq
    · exact hs.hH_indep a.1 ha_H b'.1 hb_H hab
    · exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp hb_O)).1 hEq.symm
    · exact hmiss_Xer b'.1 hb_uw a.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩) ha_nc hab.symm
    · exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp ha_O)).1 hEq
    · exact hnear.2.1 a.1 b'.1 hab hEq
  -- Fiber characterizations of `f0`:
  have hf0_H : ∀ z : ↥(A_new : Set V), f0 z = H ↔ z.1 ∈ hs.Hcur := by
    intro z
    by_cases h1 : z.1 = u ∨ z.1 = w
    · simp only [f0, h1, ↓reduceIte]
      refine ⟨fun h => False.elim (hHneX h.symm), fun hH => False.elim ?_⟩
      rcases h1 with hzu | hzw
      · exact hu_notA (hzu ▸ (Finset.mem_union.mpr (Or.inr hH) : z.1 ∈ hs.Acur))
      · exact hw_notA (hzw ▸ (Finset.mem_union.mpr (Or.inr hH) : z.1 ∈ hs.Acur))
    · by_cases h2 : z.1 ∈ hs.Hcur
      · simp [f0, h1, h2]
      · simp only [f0, h1, h2, ↓reduceIte, iff_false]
        push Not at h1
        have hzA := (Finset.mem_erase.mp (((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left h1.1 |> Finset.mem_insert.mp).resolve_left h1.2)).2
        exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp ((Finset.mem_union.mp hzA).resolve_right h2))).1
  have hf0_oth : ∀ Y ∈ ((accClasses G c₀ iS).erase H).erase X,
      ∀ z : ↥(A_new : Set V), f0 z = Y ↔ z.1 ∈ colorClass c₀ Y := by
    intro Y hY z
    have hYX := (Finset.mem_erase.mp hY).1
    have hY_er := (Finset.mem_erase.mp hY).2
    have hYH := (Finset.mem_erase.mp hY_er).1
    simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : z.1 = u ∨ z.1 = w
    · simp only [f0, h1, ↓reduceIte]
      refine ⟨fun h => False.elim (hYX h.symm), fun hY0 => False.elim ?_⟩
      have hzA : z.1 ∈ hs.Acur := Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr (hY0.symm ▸ hY_er)))
      rcases h1 with hzu | hzw
      · exact hu_notA (hzu ▸ hzA)
      · exact hw_notA (hzw ▸ hzA)
    · by_cases h2 : z.1 ∈ hs.Hcur
      · simp only [f0, h1, h2, ↓reduceIte]
        exact ⟨fun h => False.elim (hYH h.symm), fun hY0 => False.elim (Finset.disjoint_left.mp hs.disj_otherAcc_Hcur (mem_otherAcc_iff.mpr (hY0.symm ▸ hY_er)) h2)⟩
      · simp only [f0, h1, h2, ↓reduceIte]
  -- `X` STILL reaches `iS` in `acc₀` under `f0` (because `c` was immovable so the first step out of `X` survives,
  -- and any simple path `X → ... → iS` never re-enters `X`!)!
  have hX_reach : ReachesIn (G.induce (A_new : Set V)) f0 (accClasses G c₀ iS) X iS := by
    -- First build an auxiliary total coloring `c_aux : V → Fin r` agreeing with `c₀` on `acc₀.erase H` and `hs.Hcur` on `H`,
    -- apply `hs.acc_reach_iS`, extract a simple path `p` from `X` to `iS`, and lift `p` to `f0`!
    let c_aux : V → Fin r := fun z =>
      if z ∈ hs.Dcur then iL
      else if z ∈ hs.Hcur then H
      else c₀ z
    have haux_other : ∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_aux Y = colorClass c₀ Y := by
      intro Y hY; ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      have hYacc := (Finset.mem_erase.mp hY).2
      have hYH := (Finset.mem_erase.mp hY).1
      by_cases hzD : z ∈ hs.Dcur
      · simp only [c_aux, hzD, ↓reduceIte]
        exact ⟨fun h => False.elim ((Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hYacc)),
          fun hc0 => False.elim (by
            have hzA : z ∈ hs.Acur := Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr (hc0.symm ▸ hY)))
            rw [hs.Acur_eq_compl_Dcur] at hzA; exact (Finset.mem_sdiff.mp hzA).2 hzD)⟩
      · by_cases hzH : z ∈ hs.Hcur
        · simp only [c_aux, hzD, hzH, ↓reduceIte]
          exact ⟨fun h => False.elim (hYH h.symm),
            fun hc0 => False.elim (Finset.disjoint_left.mp hs.disj_otherAcc_Hcur (mem_otherAcc_iff.mpr (hc0.symm ▸ hY)) hzH)⟩
        · simp only [c_aux, hzD, hzH, ↓reduceIte]
    have haux_H : colorClass c_aux H = hs.Hcur := by
      ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hzD : z ∈ hs.Dcur
      · simp only [c_aux, hzD, ↓reduceIte]
        have hz_notH : z ∉ hs.Hcur := fun h => by
          have hzA : z ∈ hs.Acur := Finset.mem_union.mpr (Or.inr h)
          rw [hs.Acur_eq_compl_Dcur] at hzA; exact (Finset.mem_sdiff.mp hzA).2 hzD
        exact ⟨fun h => False.elim ((Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hHacc)),
          fun h => False.elim (hz_notH h)⟩
      · by_cases hzH : z ∈ hs.Hcur
        · simp [c_aux, hzD, hzH]
        · simp only [c_aux, hzD, hzH, ↓reduceIte, iff_false]
          have hzA : z ∈ hs.Acur := by rw [hs.Acur_eq_compl_Dcur]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzD⟩
          exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp ((Finset.mem_union.mp hzA).resolve_right hzH))).1
    obtain ⟨p, hp_nd, hp_mem, hp_hd, hp_ls, hp_ch⟩ := exists_simple_path_of_reachesIn (hs.acc_reach_iS haux_other haux_H X hXacc)
    -- Every step `A → B` on `p` has `B ≠ X` (because `p` is simple and starts at `X`!)!
    have hstep_lift : ∀ {A B : Fin r}, A ∈ accClasses G c₀ iS → B ∈ accClasses G c₀ iS → B ≠ X →
        MoveArc G c_aux A B → MoveArc (G.induce (A_new : Set V)) f0 A B := by
      intro A B hA hB hBX ⟨q, hAB, hcq, hmiss⟩
      have hq_in_auxA : q ∈ colorClass c_aux A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq⟩
      have hq_ne_c : q ≠ c := by
        intro hEq; subst hEq
        have hAX : A = X := by
          by_cases hAH : A = H
          · rw [hAH, haux_H] at hq_in_auxA; exact False.elim (Finset.disjoint_left.mp hs.disj_otherAcc_Hcur
              (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hcX).2.symm ▸ hX_er)) hq_in_auxA)
          · rw [haux_other A (Finset.mem_erase.mpr ⟨hAH, hA⟩)] at hq_in_auxA
            exact (Finset.mem_filter.mp hq_in_auxA).2.symm.trans (Finset.mem_filter.mp hcX).2
        subst hAX
        by_cases hBH : B = H
        · subst hBH; rw [haux_H] at hmiss
          rcases hc_meets_H with ⟨z, hzH, hcz⟩
          exact hmiss z hzH hcz
        · exact hc_immov ⟨(Finset.mem_filter.mp hcX).2.symm ▸ hXacc, B, hB, by rw [(Finset.mem_filter.mp hcX).2]; exact hAB.symm,
            fun z hz => hmiss z (by rw [haux_other B (Finset.mem_erase.mpr ⟨hBH, hB⟩)]; exact hz)⟩
      have hqA : q ∈ hs.Acur := by
        by_cases hAH : A = H
        · subst hAH; rw [haux_H] at hq_in_auxA; exact Finset.mem_union.mpr (Or.inr hq_in_auxA)
        · rw [haux_other A (Finset.mem_erase.mpr ⟨hAH, hA⟩)] at hq_in_auxA
          exact Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hq_in_auxA).2.symm ▸ Finset.mem_erase.mpr ⟨hAH, hA⟩)))
      have hq_new : q ∈ A_new :=
        Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hq_ne_c, hqA⟩))))
      have hfq : f0 ⟨q, hq_new⟩ = A := by
        have hqu : q ≠ u := fun h => hu_notA (h ▸ hqA)
        have hqw : q ≠ w := fun h => hw_notA (h ▸ hqA)
        by_cases hAH : A = H
        · subst hAH; rw [haux_H] at hq_in_auxA; exact (hf0_H ⟨q, hq_new⟩).mpr hq_in_auxA
        · rw [haux_other A (Finset.mem_erase.mpr ⟨hAH, hA⟩)] at hq_in_auxA
          have hq_notH : q ∉ hs.Hcur := Finset.disjoint_left.mp hs.disj_otherAcc_Hcur
            (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hq_in_auxA).2.symm ▸ Finset.mem_erase.mpr ⟨hAH, hA⟩))
          simp only [f0, hqu, hqw, hq_notH, ↓reduceIte, or_self]; exact (Finset.mem_filter.mp hq_in_auxA).2
      refine ⟨⟨q, hq_new⟩, hAB, hfq, fun z hz => ?_⟩
      have hfz := (Finset.mem_filter.mp hz).2
      by_cases hBH : B = H
      · subst hBH
        exact hmiss z.1 (by rw [haux_H]; exact (hf0_H z).mp hfz)
      · exact hmiss z.1 (by
          rw [haux_other B (Finset.mem_erase.mpr ⟨hBH, hB⟩)]
          exact (hf0_oth B (Finset.mem_erase.mpr ⟨hBX, Finset.mem_erase.mpr ⟨hBH, hB⟩⟩) z).mp hfz)
    -- Lift the simple path `p` (starting at `X`, ending at `iS`) step by step!
    cases p with
    | nil => simp at hp_hd
    | cons A₀ rest =>
      simp only [List.head?_cons, Option.some.injEq] at hp_hd; subst A₀
      have hX_not_rest : X ∉ rest := (List.nodup_cons.mp hp_nd).1
      have hlift_chain : ∀ (cur : Fin r) (l : List (Fin r)),
          cur ∈ accClasses G c₀ iS →
          (∀ K ∈ l, K ∈ accClasses G c₀ iS) →
          X ∉ l →
          (cur :: l).IsChain (MoveArc G c_aux) →
          (cur :: l).getLast? = some iS →
          ReachesIn (G.induce (A_new : Set V)) f0 (accClasses G c₀ iS) cur iS := by
        intro cur l; induction l generalizing cur with
        | nil =>
          intro hcur _ _ _ hls
          simp only [List.getLast?_singleton, Option.some.injEq] at hls
          subst hls; exact reachesIn_refl hcur
        | cons nxt tail ih =>
          intro hcur hl_mem hXn hch hls
          rw [List.isChain_cons_cons] at hch
          have hnxt_acc : nxt ∈ accClasses G c₀ iS := hl_mem nxt (by simp)
          have hnxt_neX : nxt ≠ X := fun h => hXn (by simp [h])
          exact reachesIn_trans
            (reachesIn_step hcur hnxt_acc (hstep_lift hcur hnxt_acc hnxt_neX hch.1))
            (ih nxt hnxt_acc (fun K hK => hl_mem K (List.mem_cons_of_mem _ hK))
              (fun h => hXn (List.mem_cons_of_mem _ h)) hch.2 (by simpa [List.getLast?_cons_cons] using hls))
      exact hlift_chain X rest hXacc (fun K hK => hp_mem K (List.mem_cons_of_mem _ hK)) hX_not_rest hp_ch hp_ls
  -- Compute fiber sizes of `f0`: `X` has `s + 1`, `iS` has `s - 1`, all other `Y ∈ acc₀` have `s`!
  have hf0_in_acc : ∀ z : ↥(A_new : Set V), f0 z ∈ accClasses G c₀ iS := by
    intro z
    by_cases h1 : z.1 = u ∨ z.1 = w
    · simp [f0, h1, hXacc]
    · by_cases h2 : z.1 ∈ hs.Hcur
      · simp [f0, h1, h2, hHacc]
      · simp only [f0, h1, h2, ↓reduceIte]
        push Not at h1
        have hzA := (Finset.mem_erase.mp (((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left h1.1 |> Finset.mem_insert.mp).resolve_left h1.2)).2
        exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp ((Finset.mem_union.mp hzA).resolve_right h2))).2
  have hf0_sz_H : (colorClass f0 H).card = (colorClass c₀ H).card := by
    have hbij : (colorClass f0 H).card = hs.Hcur.card :=
      Finset.card_bij (fun z _ => z.1) (fun z hz => (hf0_H z).mp (Finset.mem_filter.mp hz).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun y hy => by
          have hy_nc : y ≠ c := fun h => Finset.disjoint_left.mp hs.disj_otherAcc_Hcur
            (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hcX).2.symm ▸ hX_er)) (h ▸ hy)
          have hyA : y ∈ A_new := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
            (Finset.mem_erase.mpr ⟨hy_nc, Finset.mem_union.mpr (Or.inr hy)⟩))))
          exact ⟨⟨y, hyA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf0_H ⟨y, hyA⟩).mpr hy⟩, rfl⟩)
    rw [hbij, hs.card_Hcur]
  have hf0_sz_oth : ∀ Y ∈ ((accClasses G c₀ iS).erase H).erase X,
      (colorClass f0 Y).card = (colorClass c₀ Y).card := fun Y hY =>
    Finset.card_bij (fun z _ => z.1)
      (fun z hz => (hf0_oth Y hY z).mp (Finset.mem_filter.mp hz).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun y hy => by
        have hYX := (Finset.mem_erase.mp hY).1
        have hY_er := (Finset.mem_erase.mp hY).2
        have hy_nc : y ≠ c := fun h => hYX ((Finset.mem_filter.mp hy).2.symm.trans (h ▸ (Finset.mem_filter.mp hcX).2))
        have hyA : y ∈ A_new := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_erase.mpr ⟨hy_nc, Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hy).2.symm ▸ hY_er)))⟩))))
        exact ⟨⟨y, hyA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf0_oth Y hY ⟨y, hyA⟩).mpr hy⟩, rfl⟩)
  have hf0_sz_X : (colorClass f0 X).card = s + 1 := by
    have hbij : (colorClass f0 X).card = (insert u (insert w ((colorClass c₀ X).erase c))).card := by
      refine Finset.card_bij (fun z _ => z.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro z hz
        have hfz := (Finset.mem_filter.mp hz).2
        by_cases h1 : z.1 = u
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · by_cases h2 : z.1 = w
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h2)))
          · have h12 : ¬ (z.1 = u ∨ z.1 = w) := by tauto
            by_cases h3 : z.1 ∈ hs.Hcur
            · simp [f0, h12, h3] at hfz; exact False.elim (hHneX hfz)
            · simp only [f0, h12, h3, ↓reduceIte] at hfz
              have hzc := (Finset.mem_erase.mp (((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left h1 |> Finset.mem_insert.mp).resolve_left h2)).1
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hzc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩⟩))))
      · intro y hy
        rcases Finset.mem_insert.mp hy with hyu | hy1
        · exact ⟨⟨u, Finset.mem_insert_self _ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [f0, true_or, ↓reduceIte]⟩, hyu.symm⟩
        · rcases Finset.mem_insert.mp hy1 with hyw | hy2
          · exact ⟨⟨w, Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [f0, or_true, ↓reduceIte]⟩, hyw.symm⟩
          · have hyc := (Finset.mem_erase.mp hy2).1
            have hyX := (Finset.mem_erase.mp hy2).2
            have hyO : y ∈ otherAcc G c₀ iS H := mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hyX).2.symm ▸ hX_er)
            have hyu : y ≠ u := fun h => hu_notA (h ▸ Finset.mem_union.mpr (Or.inl hyO))
            have hyw : y ≠ w := fun h => hw_notA (h ▸ Finset.mem_union.mpr (Or.inl hyO))
            have hy_notH : y ∉ hs.Hcur := Finset.disjoint_left.mp hs.disj_otherAcc_Hcur hyO
            have hyA : y ∈ A_new := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
              (Finset.mem_erase.mpr ⟨hyc, Finset.mem_union.mpr (Or.inl hyO)⟩))))
            exact ⟨⟨y, hyA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [f0, hyu, hyw, hy_notH, ↓reduceIte, or_self]; exact (Finset.mem_filter.mp hyX).2⟩, rfl⟩
    have hw_notX : w ∉ (colorClass c₀ X).erase c := fun h =>
      hw_notA (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2.symm ▸ hX_er))))
    have hu_notX : u ∉ insert w ((colorClass c₀ X).erase c) := fun h => by
      rcases Finset.mem_insert.mp h with huw | h'
      · exact huw_ne huw
      · exact hu_notA (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (Finset.mem_erase.mp h').2).2.symm ▸ hX_er))))
    rw [hbij, Finset.card_insert_of_notMem hu_notX, Finset.card_insert_of_notMem hw_notX]
    have h1 := Finset.card_erase_add_one hcX
    have h2 := hnear.2.2.2.2 X hXS hXL
    omega
  -- Shift along a simple path `q` from `X` to `iS` in `f0`, obtaining all classes in `acc₀` of size `s`!
  obtain ⟨q, hq_nd, hq_mem, hq_hd, hq_ls, hq_ch⟩ := exists_simple_path_of_reachesIn hX_reach
  obtain ⟨f1, hf1_prop, _, _, _, hf1_moved, _, hf1_sizes⟩ := shift_simple_path_keep_last hf0_prop hq_nd hq_hd hq_ls hq_ch
  let fA : ↥(Finset.univ \ D_new : Finset V) → Fin r := fun z => f1 ⟨z.1, hcompl ▸ z.2⟩
  refine hfail (equal_coloring_of_split hcard_Dnew hbal fA (fun a b' hab hEq => hf1_prop ⟨a.1, hcompl ▸ a.2⟩ ⟨b'.1, hcompl ▸ b'.2⟩ hab hEq) (fun z => ?_) (fun U hU => ?_))
  · by_cases hEq : f1 ⟨z.1, hcompl ▸ z.2⟩ = f0 ⟨z.1, hcompl ▸ z.2⟩
    · change f1 ⟨z.1, hcompl ▸ z.2⟩ ∈ accClasses G c₀ iS; rw [hEq]; exact hf0_in_acc _
    · exact hq_mem _ (hf1_moved _ hEq).2.2
  · have hbij : (Finset.univ.filter (fun z => fA z = U)).card = (colorClass f1 U).card :=
      Finset.card_bij (fun z _ => ⟨z.1, hcompl ▸ z.2⟩) (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun q : ↥(A_new : Set V) => q.1) h))
        (fun q hq => ⟨⟨q.1, hcompl.symm ▸ q.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, Subtype.ext rfl⟩)
    rw [hbij]
    have hsz0 : (colorClass f0 U).card = if U = X then s + 1 else if U = iS then s - 1 else s := by
      by_cases hUX : U = X
      · subst U; simp [hf0_sz_X]
      · simp only [hUX, ↓reduceIte]
        have hUL : U ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hU)
        by_cases hUH : U = H
        · subst U; rw [hf0_sz_H]
          by_cases hHS : H = iS
          · subst hHS; simp only [↓reduceIte]; have := hnear.2.2.1; omega
          · simp only [hHS, ↓reduceIte]; exact hnear.2.2.2.2 H hHS hUL
        · rw [hf0_sz_oth U (Finset.mem_erase.mpr ⟨hUX, Finset.mem_erase.mpr ⟨hUH, hU⟩⟩)]
          by_cases hUS : U = iS
          · subst U; simp only [↓reduceIte]; have := hnear.2.2.1; omega
          · simp only [hUS, ↓reduceIte]; exact hnear.2.2.2.2 U hUS hUL
    rcases hf1_sizes hXS with ⟨hsX, hsS, hsOth⟩
    by_cases hUX : U = X
    · subst U; simp only [↓reduceIte] at hsz0; omega
    · by_cases hUS : U = iS
      · subst U; simp only [hUX, ↓reduceIte] at hsz0; have := hnear.2.2.1; omega
      · simp only [hUX, hUS, ↓reduceIte] at hsz0; rw [hsOth U hUX hUS, hsz0]

/-- Helper: in any `HelperState hs` at `b = 2`, a regular originally-immovable center `c ∈ colorClass c₀ X`
that meets `hs.Hcur` has at most 3 neighbors in `hs.Dcur`! -/
lemma HelperState.degIn_Dcur_le_three_of_immov_reg (hs : HelperState G c₀ iS X H v he)
    (hb_eq : inaccCount G c₀ iS = 2)
    {c : V} (hcX : c ∈ colorClass c₀ X) (hc_immov : ¬ IsMovable G c₀ iS c)
    (hc_reg : IsRegular G r c) (hc_meets_H : Meets G hs.Hcur c) :
    degIn G hs.Dcur c ≤ 3 := by
  have hHacc := he.hH_acc
  have hHneX := he.hH_ne_X
  have hXacc : X ∈ accClasses G c₀ iS := by
    cases he with
    | terminal d => exact d.hX_term.1
    | onlyExit d => exact (Finset.mem_erase.mp (d.h𝒰_sub d.hX_mem)).2
  let S_oth := ((accClasses G c₀ iS).erase H).erase X
  have hc_meets_S : ∀ Y ∈ S_oth, 1 ≤ (N_in G (colorClass c₀ Y) c).card := by
    intro Y hY
    by_contra h0; push Not at h0
    have hmiss : ∀ z ∈ colorClass c₀ Y, ¬ G.Adj c z := fun z hz hadj => by
      have := Finset.card_pos.mpr ⟨z, mem_N_in.mpr ⟨hadj, hz⟩⟩; omega
    have hYX := (Finset.mem_erase.mp hY).1
    have hYacc := (Finset.mem_erase.mp (Finset.mem_erase.mp hY).2).2
    exact hc_immov ⟨(Finset.mem_filter.mp hcX).2.symm ▸ hXacc, Y, hYacc, by rw [(Finset.mem_filter.mp hcX).2]; exact hYX, hmiss⟩
  have hdisj_S : Set.PairwiseDisjoint (S_oth : Set (Fin r)) (fun Y => N_in G (colorClass c₀ Y) c) := by
    intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro q h1 h2
    exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
  let NS := S_oth.biUnion (fun Y => N_in G (colorClass c₀ Y) c)
  have hNS_sub : NS ⊆ otherAcc G c₀ iS H := fun q hq => by
    rcases Finset.mem_biUnion.mp hq with ⟨Y, hY, hqY⟩
    exact mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2.symm ▸ (Finset.mem_erase.mp hY).2)
  have hdisj_SH : Disjoint NS (N_in G hs.Hcur c) :=
    Finset.disjoint_left.mpr (fun q h1 h2 => Finset.disjoint_left.mp hs.disj_otherAcc_Hcur (hNS_sub h1) (mem_N_in.mp h2).2)
  have hdisj_AD : Disjoint hs.Acur hs.Dcur := by rw [hs.Acur_eq_compl_Dcur]; exact Finset.sdiff_disjoint
  have hdisj_SHD : Disjoint (NS ∪ N_in G hs.Hcur c) (N_in G hs.Dcur c) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have hqA : q ∈ hs.Acur := by
      rcases Finset.mem_union.mp h1 with hS | hH
      · exact Finset.mem_union.mpr (Or.inl (hNS_sub hS))
      · exact Finset.mem_union.mpr (Or.inr (mem_N_in.mp hH).2)
    exact Finset.disjoint_left.mp hdisj_AD hqA (mem_N_in.mp h2).2
  have hsubN : (NS ∪ N_in G hs.Hcur c) ∪ N_in G hs.Dcur c ⊆ G.neighborFinset c := by
    intro q hq; rcases Finset.mem_union.mp hq with h1 | hD
    · rcases Finset.mem_union.mp h1 with hS | hH
      · rcases Finset.mem_biUnion.mp hS with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset c q).mpr (mem_N_in.mp hqY).1
      · exact (G.mem_neighborFinset c q).mpr (mem_N_in.mp hH).1
    · exact (G.mem_neighborFinset c q).mpr (mem_N_in.mp hD).1
  have hcard_le := Finset.card_le_card hsubN
  rw [Finset.card_union_of_disjoint hdisj_SHD, Finset.card_union_of_disjoint hdisj_SH,
    Finset.card_biUnion hdisj_S, SimpleGraph.card_neighborFinset_eq_degree] at hcard_le
  have hS_card : S_oth.card = accCount G c₀ iS - 2 := by
    dsimp only [S_oth]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hHneX.symm, hXacc⟩),
      Finset.card_erase_of_mem hHacc]; rfl
  have hNS_lb : accCount G c₀ iS - 2 ≤ ∑ Y ∈ S_oth, (N_in G (colorClass c₀ Y) c).card := by
    calc accCount G c₀ iS - 2 = ∑ _Y ∈ S_oth, 1 := by simp [hS_card]
      _ ≤ _ := Finset.sum_le_sum hc_meets_S
  have hNH_lb : 1 ≤ (N_in G hs.Hcur c).card := by
    rcases hc_meets_H with ⟨z, hzH, hcz⟩; exact Finset.card_pos.mpr ⟨z, mem_N_in.mpr ⟨hcz, hzH⟩⟩
  have ha_ge2 : 2 ≤ accCount G c₀ iS := by
    have h1 := Finset.card_le_card (show ({H, X} : Finset (Fin r)) ⊆ accClasses G c₀ iS from
      Finset.insert_subset_iff.mpr ⟨hHacc, Finset.singleton_subset_iff.mpr hXacc⟩)
    rw [Finset.card_pair hHneX] at h1; exact h1
  have hr := accCount_add_inaccCount G c₀ iS
  unfold IsRegular at hc_reg; unfold degIn; omega

/-- **Section 9.1 Third-Solo Lemma (`third_solo_adj`)**:
At `b = 2`, if `c ∈ colorClass c₀ X` is originally immovable and regular, `u ∈ B₀ ∩ hs.Dcur` is an
original solo at `c` (and in all `Y ∈ acc₀.erase H`) and deletable in `hs.Dcur`, `u' ∈ hs.Dcur` (`u' ≠ u`)
sees `c`, and `w ∈ hs.Dcur` (`w ≠ u, w ≠ u'`) is a third current solo at `c`, then **`G.Adj w u`**! -/
theorem HelperState.third_solo_adj (hs : HelperState G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G) (hmax : HasMaxAccess G r s c₀ iS iL)
    (hb_eq : inaccCount G c₀ iS = 2) (hsurv : hs.SurvivesXSwap)
    {c u u' w : V} (hcX : c ∈ colorClass c₀ X) (hc_immov : ¬ IsMovable G c₀ iS c)
    (hc_reg : IsRegular G r c)
    (huB : u ∈ Bset G c₀ iS) (huD : u ∈ hs.Dcur)
    (hu_solo_all : ∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) u).card = 1)
    (hu_soloX : N_in G (colorClass c₀ X) u = {c})
    (hu_del : EquitablyColorableFin (G.induce (hs.Dcur.erase u : Set V)) (inaccCount G c₀ iS))
    (hu'D : u' ∈ hs.Dcur) (hu'_ne : u' ≠ u) (hu'_c : G.Adj u' c)
    (hwD : w ∈ hs.Dcur) (hw_ne_u : w ≠ u) (hw_ne_u' : w ≠ u')
    (hw_soloX : N_in G (colorClass c₀ X) w = {c}) :
    G.Adj w u := by
  by_contra h_nadj
  have hnear := hmax.1
  have hHacc := he.hH_acc
  have hHneX := he.hH_ne_X
  have hXacc : X ∈ accClasses G c₀ iS := by
    cases he with
    | terminal d => exact d.hX_term.1
    | onlyExit d => exact (Finset.mem_erase.mp (d.h𝒰_sub d.hX_mem)).2
  have hX_er : X ∈ (accClasses G c₀ iS).erase H := Finset.mem_erase.mpr ⟨hHneX.symm, hXacc⟩
  have hXL : X ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hmin.hfail)).2 (h ▸ hXacc)
  have hXS : X ≠ iS := by
    cases he with
    | terminal d => exact d.hX_term.2.1
    | onlyExit d => exact fun h => d.hS_not_mem (h ▸ d.hX_mem)
  have hc_meets_H : Meets G hs.Hcur c :=
    hs.center_meets_Hcur_of_deletable_solo hnear hmin.hfail hcX huD hu_soloX hu_del
  -- Deduce `N_in G hs.Dcur c = {u, u', w}`!
  have huc : G.Adj c u := (mem_N_in.mp (by rw [hu_soloX]; exact Finset.mem_singleton_self c)).1.symm
  have hwc : G.Adj c w := (mem_N_in.mp (by rw [hw_soloX]; exact Finset.mem_singleton_self c)).1.symm
  have hN_c_eq : N_in G hs.Dcur c = {u, u', w} := by
    have hsub : ({u, u', w} : Finset V) ⊆ N_in G hs.Dcur c := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact mem_N_in.mpr ⟨huc, huD⟩
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact mem_N_in.mpr ⟨hu'_c.symm, hu'D⟩
        · rw [Finset.mem_singleton.mp hz2]; exact mem_N_in.mpr ⟨hwc, hwD⟩
    have hcard3 : ({u, u', w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu'_ne.symm, hw_ne_u.symm]),
        Finset.card_pair hw_ne_u'.symm]
    have hle3 : (N_in G hs.Dcur c).card ≤ 3 := hs.degIn_Dcur_le_three_of_immov_reg hb_eq hcX hc_immov hc_reg hc_meets_H
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Unpack an equal 2-coloring `g : ↥(hs.Dcur.erase u : Set V) → Fin 2` of `hs.Dcur.erase u` (both classes size `s`)!
  have hu_del2 : EquitablyColorableFin (G.induce (hs.Dcur.erase u : Set V)) 2 := hb_eq ▸ hu_del
  have hcard_Du : Fintype.card ↥(hs.Dcur.erase u : Set V) = 2 * s := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    have h1 := Finset.card_erase_add_one huD
    have h2 := hs.card_Dcur; have h3 := (card_Aset_and_Bset hnear hmin.hfail).2
    rw [hb_eq] at h3; omega
  rcases hu_del2 with ⟨g, hg_eq⟩
  have hg_equal := isEqualColoring_of_equitablyColorableFin (by omega : 0 < 2) hcard_Du (s := s) hg_eq
  let u'S : ↥(hs.Dcur.erase u : Set V) := ⟨u', Finset.mem_erase.mpr ⟨hu'_ne, hu'D⟩⟩
  let wS : ↥(hs.Dcur.erase u : Set V) := ⟨w, Finset.mem_erase.mpr ⟨hw_ne_u, hwD⟩⟩
  by_cases hsame : g u'S = g wS
  · -- Case 1: `g u'S = g wS` → `c` misses the OTHER color class `j₀` of `g`, giving strictly greater access!
    let j₁ : Fin 2 := g u'S
    let j₀ : Fin 2 := if j₁ = 0 then 1 else 0
    have hj_ne : j₀ ≠ j₁ := fin2_other_ne j₁
    have hj_all : ∀ k : Fin 2, k = j₁ ∨ k = j₀ := fin2_cases_other j₁
    -- Pick the two distinct inaccessible colors `i₁ = iL` and `i₀ ∈ (inaccClasses G c₀ iS).erase iL`!
    have hiL_in : iL ∈ inaccClasses G c₀ iS := surplus_mem_inaccClasses hnear hmin.hfail
    obtain ⟨i₀, hi₀_er⟩ := Finset.card_pos.mp (show 0 < ((inaccClasses G c₀ iS).erase iL).card by
      have := Finset.card_erase_add_one hiL_in; change (inaccClasses G c₀ iS).card = 2 at hb_eq; omega)
    have hi₀_ne_L : i₀ ≠ iL := (Finset.mem_erase.mp hi₀_er).1
    have hi₀_in : i₀ ∈ inaccClasses G c₀ iS := (Finset.mem_erase.mp hi₀_er).2
    have hi₀_notAcc : i₀ ∉ accClasses G c₀ iS := (Finset.mem_sdiff.mp hi₀_in).2
    have hiL_notAcc : iL ∉ accClasses G c₀ iS := (Finset.mem_sdiff.mp hiL_in).2
    have hinacc_eq : inaccClasses G c₀ iS = {i₀, iL} := by
      refine (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hi₀_in, Finset.singleton_subset_iff.mpr hiL_in⟩) ?_).symm
      rw [Finset.card_pair hi₀_ne_L]
      change (inaccClasses G c₀ iS).card = 2 at hb_eq; omega
    have hc_inA : c ∈ hs.Acur := Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hcX).2.symm ▸ hX_er)))
    have hc_notD : c ∉ hs.Dcur := fun h => by rw [hs.Acur_eq_compl_Dcur] at hc_inA; exact (Finset.mem_sdiff.mp hc_inA).2 h
    have hc_notH : c ∉ hs.Hcur := Finset.disjoint_left.mp hs.disj_otherAcc_Hcur
      (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hcX).2.symm ▸ hX_er))
    have hu_notA : u ∉ hs.Acur := by rw [hs.Acur_eq_compl_Dcur]; simp [huD]
    let c' : V → Fin r := fun z =>
      if z = u then X
      else if z = c then iL
      else if z ∈ hs.Hcur then H
      else if hz : z ∈ hs.Dcur.erase u then (if g ⟨z, hz⟩ = j₁ then i₀ else iL)
      else c₀ z
    -- Characterize every vertex under `c'`:
    have hc'_case : ∀ z : V,
        (z = u ∧ c' z = X) ∨
        (z = c ∧ c' z = iL) ∨
        (z ∈ hs.Hcur ∧ c' z = H) ∨
        (∃ hz : z ∈ hs.Dcur.erase u, g ⟨z, hz⟩ = j₁ ∧ c' z = i₀) ∨
        (∃ hz : z ∈ hs.Dcur.erase u, g ⟨z, hz⟩ = j₀ ∧ c' z = iL) ∨
        (z ≠ u ∧ z ≠ c ∧ z ∉ hs.Hcur ∧ z ∉ hs.Dcur ∧ z ∈ otherAcc G c₀ iS H ∧ c' z = c₀ z) := by
      intro z
      by_cases h1 : z = u
      · exact Or.inl ⟨h1, by simp only [c', h1, ↓reduceIte]⟩
      · by_cases h2 : z = c
        · exact Or.inr (Or.inl ⟨h2, by dsimp only [c']; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]⟩)
        · by_cases h3 : z ∈ hs.Hcur
          · exact Or.inr (Or.inr (Or.inl ⟨h3, by simp only [c', h1, h2, h3, ↓reduceIte]⟩))
          · by_cases h4 : z ∈ hs.Dcur.erase u
            · rcases hj_all (g ⟨z, h4⟩) with hg1 | hg0
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hg1, by simp only [c', h1, h2, h3, h4, hg1, ↓reduceDIte, ↓reduceIte]⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hg0, by simp only [c', h1, h2, h3, h4, hg0, hj_ne, ↓reduceDIte, ↓reduceIte]⟩))))
            · have hz_notD : z ∉ hs.Dcur := fun h => h4 (Finset.mem_erase.mpr ⟨h1, h⟩)
              have hzA : z ∈ hs.Acur := by rw [hs.Acur_eq_compl_Dcur]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_notD⟩
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨h1, h2, h3, hz_notD, (Finset.mem_union.mp hzA).resolve_right h3, by simp only [c', h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]⟩))))
    have hc'_prop : IsProper G c' := by
      intro a b' hab hEq
      have hu_miss_Xer : ∀ y ∈ colorClass c₀ X, y ≠ c → ¬ G.Adj u y := fun y hy hne hadj => by
        have hm : y ∈ N_in G (colorClass c₀ X) u := mem_N_in.mpr ⟨hadj, hy⟩
        rw [hu_soloX] at hm; exact hne (Finset.mem_singleton.mp hm)
      have hc_miss_j0 : ∀ z (hz : z ∈ hs.Dcur.erase u), g ⟨z, hz⟩ = j₀ → ¬ G.Adj c z := fun z hz hg0 hadj => by
        have hm : z ∈ N_in G hs.Dcur c := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hz).2⟩
        rw [hN_c_eq] at hm
        rcases Finset.mem_insert.mp hm with rfl | hm1
        · exact (Finset.mem_erase.mp hz).1 rfl
        · rcases Finset.mem_insert.mp hm1 with rfl | hm2
          · exact hj_ne (hg0.symm.trans rfl)
          · have hwz : z = w := Finset.mem_singleton.mp hm2
            have hsub : (⟨z, hz⟩ : ↥(hs.Dcur.erase u : Set V)) = wS := Subtype.ext hwz
            rw [hsub] at hg0; exact hj_ne (hg0.symm.trans hsame.symm)
      have hH_ne_L : H ≠ iL := fun h => hiL_notAcc (h ▸ hHacc)
      have hH_ne_0 : H ≠ i₀ := fun h => hi₀_notAcc (h ▸ hHacc)
      have hX_ne_0 : X ≠ i₀ := fun h => hi₀_notAcc (h ▸ hXacc)
      have hO_ne_L : ∀ y ∈ otherAcc G c₀ iS H, c₀ y ≠ iL := fun y hy h => hiL_notAcc (h ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hy)).2)
      have hO_ne_0 : ∀ y ∈ otherAcc G c₀ iS H, c₀ y ≠ i₀ := fun y hy h => hi₀_notAcc (h ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hy)).2)
      have hO_ne_H : ∀ y ∈ otherAcc G c₀ iS H, c₀ y ≠ H := fun y hy => (Finset.mem_erase.mp (mem_otherAcc_iff.mp hy)).1
      rcases hc'_case a with ⟨ha_u, hfa⟩ | ⟨ha_c, hfa⟩ | ⟨ha_H, hfa⟩ | ⟨ha_D, hga, hfa⟩ | ⟨ha_D, hga, hfa⟩ | ⟨_, ha_nc, _, _, ha_O, hfa⟩ <;>
      rcases hc'_case b' with ⟨hb_u, hfb⟩ | ⟨hb_c, hfb⟩ | ⟨hb_H, hfb⟩ | ⟨hb_D, hgb, hfb⟩ | ⟨hb_D, hgb, hfb⟩ | ⟨_, hb_nc, _, _, hb_O, hfb⟩ <;>
      rw [hfa, hfb] at hEq
      · exact hab.ne (ha_u.trans hb_u.symm)
      · exact hXL hEq
      · exact hHneX.symm hEq
      · exact hX_ne_0 hEq
      · exact hXL hEq
      · exact hu_miss_Xer b' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩) hb_nc (ha_u ▸ hab)
      · exact hXL hEq.symm
      · exact hab.ne (ha_c.trans hb_c.symm)
      · exact hH_ne_L hEq.symm
      · exact hi₀_ne_L hEq.symm
      · exact hc_miss_j0 b' hb_D hgb (ha_c ▸ hab)
      · exact hO_ne_L b' hb_O hEq.symm
      · exact hHneX hEq
      · exact hH_ne_L hEq
      · exact hs.hH_indep a ha_H b' hb_H hab
      · exact hH_ne_0 hEq
      · exact hH_ne_L hEq
      · exact hO_ne_H b' hb_O hEq.symm
      · exact hX_ne_0 hEq.symm
      · exact hi₀_ne_L hEq
      · exact hH_ne_0 hEq.symm
      · exact hg_equal.1 ⟨a, ha_D⟩ ⟨b', hb_D⟩ hab (hga.trans hgb.symm)
      · exact hi₀_ne_L hEq
      · exact hO_ne_0 b' hb_O hEq.symm
      · exact hXL hEq.symm
      · exact hc_miss_j0 a ha_D hga (hb_c ▸ hab.symm)
      · exact hH_ne_L hEq.symm
      · exact hi₀_ne_L hEq.symm
      · exact hg_equal.1 ⟨a, ha_D⟩ ⟨b', hb_D⟩ hab (hga.trans hgb.symm)
      · exact hO_ne_L b' hb_O hEq.symm
      · exact hu_miss_Xer a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩) ha_nc (hb_u ▸ hab.symm)
      · exact hO_ne_L a ha_O hEq
      · exact hO_ne_H a ha_O hEq
      · exact hO_ne_0 a ha_O hEq
      · exact hO_ne_L a ha_O hEq
      · exact hnear.2.1 a b' hab hEq
    -- Fiber identities for `c'`:
    have hc'_H : colorClass c' H = hs.Hcur := by
      ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hc'_case z with ⟨rfl, hfz⟩ | ⟨rfl, hfz⟩ | ⟨hzH, hfz⟩ | ⟨hzD, _, hfz⟩ | ⟨hzD, _, hfz⟩ | ⟨_, _, hz_nH, _, hzO, hfz⟩
      · exact ⟨fun h => False.elim (hHneX (hfz.symm.trans h).symm), fun h => False.elim (hu_notA (Finset.mem_union.mpr (Or.inr h)))⟩
      · exact ⟨fun h => False.elim (hiL_notAcc ((hfz.symm.trans h) ▸ hHacc)), fun h => False.elim (hc_notH h)⟩
      · exact ⟨fun _ => hzH, fun _ => hfz⟩
      · exact ⟨fun h => False.elim (hi₀_notAcc ((hfz.symm.trans h) ▸ hHacc)),
          fun h => False.elim (by have hA : z ∈ hs.Acur := Finset.mem_union.mpr (Or.inr h); rw [hs.Acur_eq_compl_Dcur] at hA; exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_erase.mp hzD).2)⟩
      · exact ⟨fun h => False.elim (hiL_notAcc ((hfz.symm.trans h) ▸ hHacc)),
          fun h => False.elim (by have hA : z ∈ hs.Acur := Finset.mem_union.mpr (Or.inr h); rw [hs.Acur_eq_compl_Dcur] at hA; exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_erase.mp hzD).2)⟩
      · exact ⟨fun h => False.elim ((Finset.mem_erase.mp (mem_otherAcc_iff.mp hzO)).1 (hfz.symm.trans h)), fun h => False.elim (hz_nH h)⟩
    have hc'_X : colorClass c' X = insert u ((colorClass c₀ X).erase c) := by
      ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      rcases hc'_case z with ⟨rfl, hfz⟩ | ⟨rfl, hfz⟩ | ⟨hzH, hfz⟩ | ⟨hzD, _, hfz⟩ | ⟨hzD, _, hfz⟩ | ⟨hzu, hzc, _, _, _, hfz⟩
      · exact ⟨fun _ => Or.inl rfl, fun _ => hfz⟩
      · exact ⟨fun h => False.elim (hXL (hfz.symm.trans h).symm), fun h => by rcases h with h1 | ⟨h2, _⟩; exact False.elim (hu_notA (h1 ▸ hc_inA)); exact False.elim (h2 rfl)⟩
      · exact ⟨fun h => False.elim (hHneX (hfz.symm.trans h)), fun h => by
          rcases h with rfl | ⟨_, hX0⟩
          · exact False.elim (hu_notA (Finset.mem_union.mpr (Or.inr hzH)))
          · exact False.elim (Finset.disjoint_left.mp hs.disj_otherAcc_Hcur (mem_otherAcc_iff.mpr (hX0.symm ▸ hX_er)) hzH)⟩
      · exact ⟨fun h => False.elim (hi₀_notAcc ((hfz.symm.trans h) ▸ hXacc)), fun h => by
          rcases h with rfl | ⟨_, hX0⟩
          · exact False.elim ((Finset.mem_erase.mp hzD).1 rfl)
          · exact False.elim (by have hA : z ∈ hs.Acur := Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr (hX0.symm ▸ hX_er))); rw [hs.Acur_eq_compl_Dcur] at hA; exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_erase.mp hzD).2)⟩
      · exact ⟨fun h => False.elim (hXL (hfz.symm.trans h).symm), fun h => by
          rcases h with rfl | ⟨_, hX0⟩
          · exact False.elim ((Finset.mem_erase.mp hzD).1 rfl)
          · exact False.elim (by have hA : z ∈ hs.Acur := Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr (hX0.symm ▸ hX_er))); rw [hs.Acur_eq_compl_Dcur] at hA; exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_erase.mp hzD).2)⟩
      · rw [hfz]; exact ⟨fun h => Or.inr ⟨hzc, h⟩, fun h => by rcases h with rfl | ⟨_, hX0⟩; exact False.elim (hzu rfl); exact hX0⟩
    have hc'_oth : ∀ Y ∈ ((accClasses G c₀ iS).erase H).erase X, colorClass c' Y = colorClass c₀ Y := by
      intro Y hY; ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      have hYX := (Finset.mem_erase.mp hY).1
      have hY_er := (Finset.mem_erase.mp hY).2
      have hYH := (Finset.mem_erase.mp hY_er).1
      have hYacc := (Finset.mem_erase.mp hY_er).2
      rcases hc'_case z with ⟨rfl, hfz⟩ | ⟨rfl, hfz⟩ | ⟨hzH, hfz⟩ | ⟨hzD, _, hfz⟩ | ⟨hzD, _, hfz⟩ | ⟨_, _, _, _, _, hfz⟩
      · exact ⟨fun h => False.elim (hYX (hfz.symm.trans h).symm), fun h => False.elim (hu_notA (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr (h.symm ▸ hY_er)))))⟩
      · exact ⟨fun h => False.elim (hiL_notAcc ((hfz.symm.trans h) ▸ hYacc)), fun h => False.elim (hYX (h.symm.trans (Finset.mem_filter.mp hcX).2))⟩
      · exact ⟨fun h => False.elim (hYH (hfz.symm.trans h).symm), fun h => False.elim (Finset.disjoint_left.mp hs.disj_otherAcc_Hcur (mem_otherAcc_iff.mpr (h.symm ▸ hY_er)) hzH)⟩
      · exact ⟨fun h => False.elim (hi₀_notAcc ((hfz.symm.trans h) ▸ hYacc)),
          fun h => False.elim (by have hA : z ∈ hs.Acur := Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr (h.symm ▸ hY_er))); rw [hs.Acur_eq_compl_Dcur] at hA; exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_erase.mp hzD).2)⟩
      · exact ⟨fun h => False.elim (hiL_notAcc ((hfz.symm.trans h) ▸ hYacc)),
          fun h => False.elim (by have hA : z ∈ hs.Acur := Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr (h.symm ▸ hY_er))); rw [hs.Acur_eq_compl_Dcur] at hA; exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_erase.mp hzD).2)⟩
      · rw [hfz]
    have hc'_i0_card : (colorClass c' i₀).card = s := by
      have hbij : (colorClass c' i₀).card = (colorClass g j₁).card := by
        refine Finset.card_bij (fun z hz => ⟨z, ?_⟩) ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
        · have hfz := (Finset.mem_filter.mp hz).2
          rcases hc'_case z with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hzD, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, hzO, h⟩
          · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ hXacc))
          · exact False.elim (hi₀_ne_L (h.symm.trans hfz).symm)
          · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ hHacc))
          · exact hzD
          · exact False.elim (hi₀_ne_L (h.symm.trans hfz).symm)
          · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hzO)).2))
        · intro z hz
          have hfz := (Finset.mem_filter.mp hz).2
          rcases hc'_case z with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hzD, hgz, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, hzO, h⟩
          · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ hXacc))
          · exact False.elim (hi₀_ne_L (h.symm.trans hfz).symm)
          · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ hHacc))
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz⟩
          · exact False.elim (hi₀_ne_L (h.symm.trans hfz).symm)
          · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hzO)).2))
        · intro q hq
          have hgq := (Finset.mem_filter.mp hq).2
          have hq_nu : q.1 ≠ u := (Finset.mem_erase.mp q.2).1
          have hq_nc : q.1 ≠ c := fun h => hc_notD (h ▸ (Finset.mem_erase.mp q.2).2)
          have hq_nH : q.1 ∉ hs.Hcur := fun h => by
            have hA : q.1 ∈ hs.Acur := Finset.mem_union.mpr (Or.inr h)
            rw [hs.Acur_eq_compl_Dcur] at hA; exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_erase.mp q.2).2
          have hq_er : q.1 ∈ hs.Dcur.erase u := q.2
          refine ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [c']; split_ifs <;> first | rfl | contradiction⟩, Subtype.ext rfl⟩
      rw [hbij, hg_equal.2 j₁]
    have hc'_iL_card : (colorClass c' iL).card = s + 1 := by
      have hbij : (colorClass c' iL).card = (insert c ((colorClass g j₀).image Subtype.val)).card := by
        refine Finset.card_bij (fun z _ => z) ?_ (fun _ _ _ _ h => h) ?_
        · intro z hz
          have hfz := (Finset.mem_filter.mp hz).2
          rcases hc'_case z with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hzD, hgz, _⟩ | ⟨_, _, _, _, hzO, h⟩
          · exact False.elim (hiL_notAcc ((h.symm.trans hfz) ▸ hXacc))
          · exact Finset.mem_insert_self _ _
          · exact False.elim (hiL_notAcc ((h.symm.trans hfz) ▸ hHacc))
          · exact False.elim (hi₀_ne_L (h.symm.trans hfz))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨z, hzD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz⟩, rfl⟩))
          · exact False.elim (hiL_notAcc ((h.symm.trans hfz) ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hzO)).2))
        · intro z hz
          rcases Finset.mem_insert.mp hz with hzc | hz'
          · have hcu : c ≠ u := fun h => hu_notA (h ▸ hc_inA)
            exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [c', hcu, ↓reduceIte]⟩, hzc.symm⟩
          · rcases Finset.mem_image.mp hz' with ⟨q, hq, rfl⟩
            have hgq := (Finset.mem_filter.mp hq).2
            have hq_nu : q.1 ≠ u := (Finset.mem_erase.mp q.2).1
            have hq_nc : q.1 ≠ c := fun h => hc_notD (h ▸ (Finset.mem_erase.mp q.2).2)
            have hq_nH : q.1 ∉ hs.Hcur := fun h => by
              have hA : q.1 ∈ hs.Acur := Finset.mem_union.mpr (Or.inr h)
              rw [hs.Acur_eq_compl_Dcur] at hA; exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_erase.mp q.2).2
            have hq_er : q.1 ∈ hs.Dcur.erase u := q.2
            have hgq_ne : g ⟨q.1, hq_er⟩ ≠ j₁ := by rw [hgq]; exact hj_ne
            exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [c']; split_ifs <;> first | rfl | contradiction⟩, rfl⟩
      have hc_not_im : c ∉ (colorClass g j₀).image Subtype.val := fun h => by
        rcases Finset.mem_image.mp h with ⟨q, _, hq⟩; exact hc_notD (hq ▸ (Finset.mem_erase.mp q.2).2)
      rw [hbij, Finset.card_insert_of_notMem hc_not_im, Finset.card_image_of_injective _ Subtype.val_injective, hg_equal.2 j₀]
    have hc'_near : IsNearColoring G r s c' iS iL := by
      refine ⟨hnear.1, hc'_prop, ?_, hc'_iL_card, ?_⟩
      · by_cases hHS : H = iS
        · rw [← hHS, hc'_H, hs.card_Hcur, hHS]; exact hnear.2.2.1
        · rw [hc'_oth iS (Finset.mem_erase.mpr ⟨hXS.symm, Finset.mem_erase.mpr ⟨fun h => hHS h.symm, mem_accClasses_self G c₀ iS⟩⟩)]
          exact hnear.2.2.1
      · intro i hiS hiL
        by_cases hiAcc : i ∈ accClasses G c₀ iS
        · by_cases hiH : i = H
          · subst i; rw [hc'_H, hs.card_Hcur]; exact hnear.2.2.2.2 H hiS hiL
          · by_cases hiX : i = X
            · subst i; rw [hc'_X]
              have hu_notX : u ∉ (colorClass c₀ X).erase c := fun h =>
                hu_notA (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2.symm ▸ hX_er))))
              rw [Finset.card_insert_of_notMem hu_notX, Finset.card_erase_add_one hcX]
              exact hnear.2.2.2.2 X hiS hiL
            · rw [hc'_oth i (Finset.mem_erase.mpr ⟨hiX, Finset.mem_erase.mpr ⟨hiH, hiAcc⟩⟩)]
              exact hnear.2.2.2.2 i hiS hiL
        · have hi_in : i ∈ inaccClasses G c₀ iS := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiAcc⟩
          rw [hinacc_eq] at hi_in
          rcases Finset.mem_insert.mp hi_in with hi0 | hL
          · rw [hi0]; exact hc'_i0_card
          · exact False.elim (hiL (Finset.mem_singleton.mp hL))
    -- By `hsurv`, `acc₀ ⊆ accClasses G c' iS`; AND `w ∈ colorClass c' i₀` misses `colorClass c' X`, so `i₀ ∈ accClasses G c' iS`!
    have hacc_sub : accClasses G c₀ iS ⊆ accClasses G c' iS := fun Y hY =>
      (mem_accClasses_iff G c' iS Y).mpr
        (reachesIn_mono (Finset.subset_univ _) (hsurv c u hcX hc_immov huB hu_solo_all c' hc'_oth hc'_H hc'_X Y hY))
    have hw_c' : c' w = i₀ := by
      have hw_nc : w ≠ c := fun h => hc_notD (h ▸ hwD)
      have hw_nH : w ∉ hs.Hcur := fun h => by
        have hA : w ∈ hs.Acur := Finset.mem_union.mpr (Or.inr h)
        rw [hs.Acur_eq_compl_Dcur] at hA; exact (Finset.mem_sdiff.mp hA).2 hwD
      have hw_er : w ∈ hs.Dcur.erase u := wS.2
      have hgw : g ⟨w, hw_er⟩ = j₁ := hsame.symm
      simp only [c', hw_ne_u, hw_nc, hw_nH, hw_er, hgw, ↓reduceDIte, ↓reduceIte]
    have hw_miss_c'X : ∀ z ∈ colorClass c' X, ¬ G.Adj w z := by
      intro z hz hadj; rw [hc'_X] at hz
      rcases Finset.mem_insert.mp hz with rfl | hzX
      · exact h_nadj hadj
      · have hm : z ∈ N_in G (colorClass c₀ X) w := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hzX).2⟩
        rw [hw_soloX] at hm; exact (Finset.mem_erase.mp hzX).1 (Finset.mem_singleton.mp hm)
    have hi0_acc' : i₀ ∈ accClasses G c' iS := (mem_accClasses_iff G c' iS i₀).mpr
      (reachesIn_trans
        (reachesIn_step (Finset.mem_univ i₀) (Finset.mem_univ X) ⟨w, fun h => hi₀_notAcc (h ▸ hXacc), hw_c', hw_miss_c'X⟩)
        ((mem_accClasses_iff G c' iS X).mp (hacc_sub hXacc)))
    have hlt : accCount G c₀ iS < accCount G c' iS := by
      have h1 := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hi0_acc', hacc_sub⟩)
      rw [Finset.card_insert_of_notMem hi₀_notAcc] at h1; unfold accCount; omega
    have hle := hmax.2 c' iS iL hc'_near
    omega
  · -- Case 2: `g u'S ≠ g wS` → replace `w` by `c` in `g wS`, then apply `two_entrants_into_X`!
    let D_new : Finset V := insert c ((hs.Dcur.erase u).erase w)
    have hc_inA : c ∈ hs.Acur := Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hcX).2.symm ▸ hX_er)))
    have hc_notD : c ∉ hs.Dcur := fun h => by rw [hs.Acur_eq_compl_Dcur] at hc_inA; exact (Finset.mem_sdiff.mp hc_inA).2 h
    let g' : ↥(D_new : Set V) → Fin 2 := fun z =>
      if hzc : z.1 = c then g wS
      else g ⟨z.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left hzc)).2⟩
    have hg'_prop : IsProper (G.induce (D_new : Set V)) g' := by
      intro a b' hab hEq
      by_cases hac : a.1 = c
      · by_cases hbc : b'.1 = c
        · exact hab.ne (Subtype.ext (hac.trans hbc.symm))
        · have hb_er := (Finset.mem_insert.mp (Finset.mem_coe.mp b'.2)).resolve_left hbc
          have hm : b'.1 ∈ N_in G hs.Dcur c := mem_N_in.mpr ⟨hac ▸ hab, (Finset.mem_erase.mp (Finset.mem_erase.mp hb_er).2).2⟩
          rw [hN_c_eq] at hm
          rcases Finset.mem_insert.mp hm with hbu | hm1
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hb_er).2).1 hbu
          · rcases Finset.mem_insert.mp hm1 with hbu' | hbw
            · simp only [g', hac, hbc, ↓reduceDIte] at hEq
              have hsub : (⟨b'.1, (Finset.mem_erase.mp hb_er).2⟩ : ↥(hs.Dcur.erase u : Set V)) = u'S := Subtype.ext hbu'
              rw [hsub] at hEq; exact hsame hEq.symm
            · exact (Finset.mem_erase.mp hb_er).1 (Finset.mem_singleton.mp hbw)
      · by_cases hbc : b'.1 = c
        · have ha_er := (Finset.mem_insert.mp (Finset.mem_coe.mp a.2)).resolve_left hac
          have hm : a.1 ∈ N_in G hs.Dcur c := mem_N_in.mpr ⟨hbc ▸ hab.symm, (Finset.mem_erase.mp (Finset.mem_erase.mp ha_er).2).2⟩
          rw [hN_c_eq] at hm
          rcases Finset.mem_insert.mp hm with hau | hm1
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp ha_er).2).1 hau
          · rcases Finset.mem_insert.mp hm1 with hau' | haw
            · simp only [g', hac, hbc, ↓reduceDIte] at hEq
              have hsub : (⟨a.1, (Finset.mem_erase.mp ha_er).2⟩ : ↥(hs.Dcur.erase u : Set V)) = u'S := Subtype.ext hau'
              rw [hsub] at hEq; exact hsame hEq
            · exact (Finset.mem_erase.mp ha_er).1 (Finset.mem_singleton.mp haw)
        · simp only [g', hac, hbc, ↓reduceDIte] at hEq
          exact hg_equal.1 ⟨a.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp a.2)).resolve_left hac)).2⟩
            ⟨b'.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp b'.2)).resolve_left hbc)).2⟩ hab hEq
    have hg'_sz : ∀ k : Fin 2, (colorClass g' k).card = s := by
      intro k
      by_cases hkw : k = g wS
      · subst hkw
        have hbij : (colorClass g' (g wS)).card = (insert c (((colorClass g (g wS)).erase wS).image Subtype.val)).card := by
          refine Finset.card_bij (fun z _ => z.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro z hz
            have hfz := (Finset.mem_filter.mp hz).2
            by_cases hzc : z.1 = c
            · exact Finset.mem_insert.mpr (Or.inl hzc)
            · simp only [g', hzc, ↓reduceDIte] at hfz
              have hz_er := (Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left hzc
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
                ⟨⟨z.1, (Finset.mem_erase.mp hz_er).2⟩,
                  Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hz_er).1 (congrArg Subtype.val h),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩⟩, rfl⟩))
          · intro y hy
            rcases Finset.mem_insert.mp hy with hyc | hy'
            · exact ⟨⟨c, Finset.mem_insert_self _ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [g', ↓reduceDIte]⟩, hyc.symm⟩
            · rcases Finset.mem_image.mp hy' with ⟨q, hq, rfl⟩
              have hqw : q.1 ≠ w := fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h)
              have hqc : q.1 ≠ c := fun h => hc_notD (h ▸ (Finset.mem_erase.mp q.2).2)
              have hqD : q.1 ∈ D_new := Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hqw, q.2⟩))
              exact ⟨⟨q.1, hqD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [g', hqc, ↓reduceDIte]; exact (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2⟩, rfl⟩
        have hc_not_im : c ∉ ((colorClass g (g wS)).erase wS).image Subtype.val := fun h => by
          rcases Finset.mem_image.mp h with ⟨q, _, hq⟩; exact hc_notD (hq ▸ (Finset.mem_erase.mp q.2).2)
        rw [hbij, Finset.card_insert_of_notMem hc_not_im, Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_erase_add_one (show wS ∈ colorClass g (g wS) from Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩), hg_equal.2 (g wS)]
      · have hbij : (colorClass g' k).card = (colorClass g k).card := by
          refine Finset.card_bij (fun z hz => ⟨z.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun q : ↥(hs.Dcur.erase u : Set V) => q.1) h)) ?_
          · have hfz := (Finset.mem_filter.mp hz).2
            by_cases hzc : z.1 = c
            · simp [g', hzc] at hfz; exact False.elim (hkw hfz.symm)
            · exact (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left hzc)).2
          · intro z hz
            have hfz := (Finset.mem_filter.mp hz).2
            by_cases hzc : z.1 = c
            · simp [g', hzc] at hfz; exact False.elim (hkw hfz.symm)
            · simp only [g', hzc, ↓reduceDIte] at hfz
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩
          · intro q hq
            have hgq := (Finset.mem_filter.mp hq).2
            have hqw : q.1 ≠ w := fun h => hkw (hgq.symm.trans (congrArg g (Subtype.ext h)))
            have hqc : q.1 ≠ c := fun h => hc_notD (h ▸ (Finset.mem_erase.mp q.2).2)
            have hqD : q.1 ∈ D_new := Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hqw, q.2⟩))
            exact ⟨⟨q.1, hqD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [g', hqc, ↓reduceDIte]; exact hgq⟩, Subtype.ext rfl⟩
        rw [hbij, hg_equal.2 k]
    have hbal : EquitablyColorableFin (G.induce ((insert c ((hs.Dcur.erase u).erase w) : Finset V) : Set V)) (inaccCount G c₀ iS) := by
      rw [hb_eq]
      exact ⟨g', hg'_prop, fun i j => by change (colorClass g' i).card ≤ (colorClass g' j).card + 1; rw [hg'_sz i, hg'_sz j]; omega⟩
    exact hs.two_entrants_into_X hnear hmin.hfail hcX hc_immov hc_meets_H huD hwD hw_ne_u.symm
      (fun h => h_nadj h.symm) hu_soloX hw_soloX hbal

/-- **No Third Original Solo (`no_third_original_solo`)**:
At `b = 2` in a clean coloring `c₀` with terminal `X`, an originally immovable regular center `c ∈ X₀`
cannot have 3 distinct original solos `u, u', w ∈ B₀` with `G.Adj u u'`!
(Because `G[B₀]` is bipartite, so `w` misses at least one of `u, u'`, contradicting the 2-case operation
on `B₀` — same 2 cases as `third_solo_adj` without even touching any helper class!) -/
theorem no_third_original_solo (hmin : IsMinCounterexample r s G)
    (hmax : HasMaxAccess G r s c₀ iS iL) (hb_eq : inaccCount G c₀ iS = 2)
    (hclean : IsClean G c₀ iS) (hX_term : IsTerminal G c₀ iS X)
    {c u u' w : V} (hcX : c ∈ colorClass c₀ X) (hc_immov : ¬ IsMovable G c₀ iS c)
    (hc_reg : IsRegular G r c)
    (huB : u ∈ Bset G c₀ iS) (hu'B : u' ∈ Bset G c₀ iS) (hwB : w ∈ Bset G c₀ iS)
    (huu'_ne : u ≠ u') (huu'_adj : G.Adj u u')
    (hw_ne_u : w ≠ u) (hw_ne_u' : w ≠ u')
    (hu_soloX : N_in G (colorClass c₀ X) u = {c})
    (hu'_soloX : N_in G (colorClass c₀ X) u' = {c})
    (hw_soloX : N_in G (colorClass c₀ X) w = {c}) :
    False := by
  have hnear := hmax.1
  have hXacc := hX_term.1
  have hXS := hX_term.2.1
  have hXL : X ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hmin.hfail)).2 (h ▸ hXacc)
  -- Since `G[B₀]` is 2-colorable (via `c₀` restricted to `inaccClasses`, which has size 2) and `G.Adj u u'`,
  -- `w` has the same `c₀`-color as either `u` or `u'`, hence misses one of them!
  have hmiss_one : ∃ u₁ u₂ : V, ({u₁, u₂} : Finset V) = {u, u'} ∧ u₁ ≠ u₂ ∧
      u₁ ∈ Bset G c₀ iS ∧ u₂ ∈ Bset G c₀ iS ∧ w ≠ u₁ ∧ w ≠ u₂ ∧
      N_in G (colorClass c₀ X) u₁ = {c} ∧ G.Adj u₂ c ∧ ¬ G.Adj w u₁ := by
    have hu_in : c₀ u ∈ inaccClasses G c₀ iS := (Finset.mem_filter.mp huB).2
    have hu'_in : c₀ u' ∈ inaccClasses G c₀ iS := (Finset.mem_filter.mp hu'B).2
    have hw_in : c₀ w ∈ inaccClasses G c₀ iS := (Finset.mem_filter.mp hwB).2
    have hc_ne : c₀ u ≠ c₀ u' := fun h => hnear.2.1 u u' huu'_adj h
    have hinacc_pair : inaccClasses G c₀ iS = {c₀ u, c₀ u'} := by
      refine (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hu_in, Finset.singleton_subset_iff.mpr hu'_in⟩) ?_).symm
      rw [Finset.card_pair hc_ne]
      change (inaccClasses G c₀ iS).card = 2 at hb_eq; omega
    rw [hinacc_pair] at hw_in
    have hcu : G.Adj u c := (mem_N_in.mp (by rw [hu_soloX]; exact Finset.mem_singleton_self c)).1
    have hcu' : G.Adj u' c := (mem_N_in.mp (by rw [hu'_soloX]; exact Finset.mem_singleton_self c)).1
    rcases Finset.mem_insert.mp hw_in with hwu | hwu'
    · exact ⟨u, u', rfl, huu'_ne, huB, hu'B, hw_ne_u, hw_ne_u', hu_soloX, hcu', fun h => hnear.2.1 w u h hwu⟩
    · exact ⟨u', u, Finset.pair_comm u' u, huu'_ne.symm, hu'B, huB, hw_ne_u', hw_ne_u, hu'_soloX, hcu,
        fun h => hnear.2.1 w u' h (Finset.mem_singleton.mp hwu')⟩
  rcases hmiss_one with ⟨u₁, u₂, _, hu12_ne, hu1B, hu2B, hw_ne1, hw_ne2, hu1_soloX, hu2_c, hw_nadj1⟩
  -- Pick ANY helper class `H` (`H := iS` — trivial `OnlyExit` or `Terminal`? Even simpler: directly use `B₀` with `X` terminal!)
  -- Wait: `N_in G B₀ c = {u₁, u₂, w}` by immovability of `c` and `G.degree c = r = a + 2`!
  have hN_c_B0 : N_in G (Bset G c₀ iS) c = {u₁, u₂, w} := by
    have hsub : ({u₁, u₂, w} : Finset V) ⊆ N_in G (Bset G c₀ iS) c := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact mem_N_in.mpr ⟨(mem_N_in.mp (by rw [hu1_soloX]; exact Finset.mem_singleton_self c)).1.symm, hu1B⟩
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact mem_N_in.mpr ⟨hu2_c.symm, hu2B⟩
        · rw [Finset.mem_singleton.mp hz2]
          exact mem_N_in.mpr ⟨(mem_N_in.mp (by rw [hw_soloX]; exact Finset.mem_singleton_self c)).1.symm, hwB⟩
    have hcard3 : ({u₁, u₂, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu12_ne, hw_ne1.symm]), Finset.card_pair hw_ne2.symm]
    -- `c` meets all `a - 1` classes of `acc₀.erase X` (by `hc_immov`), disjoint from `B₀`!
    have hdisj_O : Set.PairwiseDisjoint (((accClasses G c₀ iS).erase X) : Set (Fin r))
        (fun Y => N_in G (colorClass c₀ Y) c) := by
      intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q h1 h2
      exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    let NA := ((accClasses G c₀ iS).erase X).biUnion (fun Y => N_in G (colorClass c₀ Y) c)
    have hdisj_AB : Disjoint NA (N_in G (Bset G c₀ iS) c) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2
        ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2 ▸ (Finset.mem_erase.mp hY).2)
    have hsubN : NA ∪ N_in G (Bset G c₀ iS) c ⊆ G.neighborFinset c := by
      intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset c q).mpr (mem_N_in.mp hqY).1
      · exact (G.mem_neighborFinset c q).mpr (mem_N_in.mp h2).1
    have hcle := Finset.card_le_card hsubN
    rw [Finset.card_union_of_disjoint hdisj_AB, Finset.card_biUnion hdisj_O,
      SimpleGraph.card_neighborFinset_eq_degree] at hcle
    have hNA_lb : accCount G c₀ iS - 1 ≤ ∑ Y ∈ (accClasses G c₀ iS).erase X, (N_in G (colorClass c₀ Y) c).card := by
      have her : ((accClasses G c₀ iS).erase X).card = accCount G c₀ iS - 1 := by
        rw [Finset.card_erase_of_mem hXacc]; rfl
      calc accCount G c₀ iS - 1 = ∑ _Y ∈ (accClasses G c₀ iS).erase X, 1 := by simp [her]
        _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
            by_contra h0; push Not at h0
            exact hc_immov ⟨(Finset.mem_filter.mp hcX).2.symm ▸ hXacc, Y, (Finset.mem_erase.mp hY).2,
              by rw [(Finset.mem_filter.mp hcX).2]; exact (Finset.mem_erase.mp hY).1,
              fun z hz hadj => by have := Finset.card_pos.mpr ⟨z, mem_N_in.mpr ⟨hadj, hz⟩⟩; omega⟩)
    have ha := accCount_pos G c₀ iS; have hr := accCount_add_inaccCount G c₀ iS
    unfold IsRegular at hc_reg
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Balance `B₀.erase u₁` by `balance_delete_from_clean`!
  have hbr : 2 < r := by have := accCount_pos G c₀ iS; have := accCount_add_inaccCount G c₀ iS; omega
  have hcardB : Fintype.card ↥(Bset G c₀ iS : Set V) = 2 * s + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]; have h := (card_Aset_and_Bset hnear hmin.hfail).2; rw [hb_eq] at h; exact h
  have horeB : HasOreDegreeLe (G.induce (Bset G c₀ iS : Set V)) (2 * 2) := by
    let st₀ := TermState.ofBase hnear hXacc
    have hD0 := TermState.D_ofBase hnear hXacc
    have h1 := st₀.ore_D hmin.hadm.1 hXacc
    let eB : G.induce (st₀.D : Set V) ≃g G.induce (Bset G c₀ iS : Set V) :=
      { toFun := fun q => ⟨q.1, hD0 ▸ q.2⟩, invFun := fun q => ⟨q.1, hD0.symm ▸ q.2⟩
        left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => Subtype.ext rfl, map_rel_iff' := Iff.rfl }
    intro x₁ x₂ h12
    have h3 := h1 (eB.symm x₁) (eB.symm x₂) (eB.symm.map_adj_iff.mpr h12)
    rw [eB.symm.degree_eq x₁, eB.symm.degree_eq x₂, hb_eq] at h3; exact h3
  have hcolB : (G.induce (Bset G c₀ iS : Set V)).Colorable 2 := by
    let eB : inaccClasses G c₀ iS ≃ Fin 2 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hb_eq)
    refine ⟨Coloring.mk (fun q : ↥(Bset G c₀ iS : Set V) => eB ⟨c₀ q.1, (Finset.mem_filter.mp q.2).2⟩) ?_⟩
    intro x₁ x₂ h12 hEq; exact hnear.2.1 x₁.1 x₂.1 h12 (congrArg Subtype.val (eB.injective hEq))
  have hbal_sub := balance_delete_from_clean hmin (G.induce (Bset G c₀ iS : Set V)) (by omega : 2 ≤ 2) hbr
    hcardB horeB hcolB (hb_eq ▸ hclean) ⟨u₁, hu1B⟩
  let eDel : G.induce ((Bset G c₀ iS).erase u₁ : Set V) ≃g
      ((G.induce (Bset G c₀ iS : Set V)).induce {q : ↥(Bset G c₀ iS : Set V) | q ≠ ⟨u₁, hu1B⟩}) :=
    { toFun := fun q => ⟨⟨q.1, (Finset.mem_erase.mp q.2).2⟩, fun h => (Finset.mem_erase.mp q.2).1 (congrArg Subtype.val h)⟩
      invFun := fun q => ⟨q.1.1, Finset.mem_erase.mpr ⟨fun h => q.2 (Subtype.ext h), q.1.2⟩⟩
      left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => Subtype.ext (Subtype.ext rfl), map_rel_iff' := Iff.rfl }
  rcases equitablyColorableFin_of_iso_cast' eDel hbal_sub with ⟨g, hg_eq⟩
  have hcard_Bu : Fintype.card ↥((Bset G c₀ iS).erase u₁ : Set V) = 2 * s := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    have h1 := Finset.card_erase_add_one hu1B; have h2 := (card_Aset_and_Bset hnear hmin.hfail).2; rw [hb_eq] at h2; omega
  have hg_equal := isEqualColoring_of_equitablyColorableFin (by omega : 0 < 2) hcard_Bu (s := s) hg_eq
  let u2S : ↥((Bset G c₀ iS).erase u₁ : Set V) := ⟨u₂, Finset.mem_erase.mpr ⟨hu12_ne.symm, hu2B⟩⟩
  let wS : ↥((Bset G c₀ iS).erase u₁ : Set V) := ⟨w, Finset.mem_erase.mpr ⟨hw_ne1, hwB⟩⟩
  -- Same 2 cases, using `X` terminal directly (every `Y ∈ acc₀.erase X` is UNCHANGED and reaches `iS` in `acc₀.erase X`)!
  have hc_notB : c ∉ Bset G c₀ iS := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).2).2 ((Finset.mem_filter.mp hcX).2 ▸ hXacc)
  have hu1_notAcc : c₀ u₁ ∉ accClasses G c₀ iS := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu1B).2).2
  by_cases hsame : g u2S = g wS
  · let j₁ : Fin 2 := g u2S
    let j₀ : Fin 2 := if j₁ = 0 then 1 else 0
    have hj_ne : j₀ ≠ j₁ := fin2_other_ne j₁
    have hj_all : ∀ k : Fin 2, k = j₁ ∨ k = j₀ := fin2_cases_other j₁
    have hiL_in : iL ∈ inaccClasses G c₀ iS := surplus_mem_inaccClasses hnear hmin.hfail
    obtain ⟨i₀, hi₀_er⟩ := Finset.card_pos.mp (show 0 < ((inaccClasses G c₀ iS).erase iL).card by
      have := Finset.card_erase_add_one hiL_in; change (inaccClasses G c₀ iS).card = 2 at hb_eq; omega)
    have hi₀_ne_L : i₀ ≠ iL := (Finset.mem_erase.mp hi₀_er).1
    have hi₀_in : i₀ ∈ inaccClasses G c₀ iS := (Finset.mem_erase.mp hi₀_er).2
    have hi₀_notAcc : i₀ ∉ accClasses G c₀ iS := (Finset.mem_sdiff.mp hi₀_in).2
    have hiL_notAcc : iL ∉ accClasses G c₀ iS := (Finset.mem_sdiff.mp hiL_in).2
    have hinacc_eq : inaccClasses G c₀ iS = {i₀, iL} := by
      refine (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hi₀_in, Finset.singleton_subset_iff.mpr hiL_in⟩) ?_).symm
      rw [Finset.card_pair hi₀_ne_L]
      change (inaccClasses G c₀ iS).card = 2 at hb_eq; omega
    let c' : V → Fin r := fun z =>
      if z = u₁ then X
      else if z = c then iL
      else if hz : z ∈ (Bset G c₀ iS).erase u₁ then (if g ⟨z, hz⟩ = j₁ then i₀ else iL)
      else c₀ z
    have hc'_case : ∀ z : V,
        (z = u₁ ∧ c' z = X) ∨ (z = c ∧ c' z = iL) ∨
        (∃ hz : z ∈ (Bset G c₀ iS).erase u₁, g ⟨z, hz⟩ = j₁ ∧ c' z = i₀) ∨
        (∃ hz : z ∈ (Bset G c₀ iS).erase u₁, g ⟨z, hz⟩ = j₀ ∧ c' z = iL) ∨
        (z ≠ u₁ ∧ z ≠ c ∧ z ∉ Bset G c₀ iS ∧ c₀ z ∈ accClasses G c₀ iS ∧ c' z = c₀ z) := by
      intro z
      by_cases h1 : z = u₁
      · exact Or.inl ⟨h1, by simp only [c', h1, ↓reduceIte]⟩
      · by_cases h2 : z = c
        · exact Or.inr (Or.inl ⟨h2, by dsimp only [c']; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]⟩)
        · by_cases h3 : z ∈ (Bset G c₀ iS).erase u₁
          · rcases hj_all (g ⟨z, h3⟩) with hg1 | hg0
            · exact Or.inr (Or.inr (Or.inl ⟨h3, hg1, by simp only [c', h1, h2, h3, hg1, ↓reduceDIte, ↓reduceIte]⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hg0, by simp only [c', h1, h2, h3, hg0, hj_ne, ↓reduceDIte, ↓reduceIte]⟩)))
          · have hz_nB : z ∉ Bset G c₀ iS := fun h => h3 (Finset.mem_erase.mpr ⟨h1, h⟩)
            have hzA : c₀ z ∈ accClasses G c₀ iS := by
              by_contra hn; exact hz_nB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩⟩)
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, hz_nB, hzA, by simp only [c', h1, h2, h3, ↓reduceDIte, ↓reduceIte]⟩)))
    have hc'_prop : IsProper G c' := by
      intro a b' hab hEq
      have hu1_miss : ∀ y ∈ colorClass c₀ X, y ≠ c → ¬ G.Adj u₁ y := fun y hy hne hadj => by
        have hm : y ∈ N_in G (colorClass c₀ X) u₁ := mem_N_in.mpr ⟨hadj, hy⟩
        rw [hu1_soloX] at hm; exact hne (Finset.mem_singleton.mp hm)
      have hc_miss_j0 : ∀ z (hz : z ∈ (Bset G c₀ iS).erase u₁), g ⟨z, hz⟩ = j₀ → ¬ G.Adj c z := fun z hz hg0 hadj => by
        have hm : z ∈ N_in G (Bset G c₀ iS) c := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hz).2⟩
        rw [hN_c_B0] at hm
        rcases Finset.mem_insert.mp hm with rfl | hm1
        · exact (Finset.mem_erase.mp hz).1 rfl
        · rcases Finset.mem_insert.mp hm1 with rfl | hm2
          · exact hj_ne (hg0.symm.trans rfl)
          · have hwz : z = w := Finset.mem_singleton.mp hm2
            have hsub : (⟨z, hz⟩ : ↥((Bset G c₀ iS).erase u₁ : Set V)) = wS := Subtype.ext hwz
            rw [hsub] at hg0; exact hj_ne (hg0.symm.trans hsame.symm)
      have hX_ne_0 : X ≠ i₀ := fun h => hi₀_notAcc (h ▸ hXacc)
      rcases hc'_case a with ⟨ha_u, hfa⟩ | ⟨ha_c, hfa⟩ | ⟨ha_B, hga, hfa⟩ | ⟨ha_B, hga, hfa⟩ | ⟨_, ha_nc, _, ha_A, hfa⟩ <;>
      rcases hc'_case b' with ⟨hb_u, hfb⟩ | ⟨hb_c, hfb⟩ | ⟨hb_B, hgb, hfb⟩ | ⟨hb_B, hgb, hfb⟩ | ⟨_, hb_nc, _, hb_A, hfb⟩ <;>
      rw [hfa, hfb] at hEq
      · exact hab.ne (ha_u.trans hb_u.symm)
      · exact hXL hEq
      · exact hX_ne_0 hEq
      · exact hXL hEq
      · exact hu1_miss b' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩) hb_nc (ha_u ▸ hab)
      · exact hXL hEq.symm
      · exact hab.ne (ha_c.trans hb_c.symm)
      · exact hi₀_ne_L hEq.symm
      · exact hc_miss_j0 b' hb_B hgb (ha_c ▸ hab)
      · exact hiL_notAcc (hEq ▸ hb_A)
      · exact hX_ne_0 hEq.symm
      · exact hi₀_ne_L hEq
      · exact hg_equal.1 ⟨a, ha_B⟩ ⟨b', hb_B⟩ hab (hga.trans hgb.symm)
      · exact hi₀_ne_L hEq
      · exact hi₀_notAcc (hEq ▸ hb_A)
      · exact hXL hEq.symm
      · exact hc_miss_j0 a ha_B hga (hb_c ▸ hab.symm)
      · exact hi₀_ne_L hEq.symm
      · exact hg_equal.1 ⟨a, ha_B⟩ ⟨b', hb_B⟩ hab (hga.trans hgb.symm)
      · exact hiL_notAcc (hEq ▸ hb_A)
      · exact hu1_miss a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩) ha_nc (hb_u ▸ hab.symm)
      · exact hiL_notAcc (hEq.symm ▸ ha_A)
      · exact hi₀_notAcc (hEq.symm ▸ ha_A)
      · exact hiL_notAcc (hEq.symm ▸ ha_A)
      · exact hnear.2.1 a b' hab hEq
    have hc'_oth : ∀ Y ∈ (accClasses G c₀ iS).erase X, colorClass c' Y = colorClass c₀ Y := by
      intro Y hY; ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      have hYX := (Finset.mem_erase.mp hY).1; have hYacc := (Finset.mem_erase.mp hY).2
      rcases hc'_case z with ⟨rfl, hfz⟩ | ⟨rfl, hfz⟩ | ⟨hzB, _, hfz⟩ | ⟨hzB, _, hfz⟩ | ⟨_, _, _, _, hfz⟩
      · exact ⟨fun h => False.elim (hYX (hfz.symm.trans h).symm), fun h => False.elim (hu1_notAcc (h ▸ hYacc))⟩
      · exact ⟨fun h => False.elim (hiL_notAcc ((hfz.symm.trans h) ▸ hYacc)), fun h => False.elim (hYX (h.symm.trans (Finset.mem_filter.mp hcX).2))⟩
      · exact ⟨fun h => False.elim (hi₀_notAcc ((hfz.symm.trans h) ▸ hYacc)), fun h => False.elim ((Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hzB).2).2).2 (h ▸ hYacc))⟩
      · exact ⟨fun h => False.elim (hiL_notAcc ((hfz.symm.trans h) ▸ hYacc)), fun h => False.elim ((Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hzB).2).2).2 (h ▸ hYacc))⟩
      · rw [hfz]
    have hc'_X : colorClass c' X = insert u₁ ((colorClass c₀ X).erase c) := by
      ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      rcases hc'_case z with ⟨rfl, hfz⟩ | ⟨rfl, hfz⟩ | ⟨hzB, _, hfz⟩ | ⟨hzB, _, hfz⟩ | ⟨hzu, hzc, _, _, hfz⟩
      · exact ⟨fun _ => Or.inl rfl, fun _ => hfz⟩
      · exact ⟨fun h => False.elim (hXL (hfz.symm.trans h).symm), fun h => by rcases h with rfl | ⟨h2, _⟩; exact False.elim (hc_notB hu1B); exact False.elim (h2 rfl)⟩
      · exact ⟨fun h => False.elim (hi₀_notAcc ((hfz.symm.trans h) ▸ hXacc)), fun h => by rcases h with rfl | ⟨_, hX0⟩; exact False.elim ((Finset.mem_erase.mp hzB).1 rfl); exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hzB).2).2).2 (hX0 ▸ hXacc))⟩
      · exact ⟨fun h => False.elim (hXL (hfz.symm.trans h).symm), fun h => by rcases h with rfl | ⟨_, hX0⟩; exact False.elim ((Finset.mem_erase.mp hzB).1 rfl); exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hzB).2).2).2 (hX0 ▸ hXacc))⟩
      · rw [hfz]; exact ⟨fun h => Or.inr ⟨hzc, h⟩, fun h => by rcases h with rfl | ⟨_, hX0⟩; exact False.elim (hzu rfl); exact hX0⟩
    have hc'_i0_card : (colorClass c' i₀).card = s := by
      have hbij : (colorClass c' i₀).card = (colorClass g j₁).card := by
        refine Finset.card_bij (fun z hz => ⟨z, ?_⟩) ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
        · have hfz := (Finset.mem_filter.mp hz).2
          rcases hc'_case z with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hzB, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, hzA, h⟩
          · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ hXacc))
          · exact False.elim (hi₀_ne_L (h.symm.trans hfz).symm)
          · exact hzB
          · exact False.elim (hi₀_ne_L (h.symm.trans hfz).symm)
          · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ hzA))
        · intro z hz; have hfz := (Finset.mem_filter.mp hz).2
          rcases hc'_case z with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, hgz, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, hzA, h⟩
          · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ hXacc))
          · exact False.elim (hi₀_ne_L (h.symm.trans hfz).symm)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz⟩
          · exact False.elim (hi₀_ne_L (h.symm.trans hfz).symm)
          · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ hzA))
        · intro q hq; have hgq := (Finset.mem_filter.mp hq).2
          have hq_nu : q.1 ≠ u₁ := (Finset.mem_erase.mp q.2).1
          have hq_nc : q.1 ≠ c := fun h => hc_notB (h ▸ (Finset.mem_erase.mp q.2).2)
          have hq_er : q.1 ∈ (Bset G c₀ iS).erase u₁ := q.2
          exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [c', hq_nu, hq_nc, hq_er, ↓reduceDIte, ↓reduceIte, hgq]⟩, Subtype.ext rfl⟩
      rw [hbij, hg_equal.2 j₁]
    have hc'_iL_card : (colorClass c' iL).card = s + 1 := by
      have hbij : (colorClass c' iL).card = (insert c ((colorClass g j₀).image Subtype.val)).card := by
        refine Finset.card_bij (fun z _ => z) ?_ (fun _ _ _ _ h => h) ?_
        · intro z hz; have hfz := (Finset.mem_filter.mp hz).2
          rcases hc'_case z with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, _, h⟩ | ⟨hzB, hgz, _⟩ | ⟨_, _, _, hzA, h⟩
          · exact False.elim (hXL (h.symm.trans hfz))
          · exact Finset.mem_insert_self _ _
          · exact False.elim (hi₀_ne_L (h.symm.trans hfz))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨z, hzB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz⟩, rfl⟩))
          · exact False.elim (hiL_notAcc ((h.symm.trans hfz) ▸ hzA))
        · intro z hz; rcases Finset.mem_insert.mp hz with hzc | hz'
          · have hc_nu : c ≠ u₁ := fun h => hc_notB (h ▸ hu1B)
            exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [c', hc_nu, ↓reduceIte]⟩, hzc.symm⟩
          · rcases Finset.mem_image.mp hz' with ⟨q, hq, rfl⟩; have hgq := (Finset.mem_filter.mp hq).2
            have hq_nu : q.1 ≠ u₁ := (Finset.mem_erase.mp q.2).1
            have hq_nc : q.1 ≠ c := fun h => hc_notB (h ▸ (Finset.mem_erase.mp q.2).2)
            have hq_er : q.1 ∈ (Bset G c₀ iS).erase u₁ := q.2
            exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [c', hq_nu, hq_nc, hq_er, ↓reduceDIte, ↓reduceIte, hgq, hj_ne]⟩, rfl⟩
      have hc_ni : c ∉ (colorClass g j₀).image Subtype.val := fun h => by rcases Finset.mem_image.mp h with ⟨q, _, hq⟩; exact hc_notB (hq ▸ (Finset.mem_erase.mp q.2).2)
      rw [hbij, Finset.card_insert_of_notMem hc_ni, Finset.card_image_of_injective _ Subtype.val_injective, hg_equal.2 j₀]
    have hc'_near : IsNearColoring G r s c' iS iL := by
      refine ⟨hnear.1, hc'_prop, by rw [hc'_oth iS (Finset.mem_erase.mpr ⟨hXS.symm, mem_accClasses_self G c₀ iS⟩)]; exact hnear.2.2.1, hc'_iL_card, fun i hiS hiL => ?_⟩
      by_cases hiAcc : i ∈ accClasses G c₀ iS
      · by_cases hiX : i = X
        · subst i; rw [hc'_X, Finset.card_insert_of_notMem (fun h => hu1_notAcc (by rw [(Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2]; exact hXacc)),
            Finset.card_erase_add_one hcX]; exact hnear.2.2.2.2 X hiS hiL
        · rw [hc'_oth i (Finset.mem_erase.mpr ⟨hiX, hiAcc⟩)]; exact hnear.2.2.2.2 i hiS hiL
      · have hi_in : i ∈ inaccClasses G c₀ iS := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiAcc⟩
        rw [hinacc_eq] at hi_in
        rcases Finset.mem_insert.mp hi_in with hi0 | hL
        · rw [hi0]; exact hc'_i0_card
        · exact False.elim (hiL (Finset.mem_singleton.mp hL))
    have htrans_erX_gen : ∀ A B, ReachesIn G c₀ ((accClasses G c₀ iS).erase X) A B →
        ReachesIn G c' (accClasses G c₀ iS) A B := by
      intro A B hr; rcases hr with ⟨hA', hrt⟩
      refine ⟨(Finset.mem_erase.mp hA').2, ?_⟩
      induction hrt with
      | refl => exact .refl
      | @tail b c _ hstep ih =>
        rcases hstep with ⟨h1, h2, ⟨q, hne, hcq, hmiss⟩⟩
        have hq' : q ∈ colorClass c' b := by rw [hc'_oth b h1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq⟩
        exact Relation.ReflTransGen.tail ih ⟨(Finset.mem_erase.mp h1).2, (Finset.mem_erase.mp h2).2,
          ⟨q, hne, (Finset.mem_filter.mp hq').2, fun z hz => hmiss z (by rw [← hc'_oth c h2]; exact hz)⟩⟩
    have htrans_erX : ∀ Y ∈ (accClasses G c₀ iS).erase X, ReachesIn G c' (accClasses G c₀ iS) Y iS :=
      fun Y hY => htrans_erX_gen Y iS (hX_term.2.2 Y (Finset.mem_erase.mp hY).2 (Finset.mem_erase.mp hY).1)
    have hX_reach : ReachesIn G c' (accClasses G c₀ iS) X iS := by
      obtain ⟨p, _, _, hp_hd, hp_ls, hp_ch⟩ := exists_simple_path_of_reachesIn ((mem_accClasses_iff G c₀ iS X).mp hXacc)
      cases p with
      | nil => simp at hp_hd
      | cons A rest =>
        simp only [List.head?_cons, Option.some.injEq] at hp_hd; subst A
        cases rest with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hp_ls; exact False.elim (hXS hp_ls)
        | cons U₁ rest' =>
          rw [List.isChain_cons_cons] at hp_ch
          rcases hp_ch.1 with ⟨q, hXU, hcq, hmiss⟩
          have hU1_acc : U₁ ∈ accClasses G c₀ iS := (mem_accClasses_iff G c₀ iS U₁).mpr
            (reachesIn_of_chain (fun K _ => Finset.mem_univ K) (by simp) (by simpa [List.getLast?_cons_cons] using hp_ls) hp_ch.2)
          have hU1_er : U₁ ∈ (accClasses G c₀ iS).erase X := Finset.mem_erase.mpr ⟨hXU.symm, hU1_acc⟩
          have hq_nc : q ≠ c := fun h => hc_immov ⟨(Finset.mem_filter.mp hcX).2.symm ▸ hXacc, U₁, hU1_acc, by rw [← h, hcq]; exact hXU.symm, h ▸ hmiss⟩
          have hq_c'X : q ∈ colorClass c' X := by rw [hc'_X]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hq_nc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq⟩⟩))
          exact reachesIn_trans (reachesIn_step hXacc hU1_acc
            ⟨q, hXU, (Finset.mem_filter.mp hq_c'X).2, fun z hz => hmiss z (by rw [← hc'_oth U₁ hU1_er]; exact hz)⟩)
            (htrans_erX U₁ hU1_er)
    have hacc_sub : accClasses G c₀ iS ⊆ accClasses G c' iS := fun Y hY => (mem_accClasses_iff G c' iS Y).mpr (by
      by_cases hYX : Y = X
      · exact hYX ▸ reachesIn_mono (Finset.subset_univ _) hX_reach
      · exact reachesIn_mono (Finset.subset_univ _) (htrans_erX Y (Finset.mem_erase.mpr ⟨hYX, hY⟩)))
    have hw_c' : c' w = i₀ := by
      have hw_nc : w ≠ c := fun h => hc_notB (h ▸ hwB)
      have hw_er : w ∈ (Bset G c₀ iS).erase u₁ := wS.2
      have hgw : g ⟨w, hw_er⟩ = j₁ := hsame.symm
      simp only [c', hw_ne1, hw_nc, hw_er, hgw, ↓reduceDIte, ↓reduceIte]
    have hw_miss_c'X : ∀ z ∈ colorClass c' X, ¬ G.Adj w z := fun z hz hadj => by
      rw [hc'_X] at hz
      rcases Finset.mem_insert.mp hz with rfl | hzX
      · exact hw_nadj1 hadj
      · have hm : z ∈ N_in G (colorClass c₀ X) w := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hzX).2⟩
        rw [hw_soloX] at hm; exact (Finset.mem_erase.mp hzX).1 (Finset.mem_singleton.mp hm)
    have hi0_acc' : i₀ ∈ accClasses G c' iS := (mem_accClasses_iff G c' iS i₀).mpr
      (reachesIn_trans (reachesIn_step (Finset.mem_univ i₀) (Finset.mem_univ X) ⟨w, fun h => hi₀_notAcc (h ▸ hXacc), hw_c', hw_miss_c'X⟩)
        ((mem_accClasses_iff G c' iS X).mp (hacc_sub hXacc)))
    have hlt : accCount G c₀ iS < accCount G c' iS := by
      have h1 := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hi0_acc', hacc_sub⟩)
      rw [Finset.card_insert_of_notMem hi₀_notAcc] at h1; unfold accCount; omega
    have := hmax.2 c' iS iL hc'_near; omega
  · -- Case 2: `g u2S ≠ g wS` → replace `w` by `c` in `B₀`, put `{u₁, w}` in `X`, shift `X → ... → iS` → equal coloring!
    let D_new : Finset V := insert c (((Bset G c₀ iS).erase u₁).erase w)
    let A_new : Finset V := insert u₁ (insert w ((Aset G c₀ iS).erase c))
    have hA_compl : Aset G c₀ iS = Finset.univ \ Bset G c₀ iS := by
      ext z; simp only [Aset, Bset, inaccClasses, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    have hc_inA : c ∈ Aset G c₀ iS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcX).2.symm ▸ hXacc⟩
    have hcompl : Finset.univ \ D_new = A_new := by
      dsimp only [D_new, A_new]; rw [hA_compl]; ext z
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      have h1c : u₁ ≠ c := fun h => hc_notB (h ▸ hu1B)
      have hwc : w ≠ c := fun h => hc_notB (h ▸ hwB)
      by_cases h1 : z = u₁
      · subst h1; simp [h1c]
      · by_cases h2 : z = w
        · subst h2; simp [h1, hwc]
        · by_cases h3 : z = c
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    have hcard_Dnew : D_new.card = inaccCount G c₀ iS * s := by
      have h1 : c ∉ ((Bset G c₀ iS).erase u₁).erase w := fun h => hc_notB (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
      have h2 := Finset.card_insert_of_notMem h1
      have h3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hw_ne1, hwB⟩ : w ∈ (Bset G c₀ iS).erase u₁)
      have h4 := Finset.card_erase_add_one hu1B
      have h5 := (card_Aset_and_Bset hnear hmin.hfail).2
      dsimp only [D_new]; omega
    let g' : ↥(D_new : Set V) → Fin 2 := fun z =>
      if hzc : z.1 = c then g wS
      else g ⟨z.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left hzc)).2⟩
    have hg'_prop : IsProper (G.induce (D_new : Set V)) g' := by
      intro a b' hab hEq
      by_cases hac : a.1 = c
      · by_cases hbc : b'.1 = c
        · exact hab.ne (Subtype.ext (hac.trans hbc.symm))
        · have hb_er := (Finset.mem_insert.mp (Finset.mem_coe.mp b'.2)).resolve_left hbc
          have hm : b'.1 ∈ N_in G (Bset G c₀ iS) c := mem_N_in.mpr ⟨hac ▸ hab, (Finset.mem_erase.mp (Finset.mem_erase.mp hb_er).2).2⟩
          rw [hN_c_B0] at hm
          rcases Finset.mem_insert.mp hm with hbu | hm1
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hb_er).2).1 hbu
          · rcases Finset.mem_insert.mp hm1 with hbu2 | hbw
            · simp only [g', hac, hbc, ↓reduceDIte] at hEq
              have hsub : (⟨b'.1, (Finset.mem_erase.mp hb_er).2⟩ : ↥((Bset G c₀ iS).erase u₁ : Set V)) = u2S := Subtype.ext hbu2
              rw [hsub] at hEq; exact hsame hEq.symm
            · exact (Finset.mem_erase.mp hb_er).1 (Finset.mem_singleton.mp hbw)
      · by_cases hbc : b'.1 = c
        · have ha_er := (Finset.mem_insert.mp (Finset.mem_coe.mp a.2)).resolve_left hac
          have hm : a.1 ∈ N_in G (Bset G c₀ iS) c := mem_N_in.mpr ⟨hbc ▸ hab.symm, (Finset.mem_erase.mp (Finset.mem_erase.mp ha_er).2).2⟩
          rw [hN_c_B0] at hm
          rcases Finset.mem_insert.mp hm with hau | hm1
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp ha_er).2).1 hau
          · rcases Finset.mem_insert.mp hm1 with hau2 | haw
            · simp only [g', hac, hbc, ↓reduceDIte] at hEq
              have hsub : (⟨a.1, (Finset.mem_erase.mp ha_er).2⟩ : ↥((Bset G c₀ iS).erase u₁ : Set V)) = u2S := Subtype.ext hau2
              rw [hsub] at hEq; exact hsame hEq
            · exact (Finset.mem_erase.mp ha_er).1 (Finset.mem_singleton.mp haw)
        · simp only [g', hac, hbc, ↓reduceDIte] at hEq
          exact hg_equal.1 ⟨a.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp a.2)).resolve_left hac)).2⟩
            ⟨b'.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp b'.2)).resolve_left hbc)).2⟩ hab hEq
    have hg'_sz : ∀ k : Fin 2, (colorClass g' k).card = s := by
      intro k; by_cases hkw : k = g wS
      · subst hkw
        have hbij : (colorClass g' (g wS)).card = (insert c (((colorClass g (g wS)).erase wS).image Subtype.val)).card := by
          refine Finset.card_bij (fun z _ => z.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro z hz; have hfz := (Finset.mem_filter.mp hz).2
            by_cases hzc : z.1 = c
            · exact Finset.mem_insert.mpr (Or.inl hzc)
            · simp only [g', hzc, ↓reduceDIte] at hfz
              have hz_er := (Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left hzc
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
                ⟨⟨z.1, (Finset.mem_erase.mp hz_er).2⟩, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hz_er).1 (congrArg Subtype.val h),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩⟩, rfl⟩))
          · intro y hy; rcases Finset.mem_insert.mp hy with hyc | hy'
            · exact ⟨⟨c, Finset.mem_insert_self _ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [g', ↓reduceDIte]⟩, hyc.symm⟩
            · rcases Finset.mem_image.mp hy' with ⟨q, hq, rfl⟩
              have hqw : q.1 ≠ w := fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h)
              have hqc : q.1 ≠ c := fun h => hc_notB (h ▸ (Finset.mem_erase.mp q.2).2)
              exact ⟨⟨q.1, Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hqw, q.2⟩))⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [g', hqc, ↓reduceDIte]; exact (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2⟩, rfl⟩
        have hc_ni : c ∉ ((colorClass g (g wS)).erase wS).image Subtype.val := fun h => by rcases Finset.mem_image.mp h with ⟨q, _, hq⟩; exact hc_notB (hq ▸ (Finset.mem_erase.mp q.2).2)
        rw [hbij, Finset.card_insert_of_notMem hc_ni, Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_erase_add_one (show wS ∈ colorClass g (g wS) from Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩), hg_equal.2 (g wS)]
      · have hbij : (colorClass g' k).card = (colorClass g k).card := by
          refine Finset.card_bij (fun z hz => ⟨z.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun q : ↥((Bset G c₀ iS).erase u₁ : Set V) => q.1) h)) ?_
          · have hfz := (Finset.mem_filter.mp hz).2
            by_cases hzc : z.1 = c
            · simp [g', hzc] at hfz; exact False.elim (hkw hfz.symm)
            · exact (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left hzc)).2
          · intro z hz; have hfz := (Finset.mem_filter.mp hz).2
            by_cases hzc : z.1 = c
            · simp [g', hzc] at hfz; exact False.elim (hkw hfz.symm)
            · simp only [g', hzc, ↓reduceDIte] at hfz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩
          · intro q hq; have hgq := (Finset.mem_filter.mp hq).2
            have hqw : q.1 ≠ w := fun h => hkw (hgq.symm.trans (congrArg g (Subtype.ext h)))
            have hqc : q.1 ≠ c := fun h => hc_notB (h ▸ (Finset.mem_erase.mp q.2).2)
            exact ⟨⟨q.1, Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hqw, q.2⟩))⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [g', hqc, ↓reduceDIte]; exact hgq⟩, Subtype.ext rfl⟩
        rw [hbij, hg_equal.2 k]
    have hbal : EquitablyColorableFin (G.induce (D_new : Set V)) (inaccCount G c₀ iS) := by
      rw [hb_eq]; exact ⟨g', hg'_prop, fun i j => by change (colorClass g' i).card ≤ (colorClass g' j).card + 1; rw [hg'_sz i, hg'_sz j]; omega⟩
    -- Put `{u₁, w}` in `X` and shift `X → U₁ → ... → iS`!
    let f0 : ↥(A_new : Set V) → Fin r := fun z => if z.1 = u₁ ∨ z.1 = w then X else c₀ z.1
    have hu1_notA : u₁ ∉ Aset G c₀ iS := by rw [hA_compl]; simp [hu1B]
    have hw_notA : w ∉ Aset G c₀ iS := by rw [hA_compl]; simp [hwB]
    have hf0_prop : IsProper (G.induce (A_new : Set V)) f0 := by
      intro a b' hab hEq
      have hmissX : ∀ q, (q = u₁ ∨ q = w) → ∀ y ∈ colorClass c₀ X, y ≠ c → ¬ G.Adj q y := by
        intro q hq y hy hne hadj
        rcases hq with hq1 | hq2
        · have hm : y ∈ N_in G (colorClass c₀ X) u₁ := mem_N_in.mpr ⟨hq1 ▸ hadj, hy⟩
          rw [hu1_soloX] at hm; exact hne (Finset.mem_singleton.mp hm)
        · have hm : y ∈ N_in G (colorClass c₀ X) w := mem_N_in.mpr ⟨hq2 ▸ hadj, hy⟩
          rw [hw_soloX] at hm; exact hne (Finset.mem_singleton.mp hm)
      by_cases ha : a.1 = u₁ ∨ a.1 = w <;> by_cases hb : b'.1 = u₁ ∨ b'.1 = w <;> simp only [f0, ha, hb, ↓reduceIte] at hEq
      · rcases ha with ha1 | ha1 <;> rcases hb with hb1 | hb1
        · exact hab.ne (Subtype.ext (ha1.trans hb1.symm))
        · exact hw_nadj1 (ha1 ▸ hb1 ▸ hab.symm)
        · exact hw_nadj1 (ha1 ▸ hb1 ▸ hab)
        · exact hab.ne (Subtype.ext (ha1.trans hb1.symm))
      · push Not at hb
        have hbc := (Finset.mem_erase.mp (((Finset.mem_insert.mp (Finset.mem_coe.mp b'.2)).resolve_left hb.1 |> Finset.mem_insert.mp).resolve_left hb.2)).1
        exact hmissX a.1 ha b'.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩) hbc hab
      · push Not at ha
        have hac := (Finset.mem_erase.mp (((Finset.mem_insert.mp (Finset.mem_coe.mp a.2)).resolve_left ha.1 |> Finset.mem_insert.mp).resolve_left ha.2)).1
        exact hmissX b'.1 hb a.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩) hac hab.symm
      · exact hnear.2.1 a.1 b'.1 hab hEq
    have hf0_oth : ∀ Y ∈ (accClasses G c₀ iS).erase X, ∀ z : ↥(A_new : Set V), f0 z = Y ↔ z.1 ∈ colorClass c₀ Y := by
      intro Y hY z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      have hYX := (Finset.mem_erase.mp hY).1; have hYacc := (Finset.mem_erase.mp hY).2
      by_cases h1 : z.1 = u₁ ∨ z.1 = w
      · simp only [f0, h1, ↓reduceIte]
        exact ⟨fun h => False.elim (hYX h.symm), fun h => False.elim (by rcases h1 with hz1 | hz1; exact hu1_notA (hz1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hYacc⟩); exact hw_notA (hz1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hYacc⟩))⟩
      · simp only [f0, h1, ↓reduceIte]
    have hf0_in_acc : ∀ z : ↥(A_new : Set V), f0 z ∈ accClasses G c₀ iS := fun z => by
      by_cases h1 : z.1 = u₁ ∨ z.1 = w
      · simp [f0, h1, hXacc]
      · simp only [f0, h1, ↓reduceIte]; push Not at h1
        exact (Finset.mem_filter.mp (Finset.mem_erase.mp (((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left h1.1 |> Finset.mem_insert.mp).resolve_left h1.2)).2).2
    have hf0_reach : ReachesIn (G.induce (A_new : Set V)) f0 (accClasses G c₀ iS) X iS := by
      have htr_gen : ∀ A B, ReachesIn G c₀ ((accClasses G c₀ iS).erase X) A B →
          ReachesIn (G.induce (A_new : Set V)) f0 (accClasses G c₀ iS) A B := by
        intro A B hr; rcases hr with ⟨hA', hrt⟩
        refine ⟨(Finset.mem_erase.mp hA').2, ?_⟩
        induction hrt with
        | refl => exact .refl
        | tail _ hstep ih =>
          rcases hstep with ⟨h1, h2, ⟨q, hne, hcq, hmiss⟩⟩
          have hq_nc : q ≠ c := fun h => (Finset.mem_erase.mp h1).1 (hcq.symm.trans (h ▸ (Finset.mem_filter.mp hcX).2))
          have hqA : q ∈ A_new := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
            (Finset.mem_erase.mpr ⟨hq_nc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq.symm ▸ (Finset.mem_erase.mp h1).2⟩⟩))))
          exact Relation.ReflTransGen.tail ih ⟨(Finset.mem_erase.mp h1).2, (Finset.mem_erase.mp h2).2,
            ⟨⟨q, hqA⟩, hne, (hf0_oth _ h1 ⟨q, hqA⟩).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq⟩),
              fun z hz => hmiss z.1 ((hf0_oth _ h2 z).mp (Finset.mem_filter.mp hz).2)⟩⟩
      obtain ⟨p, _, _, hp_hd, hp_ls, hp_ch⟩ := exists_simple_path_of_reachesIn ((mem_accClasses_iff G c₀ iS X).mp hXacc)
      cases p with
      | nil => simp at hp_hd
      | cons A rest =>
        simp only [List.head?_cons, Option.some.injEq] at hp_hd; subst A
        cases rest with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hp_ls; exact False.elim (hXS hp_ls)
        | cons U₁ rest' =>
          rw [List.isChain_cons_cons] at hp_ch; rcases hp_ch.1 with ⟨q, hXU, hcq, hmiss⟩
          have hU1_acc : U₁ ∈ accClasses G c₀ iS := (mem_accClasses_iff G c₀ iS U₁).mpr
            (reachesIn_of_chain (fun K _ => Finset.mem_univ K) (by simp) (by simpa [List.getLast?_cons_cons] using hp_ls) hp_ch.2)
          have hU1_er : U₁ ∈ (accClasses G c₀ iS).erase X := Finset.mem_erase.mpr ⟨hXU.symm, hU1_acc⟩
          have hq_nc : q ≠ c := fun h => hc_immov ⟨(Finset.mem_filter.mp hcX).2.symm ▸ hXacc, U₁, hU1_acc, by rw [← h, hcq]; exact hXU.symm, h ▸ hmiss⟩
          have hqA : q ∈ A_new := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
            (Finset.mem_erase.mpr ⟨hq_nc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq.symm ▸ hXacc⟩⟩))))
          have hfq : f0 ⟨q, hqA⟩ = X := by
            have hq1 : q ≠ u₁ := fun h => hu1_notA (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq.symm ▸ hXacc⟩)
            have hq2 : q ≠ w := fun h => hw_notA (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq.symm ▸ hXacc⟩)
            simp [f0, hq1, hq2, hcq]
          exact reachesIn_trans (reachesIn_step hXacc hU1_acc
            ⟨⟨q, hqA⟩, hXU, hfq, fun z hz => hmiss z.1 ((hf0_oth U₁ hU1_er z).mp (Finset.mem_filter.mp hz).2)⟩)
            (htr_gen U₁ iS (hX_term.2.2 U₁ hU1_acc hXU.symm))
    obtain ⟨q, hq_nd, hq_mem, hq_hd, hq_ls, hq_ch⟩ := exists_simple_path_of_reachesIn hf0_reach
    obtain ⟨f1, hf1_prop, _, _, _, hf1_moved, _, hf1_sizes⟩ := shift_simple_path_keep_last hf0_prop hq_nd hq_hd hq_ls hq_ch
    let fA : ↥(Finset.univ \ D_new : Finset V) → Fin r := fun z => f1 ⟨z.1, hcompl ▸ z.2⟩
    refine hmin.hfail (equal_coloring_of_split hcard_Dnew hbal fA (fun a b' hab hEq => hf1_prop ⟨a.1, hcompl ▸ a.2⟩ ⟨b'.1, hcompl ▸ b'.2⟩ hab hEq) (fun z => ?_) (fun U hU => ?_))
    · by_cases hEq : f1 ⟨z.1, hcompl ▸ z.2⟩ = f0 ⟨z.1, hcompl ▸ z.2⟩
      · change f1 ⟨z.1, hcompl ▸ z.2⟩ ∈ accClasses G c₀ iS; rw [hEq]; exact hf0_in_acc _
      · exact hq_mem _ (hf1_moved _ hEq).2.2
    · have hbij_fA : (Finset.univ.filter (fun z => fA z = U)).card = (colorClass f1 U).card :=
        Finset.card_bij (fun z _ => ⟨z.1, hcompl ▸ z.2⟩) (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
          (fun _ _ _ _ h => Subtype.ext (congrArg (fun q : ↥(A_new : Set V) => q.1) h))
          (fun q hq => ⟨⟨q.1, hcompl.symm ▸ q.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, Subtype.ext rfl⟩)
      rw [hbij_fA]
      have hsz0 : (colorClass f0 U).card = if U = X then s + 1 else if U = iS then s - 1 else s := by
        by_cases hUX : U = X
        · subst U; simp only [↓reduceIte]
          have hbij : (colorClass f0 X).card = (insert u₁ (insert w ((colorClass c₀ X).erase c))).card := by
            refine Finset.card_bij (fun z _ => z.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
            · intro z hz; have hfz := (Finset.mem_filter.mp hz).2
              by_cases h1 : z.1 = u₁
              · exact Finset.mem_insert.mpr (Or.inl h1)
              · by_cases h2 : z.1 = w
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h2)))
                · have h12 : ¬ (z.1 = u₁ ∨ z.1 = w) := by tauto
                  simp only [f0, h12, ↓reduceIte] at hfz
                  have hzc := (Finset.mem_erase.mp (((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left h1 |> Finset.mem_insert.mp).resolve_left h2)).1
                  exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hzc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩⟩))))
            · intro y hy; rcases Finset.mem_insert.mp hy with hy1 | hy'
              · exact ⟨⟨u₁, Finset.mem_insert_self _ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [f0, true_or, ↓reduceIte]⟩, hy1.symm⟩
              · rcases Finset.mem_insert.mp hy' with hy2 | hy3
                · exact ⟨⟨w, Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [f0, or_true, ↓reduceIte]⟩, hy2.symm⟩
                · have hyc := (Finset.mem_erase.mp hy3).1; have hyX := (Finset.mem_erase.mp hy3).2
                  have hy_n1 : y ≠ u₁ := fun h => hu1_notA (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyX).2.symm ▸ hXacc⟩)
                  have hy_nw : y ≠ w := fun h => hw_notA (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyX).2.symm ▸ hXacc⟩)
                  have hyA : y ∈ A_new := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
                    (Finset.mem_erase.mpr ⟨hyc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyX).2.symm ▸ hXacc⟩⟩))))
                  exact ⟨⟨y, hyA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [f0, hy_n1, hy_nw, or_self, ↓reduceIte]; exact (Finset.mem_filter.mp hyX).2⟩, rfl⟩
          have hw_notXer : w ∉ (colorClass c₀ X).erase c := fun h => by
            have hcw : c₀ w = X := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
            exact hw_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw.symm ▸ hXacc⟩)
          have hu1_not_ins : u₁ ∉ insert w ((colorClass c₀ X).erase c) := fun h => by
            rcases Finset.mem_insert.mp h with hu1w | h'
            · exact hw_ne1 hu1w.symm
            · have hcu1 : c₀ u₁ = X := (Finset.mem_filter.mp (Finset.mem_erase.mp h').2).2
              exact hu1_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu1.symm ▸ hXacc⟩)
          rw [hbij, Finset.card_insert_of_notMem hu1_not_ins, Finset.card_insert_of_notMem hw_notXer]
          have h1 := Finset.card_erase_add_one hcX; have h2 := hnear.2.2.2.2 X hXS hXL; omega
        · simp only [hUX, ↓reduceIte]
          have hU_er : U ∈ (accClasses G c₀ iS).erase X := Finset.mem_erase.mpr ⟨hUX, hU⟩
          have hbij : (colorClass f0 U).card = (colorClass c₀ U).card :=
            Finset.card_bij (fun z _ => z.1) (fun z hz => (hf0_oth U hU_er z).mp (Finset.mem_filter.mp hz).2)
              (fun _ _ _ _ h => Subtype.ext h) (fun y hy => by
                have hyc : y ≠ c := fun h => hUX ((Finset.mem_filter.mp hy).2.symm.trans (h ▸ (Finset.mem_filter.mp hcX).2))
                have hyA : y ∈ A_new := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
                  (Finset.mem_erase.mpr ⟨hyc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.symm ▸ hU⟩⟩))))
                exact ⟨⟨y, hyA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf0_oth U hU_er ⟨y, hyA⟩).mpr hy⟩, rfl⟩)
          rw [hbij]
          by_cases hUS : U = iS
          · subst U; simp only [↓reduceIte]; have := hnear.2.2.1; omega
          · simp only [hUS, ↓reduceIte]; exact hnear.2.2.2.2 U hUS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hmin.hfail)).2 (h ▸ hU))
      rcases hf1_sizes hXS with ⟨hsX, hsS, hsOth⟩
      by_cases hUX : U = X
      · subst U; simp only [↓reduceIte] at hsz0; omega
      · by_cases hUS : U = iS
        · subst U; simp only [hUX, ↓reduceIte] at hsz0; have := hnear.2.2.1; omega
        · simp only [hUX, hUS, ↓reduceIte] at hsz0; rw [hsOth U hUX hUS, hsz0]

end ThirdSoloSection

/-! ## Part 3: Section 9.2 — Continuing (Substitution `uu' ↦ pu'`) or Stopping (Triangle Stop) -/

section TriangleSection
open Classical LocalCount

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ} {c₀ : V → Fin r} {iS iL X H : Fin r} {v : V}
variable {he : HelperExitData G c₀ iS X H v}

/-- Helper: in any `Trace`, a surviving center `x ∈ C` has the EXACT same neighbors in `D` as in `D₀`
(since no earlier deleted clique met `x`)! -/
lemma trace_center_nbrs_eq {b : ℕ} {M C₀ D₀ C D R : Finset V} {cs : List (CliqueStep V)}
    {H_g : SimpleGraph V} (htr : Trace G r b M C₀ D₀ cs C D H_g R)
    {x : V} (hxC : x ∈ C) :
    N_in G D x = N_in G D₀ x := by
  induction htr with
  | start => rfl
  | @snoc cs cent pay logs deleted P Q _ _ i edgeData prev step ih =>
    have hx_ne : x ≠ i := (Finset.mem_erase.mp hxC).1
    have hx_cent : x ∈ cent := (Finset.mem_erase.mp hxC).2
    rw [← ih hx_cent]
    ext z; simp only [mem_N_in, Finset.mem_sdiff]
    refine ⟨fun ⟨hadj, hz, _⟩ => ⟨hadj, hz⟩, fun ⟨hadj, hz⟩ => ⟨hadj, hz, fun hdel => ?_⟩⟩
    have hm : x ∈ N_in G cent z := mem_N_in.mpr ⟨hadj.symm, hx_cent⟩
    rw [step.cut.solo z hdel] at hm
    exact hx_ne (Finset.mem_singleton.mp hm)

/-- Helper: in a connected 2-regular subset `Q` (`degIn G Q z = 2`), any triangle `{a, b', c} ⊆ Q` equals `Q`! -/
lemma eq_triangle_of_connected_two_reg {Q : Finset V}
    (hconn : (G.induce (Q : Set V)).Connected)
    (hdeg2 : ∀ z ∈ Q, degIn G Q z = 2)
    {a b' c : V} (ha : a ∈ Q) (hb : b' ∈ Q) (hc : c ∈ Q)
    (hab : G.Adj a b') (hac : G.Adj a c) (hbc : G.Adj b' c) :
    Q = {a, b', c} := by
  let T : Finset V := {a, b', c}
  have hT_sub : T ⊆ Q := Finset.insert_subset_iff.mpr ⟨ha, Finset.insert_subset_iff.mpr ⟨hb, Finset.singleton_subset_iff.mpr hc⟩⟩
  have hT_closed : ∀ x ∈ T, ∀ y ∈ Q, G.Adj x y → y ∈ T := by
    intro x hx y hy hxy
    have hN_eq : ∀ u v₁ v₂ : V, u ∈ Q → v₁ ∈ T → v₂ ∈ T → v₁ ≠ v₂ → G.Adj u v₁ → G.Adj u v₂ → N_in G Q u = {v₁, v₂} := by
      intro u v₁ v₂ hu hv₁ hv₂ hne h1 h2
      have hsub : ({v₁, v₂} : Finset V) ⊆ N_in G Q u :=
        Finset.insert_subset_iff.mpr ⟨mem_N_in.mpr ⟨h1, hT_sub hv₁⟩, Finset.singleton_subset_iff.mpr (mem_N_in.mpr ⟨h2, hT_sub hv₂⟩)⟩
      have hle : (N_in G Q u).card ≤ ({v₁, v₂} : Finset V).card := by
        rw [Finset.card_pair hne]; exact (hdeg2 u hu).le
      exact (Finset.eq_of_subset_of_card_le hsub hle).symm
    rcases Finset.mem_insert.mp hx with hxa | hx1
    · have hN := hN_eq a b' c ha (by simp [T]) (by simp [T]) hbc.ne hab hac
      have hm : y ∈ N_in G Q a := mem_N_in.mpr ⟨hxa ▸ hxy, hy⟩; rw [hN] at hm
      rcases Finset.mem_insert.mp hm with h1 | h2
      · rw [h1]; simp [T]
      · rw [Finset.mem_singleton.mp h2]; simp [T]
    · rcases Finset.mem_insert.mp hx1 with hxb | hx2
      · have hN := hN_eq b' a c hb (by simp [T]) (by simp [T]) hac.ne hab.symm hbc
        have hm : y ∈ N_in G Q b' := mem_N_in.mpr ⟨hxb ▸ hxy, hy⟩; rw [hN] at hm
        rcases Finset.mem_insert.mp hm with h1 | h2
        · rw [h1]; simp [T]
        · rw [Finset.mem_singleton.mp h2]; simp [T]
      · have hxc := Finset.mem_singleton.mp hx2
        have hN := hN_eq c a b' hc (by simp [T]) (by simp [T]) hab.ne hac.symm hbc.symm
        have hm : y ∈ N_in G Q c := mem_N_in.mpr ⟨hxc ▸ hxy, hy⟩; rw [hN] at hm
        rcases Finset.mem_insert.mp hm with h1 | h2
        · rw [h1]; simp [T]
        · rw [Finset.mem_singleton.mp h2]; simp [T]
  refine Finset.Subset.antisymm (fun z hz => ?_) hT_sub
  obtain ⟨w⟩ := hconn ⟨a, ha⟩ ⟨z, hz⟩
  have hwalk : ∀ {p q : ↥(Q : Set V)}, (G.induce (Q : Set V)).Walk p q → p.1 ∈ T → q.1 ∈ T := by
    intro p q w'; induction w' with
    | nil => intro hp; exact hp
    | @cons p₁ p₂ _ h12 _ ih => intro hp1; exact ih (hT_closed p₁.1 hp1 p₂.1 p₂.2 h12)
  exact hwalk w (by simp [T])

/-- Helper: `compFinset G D C` induces a connected subgraph of `G`! -/
lemma compFinset_connected {D : Finset V} (C : (G.induce (D : Set V)).ConnectedComponent) :
    (G.induce (compFinset G D C : Set V)).Connected := by
  obtain ⟨z₀, hz₀⟩ := C.nonempty_supp
  have hz₀_mem : z₀.1 ∈ compFinset G D C := mem_compFinset.mpr ⟨Finset.mem_coe.mp z₀.2, hz₀⟩
  refine { preconnected := fun x y => ?_, nonempty := ⟨⟨z₀.1, hz₀_mem⟩⟩ }
  have hxC := (mem_compFinset.mp x.2).choose_spec
  have hyC := (mem_compFinset.mp y.2).choose_spec
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hxC.trans hyC.symm)
  have hwalk : ∀ {a b' : ↥(D : Set V)}, (G.induce (D : Set V)).Walk a b' →
      (ha : a.1 ∈ compFinset G D C) → (hb : b'.1 ∈ compFinset G D C) →
      (G.induce (compFinset G D C : Set V)).Reachable ⟨a.1, ha⟩ ⟨b'.1, hb⟩ := by
    intro a b' w'; induction w' with
    | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
    | @cons a₁ a₂ a₃ h12 w'' ih =>
      intro ha1 ha3
      have ha2 : a₂.1 ∈ compFinset G D C := compFinset_closed C ha1 a₂.2 h12
      exact SimpleGraph.Reachable.trans
        (SimpleGraph.Adj.reachable (show (G.induce (compFinset G D C : Set V)).Adj ⟨a₁.1, ha1⟩ ⟨a₂.1, ha2⟩ from h12))
        (ih ha2 ha3)
  exact hwalk w x.2 y.2

/-- **Section 9.2 Case A (`triangle_substitution_props`)**:
At `b = 2`, when a hard cycle `Q` (with insertion `p = ar.p_last`) meets its earliest prescribed pair
`st.clique = {u, u'}` at center `c = st.center` AND `G.Adj p c`:
1. `Q = {p, u, u'}` is a triangle (`G.Adj p u ∧ G.Adj p u'`).
2. There exist `u_pick, u_keep` with `{u_pick, u_keep} = {u, u'}` such that `¬ G.Adj v u_pick`,
   `N_in G (Bset G c₀ iS) u_pick = {u_keep}`, `st.portEdge = none`, and `G.Adj v c`! -/
theorem ActiveRun.triangle_substitution_props (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G) (hmax : HasMaxAccess G r s c₀ iS iL)
    (hb_eq : inaccCount G c₀ iS = 2) (hclean : IsClean G c₀ iS)
    (hX_term : IsTerminal G c₀ iS X) (hsurv : ar.hs.SurvivesXSwap)
    (hvB : v ∈ Bset G c₀ iS)
    (red : ReductionData G s c₀ iS X)
    (C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent)
    (hC : IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    {k : ℕ} (hk : k < red.steps.length) {u u' : V}
    (huu'_ne : u ≠ u') (hcl_eq : (red.steps[k]'hk).clique = {u, u'}) (huu'_adj : G.Adj u u')
    (huP : u ∈ (compFinset G ar.hs.Dcur C).erase ar.p_last)
    (hu'P : u' ∈ (compFinset G ar.hs.Dcur C).erase ar.p_last)
    (hmin_k : ∀ (j : ℕ) (hj : j < k), Disjoint (red.steps[j]'(lt_trans hj hk)).clique ((compFinset G ar.hs.Dcur C).erase ar.p_last))
    (hp_c : G.Adj ar.p_last (red.steps[k]'hk).center) :
    let Q := compFinset G ar.hs.Dcur C
    let st := red.steps[k]'hk
    Q = {ar.p_last, u, u'} ∧ G.Adj ar.p_last u ∧ G.Adj ar.p_last u' ∧
    st.portEdge = none ∧ G.Adj v st.center ∧
    ∃ u_pick u_keep : V,
      ({u_pick, u_keep} : Finset V) = {u, u'} ∧ u_pick ≠ u_keep ∧
      ¬ G.Adj u_pick v ∧ N_in G (Bset G c₀ iS) u_pick = {u_keep} ∧
      u_pick ∈ N_in G Q ar.p_last ∧
      N_in G (colorClass c₀ X) ar.p_last = {st.center} ∧
      N_in G (colorClass c₀ X) u_keep = {st.center} := by
  intro Q st
  have hb2 : 2 ≤ inaccCount G c₀ iS := by omega
  have hnear := hmax.1
  have hHneX := he.hH_ne_X
  have hXacc := hX_term.1
  have hX_er : X ∈ (accClasses G c₀ iS).erase H := Finset.mem_erase.mpr ⟨hHneX.symm, hXacc⟩
  rcases ar.fresh_hardComp hmin hnear hb2 C hC with ⟨hp_Q, hdel_all, _, hP_comp⟩
  rcases trace_step_at red.hsteps_props hk with ⟨Ck, Dk, Hk, Hn, _, _, Rk, htr_k, hstep_k⟩
  have hst_inv := (trace_invariants red.hsteps_props).2.2.1 st (List.getElem_mem hk)
  have hc_X0 : st.center ∈ colorClass c₀ X := hst_inv.1
  have hc_immov : ¬ IsMovable G c₀ iS st.center := fun hm => hst_inv.2.2.1 (Finset.mem_filter.mpr ⟨hc_X0, hm⟩)
  have hc_reg : IsRegular G r st.center := hst_inv.2.2.2.1
  have huQ : u ∈ Q := (Finset.mem_erase.mp huP).2
  have hu'Q : u' ∈ Q := (Finset.mem_erase.mp hu'P).2
  have hu_ne_p : u ≠ ar.p_last := (Finset.mem_erase.mp huP).1
  have hu'_ne_p : u' ≠ ar.p_last := (Finset.mem_erase.mp hu'P).1
  have huB : u ∈ Bset G c₀ iS := (Finset.mem_erase.mp (hP_comp.2.1 huP)).2
  have hu'B : u' ∈ Bset G c₀ iS := (Finset.mem_erase.mp (hP_comp.2.1 hu'P)).2
  have hcl_u : u ∈ st.clique := by rw [hcl_eq]; simp
  have hcl_u' : u' ∈ st.clique := by rw [hcl_eq]; simp
  have hu_c : G.Adj u st.center := (mem_N_in.mp (by rw [hstep_k.cut.solo u hcl_u]; exact Finset.mem_singleton_self _)).1
  have hu'_c : G.Adj u' st.center := (mem_N_in.mp (by rw [hstep_k.cut.solo u' hcl_u']; exact Finset.mem_singleton_self _)).1
  have hsoloX : ∀ z ∈ Q, G.Adj z st.center → N_in G (colorClass c₀ X) z = {st.center} := fun z hz hadj => by
    have h1 := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hz).2.2.2.1 X hX_er
    rcases Finset.card_eq_one.mp h1 with ⟨y, hy⟩
    have hm : st.center ∈ N_in G (colorClass c₀ X) z := mem_N_in.mpr ⟨hadj, hc_X0⟩
    rw [hy] at hm ⊢; rw [Finset.mem_singleton.mp hm]
  have hp_soloX := hsoloX ar.p_last hp_Q hp_c
  have hu_soloX := hsoloX u huQ hu_c
  have hu'_soloX := hsoloX u' hu'Q hu'_c
  have hu_solo_all := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC huQ).2.2.2.1
  have hu'_solo_all := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hu'Q).2.2.2.1
  -- 1. By `third_solo_adj` applied twice, `G.Adj ar.p_last u` and `G.Adj ar.p_last u'`!
  have hpu : G.Adj ar.p_last u := ar.hs.third_solo_adj hmin hmax hb_eq hsurv hc_X0 hc_immov hc_reg
    huB (compFinset_subset C huQ) hu_solo_all hu_soloX (hdel_all u huQ)
    (compFinset_subset C hu'Q) huu'_ne.symm hu'_c (compFinset_subset C hp_Q) hu_ne_p.symm hu'_ne_p.symm hp_soloX
  have hpu' : G.Adj ar.p_last u' := ar.hs.third_solo_adj hmin hmax hb_eq hsurv hc_X0 hc_immov hc_reg
    hu'B (compFinset_subset C hu'Q) hu'_solo_all hu'_soloX (hdel_all u' hu'Q)
    (compFinset_subset C huQ) huu'_ne hu_c (compFinset_subset C hp_Q) hu'_ne_p.symm hu_ne_p.symm hp_soloX
  -- 2. Since `Q` is connected and 2-regular, `Q = {ar.p_last, u, u'}`!
  have hQ_eq : Q = {ar.p_last, u, u'} :=
    eq_triangle_of_connected_two_reg (compFinset_connected C)
      (fun z hz => by have h1 := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hz).2.2.1; rw [hb_eq] at h1; exact h1)
      hp_Q huQ hu'Q hpu hpu' huu'_adj
  -- 3. Since `G[B₀]` is 2-colorable and `G.Adj u u'`, `v ∈ B₀` misses at least one of `u, u'`!
  have hex_pick : ∃ u_pick u_keep : V, ({u_pick, u_keep} : Finset V) = {u, u'} ∧ u_pick ≠ u_keep ∧ ¬ G.Adj u_pick v := by
    have hu_in : c₀ u ∈ inaccClasses G c₀ iS := (Finset.mem_filter.mp huB).2
    have hu'_in : c₀ u' ∈ inaccClasses G c₀ iS := (Finset.mem_filter.mp hu'B).2
    have hv_in : c₀ v ∈ inaccClasses G c₀ iS := (Finset.mem_filter.mp hvB).2
    have hne_col : c₀ u ≠ c₀ u' := fun h => hnear.2.1 u u' huu'_adj h
    have hinacc_eq : inaccClasses G c₀ iS = {c₀ u, c₀ u'} := by
      refine (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hu_in, Finset.singleton_subset_iff.mpr hu'_in⟩) ?_).symm
      rw [Finset.card_pair hne_col]
      change (inaccClasses G c₀ iS).card = 2 at hb_eq; omega
    rw [hinacc_eq] at hv_in
    rcases Finset.mem_insert.mp hv_in with hvu | hvu'
    · exact ⟨u, u', rfl, huu'_ne, fun h => hnear.2.1 u v h hvu.symm⟩
    · exact ⟨u', u, Finset.pair_comm u' u, huu'_ne.symm, fun h => hnear.2.1 u' v h (Finset.mem_singleton.mp hvu').symm⟩
  rcases hex_pick with ⟨u_pick, u_keep, hpair_eq, hpk_ne, hpk_miss_v⟩
  have hQer_eq : Q.erase ar.p_last = {u_pick, u_keep} := by
    rw [hQ_eq, Finset.erase_insert (by simp [hu_ne_p.symm, hu'_ne_p.symm]), hpair_eq]
  have hpk_adj : G.Adj u_pick u_keep := by
    have h1 : u_pick ∈ ({u, u'} : Finset V) := by rw [← hpair_eq]; simp
    have h2 : u_keep ∈ ({u, u'} : Finset V) := by rw [← hpair_eq]; simp
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact False.elim (hpk_ne rfl)
      · rw [Finset.mem_singleton.mp h2']; exact huu'_adj
    · rw [Finset.mem_singleton.mp h1'] at hpk_ne ⊢
      rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact huu'_adj.symm
      · exact False.elim (hpk_ne (Finset.mem_singleton.mp h2').symm)
  have hkeep_B : u_keep ∈ Bset G c₀ iS :=
    (Finset.mem_erase.mp (hP_comp.2.1 (by rw [hQer_eq]; simp))).2
  -- 4. `N_in G B₀ u_pick = {u_keep}`!
  have hN_B0_pick : N_in G (Bset G c₀ iS) u_pick = {u_keep} := by
    ext w; simp only [mem_N_in, Finset.mem_singleton]
    refine ⟨fun ⟨hadj, hwB⟩ => ?_, fun hEq => hEq ▸ ⟨hpk_adj, hkeep_B⟩⟩
    have hw_nv : w ≠ v := fun h => hpk_miss_v (h ▸ hadj)
    have hw_inP : w ∈ Q.erase ar.p_last := hP_comp.2.2.2 u_pick (by rw [hQer_eq]; simp) w (Finset.mem_erase.mpr ⟨hw_nv, hwB⟩) hadj
    rw [hQer_eq] at hw_inP
    rcases Finset.mem_insert.mp hw_inP with rfl | h2
    · exact False.elim (hadj.ne rfl)
    · exact Finset.mem_singleton.mp h2
  -- 5. `st.portEdge = none`!
  have hport_none : st.portEdge = none := by
    rcases hstep_k.update with ⟨f, _, hupd⟩
    generalize hpe : st.portEdge = o at hupd ⊢
    cases hupd with
    | missing _ _ _ => rfl
    | @edge t₁ p₁ t₂ p₂ hpp =>
      exfalso
      -- One of `t₁, t₂ ∈ st.clique = {u_pick, u_keep}` (`t₁ ≠ t₂`) equals `u_pick`!
      have hcl_pk : st.clique = {u_pick, u_keep} := hcl_eq.trans hpair_eq.symm
      have hex_q : ∃ q ∈ Dk \ st.clique, Hk.Adj u_pick q := by
        have ht1 := hpp.ht; have ht2 := hpp.ht'
        rw [hcl_pk] at ht1 ht2
        rcases Finset.mem_insert.mp ht1 with rfl | h1'
        · exact ⟨p₁, hpp.hp, hpp.e⟩
        · rcases Finset.mem_insert.mp ht2 with rfl | h2'
          · exact ⟨p₂, hpp.hp', hpp.e'⟩
          · exact False.elim (hpp.tt ((Finset.mem_singleton.mp h1').trans (Finset.mem_singleton.mp h2').symm))
      rcases hex_q with ⟨q, hq_sdiff, hHk_adj⟩
      have hq_not_cl : q ∉ st.clique := (Finset.mem_sdiff.mp hq_sdiff).2
      have hq_Dk : q ∈ Dk := (Finset.mem_sdiff.mp hq_sdiff).1
      obtain ⟨w_path, hw_B0, hw_int⟩ := trace_edge_expand htr_k (hstep_k.cut.sub (by rw [hcl_pk]; simp)) hq_Dk hHk_adj
      cases w_path with
      | nil => exact hq_not_cl (by rw [hcl_pk]; simp)
      | @cons _ y _ h_uy w_tail =>
        have hy_B0 : y ∈ Bset G c₀ iS := hw_B0 y (List.mem_cons_of_mem _ (Walk.start_mem_support w_tail))
        have hy_eq : y = u_keep := Finset.mem_singleton.mp (hN_B0_pick ▸ mem_N_in.mpr ⟨h_uy, hy_B0⟩)
        subst y
        have hkeep_ne_q : u_keep ≠ q := fun h => hq_not_cl (by rw [← h, hcl_pk]; simp)
        rcases hw_int u_keep (List.mem_cons_of_mem _ (Walk.start_mem_support w_tail)) hpk_ne.symm hkeep_ne_q with ⟨st', hst', hkeep_in⟩
        obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hst'
        have hj_lt : j < k := by rw [List.length_take] at hj_len; omega
        have hst'_eq : st' = red.steps[j]'(lt_trans hj_lt hk) := by rw [← hj_eq, List.getElem_take]
        exact Finset.disjoint_left.mp (hmin_k j hj_lt) (hst'_eq ▸ hkeep_in) (by rw [hQer_eq]; simp)
  -- 6. `G.Adj v st.center`!
  have hvc : G.Adj v st.center := by
    have hc_meets_H : Meets G ar.hs.Hcur st.center :=
      ar.hs.center_meets_Hcur_of_deletable_solo hnear hmin.hfail hc_X0 (compFinset_subset C huQ) hu_soloX (hdel_all u huQ)
    rcases hc_meets_H with ⟨z, hzHcur, hcz⟩
    -- First show `z ∉ colorClass c₀ H \ ar.hs.OutH` because `degIn G B₀ c = 3` and `c` already sees `ar.p_last ∈ H₀`!
    have hdeg_B0_c : degIn G (Bset G c₀ iS) st.center = 3 := by
      unfold degIn; rw [← trace_center_nbrs_eq htr_k hstep_k.cut.center]
      change degIn G Dk st.center = 3; rw [hstep_k.cut.degree, hb_eq]
    have hz_in_InH : z ∈ ar.hs.InH := by
      rcases Finset.mem_union.mp hzHcur with hzH0 | hzIn
      · exfalso
        have hz_memH : z ∈ colorClass c₀ H := (Finset.mem_sdiff.mp hzH0).1
        have hz_ne_p : z ≠ ar.p_last := fun h => (Finset.mem_sdiff.mp hzH0).2 (h ▸ ar.hp_last_Out)
        -- `c` has `≥ 2` neighbors in `H₀` (`ar.p_last` and `z`), `≥ a - 2` in `(acc₀.erase H).erase X`, and `3` in `B₀` → `G.degree c ≥ a + 3 > r`!
        let S_oth := ((accClasses G c₀ iS).erase H).erase X
        have hdisj_S : Set.PairwiseDisjoint (S_oth : Set (Fin r)) (fun Y => N_in G (colorClass c₀ Y) st.center) := by
          intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro q h1 h2
          exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
        let NS := S_oth.biUnion (fun Y => N_in G (colorClass c₀ Y) st.center)
        have hdisj_SH : Disjoint NS (N_in G (colorClass c₀ H) st.center) := by
          rw [Finset.disjoint_left]; intro q h1 h2
          rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hY).2).1
            ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
        have hdisj_SHB : Disjoint (NS ∪ N_in G (colorClass c₀ H) st.center) (N_in G (Bset G c₀ iS) st.center) := by
          rw [Finset.disjoint_left]; intro q h1 h2
          have hqA : c₀ q ∈ accClasses G c₀ iS := by
            rcases Finset.mem_union.mp h1 with hS | hH
            · rcases Finset.mem_biUnion.mp hS with ⟨Y, hY, hqY⟩
              exact (Finset.mem_filter.mp (mem_N_in.mp hqY).2).2.symm ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hY).2).2
            · exact (Finset.mem_filter.mp (mem_N_in.mp hH).2).2.symm ▸ he.hH_acc
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2 hqA
        have hsubN : (NS ∪ N_in G (colorClass c₀ H) st.center) ∪ N_in G (Bset G c₀ iS) st.center ⊆ G.neighborFinset st.center := by
          intro q hq; rcases Finset.mem_union.mp hq with h1 | hB
          · rcases Finset.mem_union.mp h1 with hS | hH
            · rcases Finset.mem_biUnion.mp hS with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset _ _).mpr (mem_N_in.mp hqY).1
            · exact (G.mem_neighborFinset _ _).mpr (mem_N_in.mp hH).1
          · exact (G.mem_neighborFinset _ _).mpr (mem_N_in.mp hB).1
        have hcle := Finset.card_le_card hsubN
        rw [Finset.card_union_of_disjoint hdisj_SHB, Finset.card_union_of_disjoint hdisj_SH,
          Finset.card_biUnion hdisj_S, SimpleGraph.card_neighborFinset_eq_degree] at hcle
        have hS_card : S_oth.card = accCount G c₀ iS - 2 := by
          dsimp only [S_oth]; rw [Finset.card_erase_of_mem hX_er, Finset.card_erase_of_mem he.hH_acc]; rfl
        have hNS_lb : accCount G c₀ iS - 2 ≤ ∑ Y ∈ S_oth, (N_in G (colorClass c₀ Y) st.center).card := by
          calc accCount G c₀ iS - 2 = ∑ _Y ∈ S_oth, 1 := by simp [hS_card]
            _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
                by_contra h0; push Not at h0
                exact hc_immov ⟨(Finset.mem_filter.mp hc_X0).2.symm ▸ hXacc, Y, (Finset.mem_erase.mp (Finset.mem_erase.mp hY).2).2,
                  by rw [(Finset.mem_filter.mp hc_X0).2]; exact (Finset.mem_erase.mp hY).1,
                  fun q hq hadj => by have := Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hadj, hq⟩⟩; omega⟩)
        have hNH_ge2 : 2 ≤ (N_in G (colorClass c₀ H) st.center).card := by
          have hpair : ({ar.p_last, z} : Finset V) ⊆ N_in G (colorClass c₀ H) st.center :=
            Finset.insert_subset_iff.mpr ⟨mem_N_in.mpr ⟨hp_c.symm, ar.hs.hOut_sub ar.hp_last_Out⟩,
              Finset.singleton_subset_iff.mpr (mem_N_in.mpr ⟨hcz, hz_memH⟩)⟩
          have := Finset.card_le_card hpair; rw [Finset.card_pair hz_ne_p.symm] at this; exact this
        have ha2 : 2 ≤ accCount G c₀ iS := by
          have := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨he.hH_acc, Finset.singleton_subset_iff.mpr hXacc⟩)
          rw [Finset.card_pair hHneX] at this; exact this
        have hr := accCount_add_inaccCount G c₀ iS; unfold IsRegular at hc_reg; unfold degIn at hdeg_B0_c; omega
      · exact hzIn
    -- Now `z ∈ ar.hs.InH`! If `z ≠ v`, then `z` is an original solo at `c`, contradicting `no_third_original_solo`!
    rcases ar.hs.hIn_solo_or_v z hz_in_InH with rfl | hz_solo
    · exact hcz.symm
    · exfalso
      have hzB : z ∈ Bset G c₀ iS := ar.hs.hIn_sub hz_in_InH
      have hz_notD : z ∉ ar.hs.Dcur := fun h => by
        have hzA : z ∈ ar.hs.Acur := Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hz_in_InH)))
        rw [ar.hs.Acur_eq_compl_Dcur] at hzA; exact (Finset.mem_sdiff.mp hzA).2 h
      have hz_ne_u : z ≠ u := fun h => hz_notD (h ▸ compFinset_subset C huQ)
      have hz_ne_u' : z ≠ u' := fun h => hz_notD (h ▸ compFinset_subset C hu'Q)
      have hz_soloX : N_in G (colorClass c₀ X) z = {st.center} := by
        rcases Finset.card_eq_one.mp (hz_solo X hX_er) with ⟨y, hy⟩
        have hm : st.center ∈ N_in G (colorClass c₀ X) z := mem_N_in.mpr ⟨hcz.symm, hc_X0⟩
        rw [hy] at hm ⊢; rw [Finset.mem_singleton.mp hm]
      exact no_third_original_solo hmin hmax hb_eq hclean hX_term hc_X0 hc_immov hc_reg
        huB hu'B hzB huu'_ne huu'_adj hz_ne_u hz_ne_u' hu_soloX hu'_soloX hz_soloX
  refine ⟨hQ_eq, hpu, hpu', hport_none, hvc, u_pick, u_keep, hpair_eq, hpk_ne, hpk_miss_v, hN_B0_pick, ?_, hp_soloX, ?_⟩
  · have h1 : u_pick ∈ ({u, u'} : Finset V) := by rw [← hpair_eq]; simp
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · exact mem_N_in.mpr ⟨hpu, huQ⟩
    · rw [Finset.mem_singleton.mp h1']; exact mem_N_in.mpr ⟨hpu', hu'Q⟩
  · have h2 : u_keep ∈ ({u, u'} : Finset V) := by rw [← hpair_eq]; simp
    rcases Finset.mem_insert.mp h2 with rfl | h2'
    · exact hu_soloX
    · rw [Finset.mem_singleton.mp h2']; exact hu'_soloX

private lemma fin2_flip_inj : Function.Injective (fun k : Fin 2 => if k = 0 then (1 : Fin 2) else 0) := by
  intro a b'; fin_cases a <;> fin_cases b' <;> decide

private lemma fin2_flip_eq_of_ne {a b' : Fin 2} (h : a ≠ b') :
    (if a = 0 then (1 : Fin 2) else 0) = b' := by
  fin_cases a <;> fin_cases b' <;> simp_all

/-- Helper for Section 9.2 Case B (`triangle_extra_interchange`): construct the balanced clean
near-coloring `c_tri` obtained by swapping `u_sw ↔ st.center` at `X`. -/
private lemma ActiveRun.triangle_extra_interchange_coloring (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G) (hmax : HasMaxAccess G r s c₀ iS iL)
    (hb_eq : inaccCount G c₀ iS = 2) (hclean : IsClean G c₀ iS)
    (hX_term : IsTerminal G c₀ iS X) (hsurv : ar.hs.SurvivesXSwap)
    (red : ReductionData G s c₀ iS X)
    (C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent)
    (hC : IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    {k : ℕ} (hk : k < red.steps.length) {u u' u_sw u_stay : V}
    (huu'_ne : u ≠ u') (hcl_eq : (red.steps[k]'hk).clique = {u, u'}) (huu'_adj : G.Adj u u')
    (huP : u ∈ (compFinset G ar.hs.Dcur C).erase ar.p_last)
    (hu'P : u' ∈ (compFinset G ar.hs.Dcur C).erase ar.p_last)
    (hp_nc : ¬ G.Adj ar.p_last (red.steps[k]'hk).center)
    (hsw_eq : ({u_sw, u_stay} : Finset V) = {u, u'}) (hsw_ne : u_sw ≠ u_stay) :
    let st := red.steps[k]'hk
    let D' : Finset V := insert st.center (ar.hs.Dcur.erase u_sw)
    let X' : Finset V := insert u_sw ((colorClass c₀ X).erase st.center)
    ∃ c_tri : V → Fin r,
      IsNearColoring G r s c_tri iS iL ∧
      accClasses G c_tri iS = accClasses G c₀ iS ∧
      (∀ Y ∈ ((accClasses G c₀ iS).erase H).erase X, colorClass c_tri Y = colorClass c₀ Y) ∧
      colorClass c_tri H = ar.hs.Hcur ∧
      colorClass c_tri X = X' ∧
      Bset G c_tri iS = D' ∧
      IsClean G c_tri iS ∧
      Fintype.card ↥(D' : Set V) = 2 * s + 1 ∧
      HasOreDegreeLe (G.induce (D' : Set V)) (2 * 2) ∧
      (G.induce (D' : Set V)).Colorable 2 ∧
      (∀ C' : (G.induce (D' : Set V)).ConnectedComponent,
        ¬ IsExceptionalBicliqueAt 2 ((G.induce (D' : Set V)).induce C'.supp)) := by
  intro st D' X'
  let Q := compFinset G ar.hs.Dcur C
  have hb2 : 2 ≤ inaccCount G c₀ iS := by omega
  have hnear := hmax.1
  have hHacc := he.hH_acc
  have hHneX := he.hH_ne_X
  have hXacc := hX_term.1
  have hXS := hX_term.2.1
  have hX_er : X ∈ (accClasses G c₀ iS).erase H := Finset.mem_erase.mpr ⟨hHneX.symm, hXacc⟩
  have hXL : X ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hmin.hfail)).2 (h ▸ hXacc)
  rcases ar.fresh_hardComp hmin hnear hb2 C hC with ⟨hp_Q, hdel_all, _, hP_comp⟩
  rcases trace_step_at red.hsteps_props hk with ⟨Ck, Dk, Hk, Hn, _, _, Rk, htr_k, hstep_k⟩
  have hst_inv := (trace_invariants red.hsteps_props).2.2.1 st (List.getElem_mem hk)
  have hc_X0 : st.center ∈ colorClass c₀ X := hst_inv.1
  have hc_immov : ¬ IsMovable G c₀ iS st.center := fun hm => hst_inv.2.2.1 (Finset.mem_filter.mpr ⟨hc_X0, hm⟩)
  have hc_reg : IsRegular G r st.center := hst_inv.2.2.2.1
  have huQ : u ∈ Q := (Finset.mem_erase.mp huP).2
  have hu'Q : u' ∈ Q := (Finset.mem_erase.mp hu'P).2
  have huB : u ∈ Bset G c₀ iS := (Finset.mem_erase.mp (hP_comp.2.1 huP)).2
  have hu'B : u' ∈ Bset G c₀ iS := (Finset.mem_erase.mp (hP_comp.2.1 hu'P)).2
  have hcl_u : u ∈ st.clique := by rw [hcl_eq]; simp
  have hcl_u' : u' ∈ st.clique := by rw [hcl_eq]; simp
  have hu_c : G.Adj u st.center := (mem_N_in.mp (by rw [hstep_k.cut.solo u hcl_u]; exact Finset.mem_singleton_self _)).1
  have hu'_c : G.Adj u' st.center := (mem_N_in.mp (by rw [hstep_k.cut.solo u' hcl_u']; exact Finset.mem_singleton_self _)).1
  have hsoloX : ∀ z ∈ Q, G.Adj z st.center → N_in G (colorClass c₀ X) z = {st.center} := fun z hz hadj => by
    have h1 := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hz).2.2.2.1 X hX_er
    rcases Finset.card_eq_one.mp h1 with ⟨y, hy⟩
    have hm : st.center ∈ N_in G (colorClass c₀ X) z := mem_N_in.mpr ⟨hadj, hc_X0⟩
    rw [hy] at hm ⊢; rw [Finset.mem_singleton.mp hm]
  have hu_soloX := hsoloX u huQ hu_c
  have hu'_soloX := hsoloX u' hu'Q hu'_c
  have hp_reg : IsRegular G r ar.p_last := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hp_Q).1
  have hsw_mem : u_sw ∈ ({u, u'} : Finset V) := by rw [← hsw_eq]; simp
  have hstay_mem : u_stay ∈ ({u, u'} : Finset V) := by rw [← hsw_eq]; simp
  have hsw_Q : u_sw ∈ Q := by rcases Finset.mem_insert.mp hsw_mem with rfl | h; exact huQ; rw [Finset.mem_singleton.mp h]; exact hu'Q
  have hstay_Q : u_stay ∈ Q := by rcases Finset.mem_insert.mp hstay_mem with rfl | h; exact huQ; rw [Finset.mem_singleton.mp h]; exact hu'Q
  have hsw_B : u_sw ∈ Bset G c₀ iS := by rcases Finset.mem_insert.mp hsw_mem with rfl | h; exact huB; rw [Finset.mem_singleton.mp h]; exact hu'B
  have hsw_soloX : N_in G (colorClass c₀ X) u_sw = {st.center} := by
    rcases Finset.mem_insert.mp hsw_mem with rfl | h; exact hu_soloX; rw [Finset.mem_singleton.mp h]; exact hu'_soloX
  have hstay_soloX : N_in G (colorClass c₀ X) u_stay = {st.center} := by
    rcases Finset.mem_insert.mp hstay_mem with rfl | h; exact hu_soloX; rw [Finset.mem_singleton.mp h]; exact hu'_soloX
  have hsw_c : G.Adj u_sw st.center := (mem_N_in.mp (by rw [hsw_soloX]; exact Finset.mem_singleton_self _)).1
  have hstay_c : G.Adj u_stay st.center := (mem_N_in.mp (by rw [hstay_soloX]; exact Finset.mem_singleton_self _)).1
  have hsw_stay_adj : G.Adj u_sw u_stay := by
    rcases Finset.mem_insert.mp hsw_mem with rfl | h1
    · rcases Finset.mem_insert.mp hstay_mem with rfl | h2; exact False.elim (hsw_ne rfl); rw [Finset.mem_singleton.mp h2]; exact huu'_adj
    · rw [Finset.mem_singleton.mp h1] at hsw_ne ⊢
      rcases Finset.mem_insert.mp hstay_mem with rfl | h2; exact huu'_adj.symm; exact False.elim (hsw_ne (Finset.mem_singleton.mp h2).symm)
  have hsw_solo_all := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hsw_Q).2.2.2.1
  have hc_meets_H : Meets G ar.hs.Hcur st.center :=
    ar.hs.center_meets_Hcur_of_deletable_solo hnear hmin.hfail hc_X0 (compFinset_subset C hsw_Q) hsw_soloX (hdel_all u_sw hsw_Q)
  have hnotD_of_A : ∀ {z : V}, z ∈ ar.hs.Acur → z ∉ ar.hs.Dcur := fun hzA hzD => by
    rw [ar.hs.Acur_eq_compl_Dcur] at hzA; exact (Finset.mem_sdiff.mp hzA).2 hzD
  have hc_inA : st.center ∈ ar.hs.Acur :=
    Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hc_X0).2.symm ▸ hX_er)))
  have hc_notD : st.center ∉ ar.hs.Dcur := hnotD_of_A hc_inA
  have hsw_notA : u_sw ∉ ar.hs.Acur := by rw [ar.hs.Acur_eq_compl_Dcur]; simp [compFinset_subset C hsw_Q]
  -- (a) `G[D']` is 2-colorable!
  have hcol_D' : (G.induce (D' : Set V)).Colorable 2 := by
    have hdel2 : EquitablyColorableFin (G.induce (ar.hs.Dcur.erase u_sw : Set V)) 2 := hb_eq ▸ (hdel_all u_sw hsw_Q)
    rcases hdel2 with ⟨g, hg_prop, _⟩
    -- `c`'s ONLY neighbor in `Q.erase u_sw` is `u_stay` (else 3rd original solo!)
    have hc_in_Qer : ∀ w ∈ Q.erase u_sw, G.Adj st.center w → w = u_stay := by
      intro w hw hadj
      by_contra hne
      have hw_ne_sw : w ≠ u_sw := (Finset.mem_erase.mp hw).1
      have hwQ : w ∈ Q := (Finset.mem_erase.mp hw).2
      have hw_ne_p : w ≠ ar.p_last := fun h => hp_nc (h ▸ hadj.symm)
      have hwB : w ∈ Bset G c₀ iS := (Finset.mem_erase.mp (hP_comp.2.1 (Finset.mem_erase.mpr ⟨hw_ne_p, hwQ⟩))).2
      have hw_solo := hsoloX w hwQ hadj.symm
      have hw_ne_u : w ≠ u := by
        rcases Finset.mem_insert.mp hsw_mem with hswu | hswu'
        · exact hswu ▸ hw_ne_sw
        · have hsw' := Finset.mem_singleton.mp hswu'
          rcases Finset.mem_insert.mp hstay_mem with hstu | hstu'
          · exact hstu ▸ hne
          · exact False.elim (hsw_ne (hsw'.trans (Finset.mem_singleton.mp hstu').symm))
      have hw_ne_u' : w ≠ u' := by
        rcases Finset.mem_insert.mp hsw_mem with hswu | hswu'
        · rcases Finset.mem_insert.mp hstay_mem with hstu | hstu'
          · exact False.elim (hsw_ne (hswu.trans hstu.symm))
          · exact (Finset.mem_singleton.mp hstu') ▸ hne
        · exact (Finset.mem_singleton.mp hswu') ▸ hw_ne_sw
      exact no_third_original_solo hmin hmax hb_eq hclean hX_term hc_X0 hc_immov hc_reg
        huB hu'B hwB huu'_ne huu'_adj hw_ne_u hw_ne_u' hu_soloX hu'_soloX hw_solo
    -- `c` has at most 1 neighbor in `ar.hs.Dcur \ Q` (since `degIn G ar.hs.Dcur c ≤ 3` and `u_sw, u_stay ∈ Q`!)
    have hc_off_Q : (N_in G (ar.hs.Dcur \ Q) st.center).card ≤ 1 := by
      have hle3 := ar.hs.degIn_Dcur_le_three_of_immov_reg hb_eq hc_X0 hc_immov hc_reg hc_meets_H
      have hsub : insert u_sw (insert u_stay (N_in G (ar.hs.Dcur \ Q) st.center)) ⊆ N_in G ar.hs.Dcur st.center := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact mem_N_in.mpr ⟨hsw_c.symm, compFinset_subset C hsw_Q⟩
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact mem_N_in.mpr ⟨hstay_c.symm, compFinset_subset C hstay_Q⟩
          · exact mem_N_in.mpr ⟨(mem_N_in.mp hz2).1, (Finset.mem_sdiff.mp (mem_N_in.mp hz2).2).1⟩
      have hcard := Finset.card_le_card hsub
      have hni1 : u_stay ∉ N_in G (ar.hs.Dcur \ Q) st.center := fun h => (Finset.mem_sdiff.mp (mem_N_in.mp h).2).2 hstay_Q
      have hni2 : u_sw ∉ insert u_stay (N_in G (ar.hs.Dcur \ Q) st.center) := fun h => by
        rcases Finset.mem_insert.mp h with rfl | h'; exact hsw_ne rfl; exact (Finset.mem_sdiff.mp (mem_N_in.mp h').2).2 hsw_Q
      rw [Finset.card_insert_of_notMem hni2, Finset.card_insert_of_notMem hni1] at hcard; unfold degIn at hle3; omega
    -- Choose target color `j_forb : Fin 2` for `c`'s neighbors; flip `g` on `Q.erase u_sw` if `g u_stay ≠ j_forb`!
    let stayS : ↥(ar.hs.Dcur.erase u_sw : Set V) := ⟨u_stay, Finset.mem_erase.mpr ⟨hsw_ne.symm, compFinset_subset C hstay_Q⟩⟩
    let j_forb : Fin 2 :=
      if hne : (N_in G (ar.hs.Dcur \ Q) st.center).Nonempty then
        let q := hne.choose
        g ⟨q, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (mem_N_in.mp hne.choose_spec).2).2 (h ▸ hsw_Q : q ∈ Q),
          (Finset.mem_sdiff.mp (mem_N_in.mp hne.choose_spec).2).1⟩⟩
      else g stayS
    let flip : Fin 2 → Fin 2 := fun k => if k = 0 then 1 else 0
    have hflip_inj : Function.Injective flip := fin2_flip_inj
    have hflip_ne : ∀ k : Fin 2, flip k ≠ k := fin2_other_ne
    let doFlip : Bool := decide (g stayS ≠ j_forb)
    let g_col : ↥(D' : Set V) → Fin 2 := fun z =>
      if hzc : z.1 = st.center then flip j_forb
      else
        let zD : ↥(ar.hs.Dcur.erase u_sw : Set V) := ⟨z.1, (Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left hzc⟩
        if z.1 ∈ Q ∧ doFlip then flip (g zD) else g zD
    refine ⟨Coloring.mk g_col ?_⟩
    intro a b' hab hEq
    -- Note no edge crosses between `Q.erase u_sw` and `ar.hs.Dcur \ Q`!
    have hno_cross : ∀ x y : V, x ∈ ar.hs.Dcur → y ∈ ar.hs.Dcur → G.Adj x y → (x ∈ Q ↔ y ∈ Q) :=
      fun x y hx hy hxy => ⟨fun h => compFinset_closed C h hy hxy, fun h => compFinset_closed C h hx hxy.symm⟩
    have hc_nbr_forb : ∀ z : ↥(D' : Set V), (hzc : z.1 ≠ st.center) → G.Adj st.center z.1 → g_col z = j_forb := by
      intro z hzc hadj
      have hz_er := (Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left hzc
      simp only [g_col, hzc, ↓reduceDIte]
      by_cases hzQ : z.1 ∈ Q
      · have hz_stay : z.1 = u_stay := hc_in_Qer z.1 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz_er).1, hzQ⟩) hadj
        have hsub : (⟨z.1, hz_er⟩ : ↥(ar.hs.Dcur.erase u_sw : Set V)) = stayS := Subtype.ext hz_stay
        rw [hsub]
        by_cases hne_j : g stayS = j_forb
        · simp [doFlip, hne_j]
        · have hflip_eq : flip (g stayS) = j_forb := fin2_flip_eq_of_ne hne_j
          simp [hzQ, doFlip, hne_j, hflip_eq]
      · simp only [hzQ, false_and, ↓reduceIte]
        have hz_off : z.1 ∈ N_in G (ar.hs.Dcur \ Q) st.center :=
          mem_N_in.mpr ⟨hadj, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hz_er).2, hzQ⟩⟩
        have hne : (N_in G (ar.hs.Dcur \ Q) st.center).Nonempty := ⟨z.1, hz_off⟩
        simp only [j_forb, hne, ↓reduceDIte]
        exact congrArg g (Subtype.ext (Finset.card_le_one.mp hc_off_Q z.1 hz_off hne.choose hne.choose_spec))
    by_cases hac : a.1 = st.center
    · by_cases hbc : b'.1 = st.center
      · exact hab.ne (Subtype.ext (hac.trans hbc.symm))
      · have hb_j := hc_nbr_forb b' hbc (hac ▸ hab)
        simp only [g_col, hac, ↓reduceDIte] at hEq
        exact hflip_ne j_forb (hEq.trans hb_j)
    · by_cases hbc : b'.1 = st.center
      · have ha_j := hc_nbr_forb a hac (hbc ▸ hab.symm)
        simp only [g_col, hbc, ↓reduceDIte] at hEq
        exact hflip_ne j_forb (hEq.symm.trans ha_j)
      · have ha_er := (Finset.mem_insert.mp (Finset.mem_coe.mp a.2)).resolve_left hac
        have hb_er := (Finset.mem_insert.mp (Finset.mem_coe.mp b'.2)).resolve_left hbc
        have hiff := hno_cross a.1 b'.1 (Finset.mem_erase.mp ha_er).2 (Finset.mem_erase.mp hb_er).2 hab
        simp only [g_col, hac, hbc, ↓reduceDIte] at hEq
        by_cases hcond : a.1 ∈ Q ∧ doFlip
        · have hcond_b : b'.1 ∈ Q ∧ doFlip := ⟨hiff.mp hcond.1, hcond.2⟩
          simp only [hcond, hcond_b] at hEq
          exact hg_prop ⟨a.1, ha_er⟩ ⟨b'.1, hb_er⟩ hab (hflip_inj hEq)
        · have hcond_b : ¬ (b'.1 ∈ Q ∧ doFlip) := fun h => hcond ⟨hiff.mpr h.1, h.2⟩
          simp only [hcond, hcond_b, ↓reduceIte] at hEq
          exact hg_prop ⟨a.1, ha_er⟩ ⟨b'.1, hb_er⟩ hab hEq
  -- (b) Every `z ∈ D'` meets every class in `(acc₀.erase H).erase X`, meets `ar.hs.Hcur`, AND meets `X'` (`degIn A' z ≥ a`),
  --     hence `HasOreDegreeLe G[D'] 4` and tight edges saturate `degIn D' z + a = G.degree z`!
  have hD'_meets_A' : ∀ z ∈ D',
      (∀ Y ∈ ((accClasses G c₀ iS).erase H).erase X, 1 ≤ (N_in G (colorClass c₀ Y) z).card) ∧
      1 ≤ (N_in G ar.hs.Hcur z).card ∧
      1 ≤ (N_in G X' z).card := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz_er
    · refine ⟨fun Y hY => ?_, ?_, Finset.card_pos.mpr ⟨u_sw, mem_N_in.mpr ⟨hsw_c.symm, Finset.mem_insert_self _ _⟩⟩⟩
      · by_contra h0; push Not at h0
        exact hc_immov ⟨(Finset.mem_filter.mp hc_X0).2.symm ▸ hXacc, Y, (Finset.mem_erase.mp (Finset.mem_erase.mp hY).2).2,
          by rw [(Finset.mem_filter.mp hc_X0).2]; exact (Finset.mem_erase.mp hY).1,
          fun q hq hadj => by have := Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hadj, hq⟩⟩; omega⟩
      · rcases hc_meets_H with ⟨q, hqH, hcq⟩; exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hcq, hqH⟩⟩
    · have hzD : z ∈ ar.hs.Dcur := (Finset.mem_erase.mp hz_er).2
      have hz_ne_sw : z ≠ u_sw := (Finset.mem_erase.mp hz_er).1
      refine ⟨fun Y hY => ?_, ?_, ?_⟩
      · rcases ar.hs.hD_meets_other z hzD Y (Finset.mem_erase.mp hY).2 with ⟨q, hqY, hzq⟩
        exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hzq, hqY⟩⟩
      · rcases ar.hs.hD_meets_H z hzD with ⟨q, hqH, hzq⟩
        exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hzq, hqH⟩⟩
      · rcases ar.hs.hD_meets_other z hzD X hX_er with ⟨q, hqX, hzq⟩
        by_cases hqc : q = st.center
        · by_cases hother : ∃ q' ∈ colorClass c₀ X, q' ≠ st.center ∧ G.Adj z q'
          · rcases hother with ⟨q', hq'X, hq'c, hzq'⟩
            exact Finset.card_pos.mpr ⟨q', mem_N_in.mpr ⟨hzq', Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hq'c, hq'X⟩))⟩⟩
          · -- `N_in G X₀ z = {st.center}`! So `z` is either `u_stay` or a third current solo at `c` → sees `u_sw ∈ X'`!
            push Not at hother
            have hz_solo : N_in G (colorClass c₀ X) z = {st.center} := by
              ext y; simp only [mem_N_in, Finset.mem_singleton]
              refine ⟨fun ⟨hadj, hyX⟩ => by by_contra hne; exact hother y hyX hne hadj,
                fun hEq => hEq ▸ ⟨hqc ▸ hzq, hc_X0⟩⟩
            have hz_sw : G.Adj z u_sw := by
              by_cases hz_st : z = u_stay
              · exact hz_st ▸ hsw_stay_adj.symm
              · exact ar.hs.third_solo_adj hmin hmax hb_eq hsurv hc_X0 hc_immov hc_reg
                  hsw_B (compFinset_subset C hsw_Q) hsw_solo_all hsw_soloX (hdel_all u_sw hsw_Q)
                  (compFinset_subset C hstay_Q) hsw_ne.symm hstay_c hzD hz_ne_sw hz_st hz_solo
            exact Finset.card_pos.mpr ⟨u_sw, mem_N_in.mpr ⟨hz_sw, Finset.mem_insert_self _ _⟩⟩
        · exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hzq, Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hqc, hqX⟩))⟩⟩
  have hdeg_D'_le : ∀ z ∈ D', degIn G D' z + accCount G c₀ iS ≤ G.degree z := by
    intro z hz
    rcases hD'_meets_A' z hz with ⟨hO, hH, hX'⟩
    let S_oth := ((accClasses G c₀ iS).erase H).erase X
    have hdisj_S : Set.PairwiseDisjoint (S_oth : Set (Fin r)) (fun Y => N_in G (colorClass c₀ Y) z) := by
      intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    let NS := S_oth.biUnion (fun Y => N_in G (colorClass c₀ Y) z)
    have hNS_sub : NS ⊆ otherAcc G c₀ iS H := fun q hq => by
      rcases Finset.mem_biUnion.mp hq with ⟨Y, hY, hqY⟩
      exact mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2.symm ▸ (Finset.mem_erase.mp hY).2)
    have hdisj_SH : Disjoint NS (N_in G ar.hs.Hcur z) :=
      Finset.disjoint_left.mpr (fun q h1 h2 => Finset.disjoint_left.mp ar.hs.disj_otherAcc_Hcur (hNS_sub h1) (mem_N_in.mp h2).2)
    have hdisj_SHX : Disjoint (NS ∪ N_in G ar.hs.Hcur z) (N_in G X' z) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have hqX' := (mem_N_in.mp h2).2
      rcases Finset.mem_insert.mp hqX' with rfl | hqX0
      · rcases Finset.mem_union.mp h1 with hS | hH'
        · exact hsw_notA (Finset.mem_union.mpr (Or.inl (hNS_sub hS)))
        · exact hsw_notA (Finset.mem_union.mpr (Or.inr (mem_N_in.mp hH').2))
      · rcases Finset.mem_union.mp h1 with hS | hH'
        · rcases Finset.mem_biUnion.mp hS with ⟨Y, hY, hqY⟩
          exact (Finset.mem_erase.mp hY).1 ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2.symm.trans (Finset.mem_filter.mp (Finset.mem_erase.mp hqX0).2).2)
        · exact Finset.disjoint_left.mp ar.hs.disj_otherAcc_Hcur
            (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (Finset.mem_erase.mp hqX0).2).2.symm ▸ hX_er)) (mem_N_in.mp hH').2
    have hdisj_AD : Disjoint ar.hs.Acur ar.hs.Dcur := by rw [ar.hs.Acur_eq_compl_Dcur]; exact Finset.sdiff_disjoint
    have hdisj_ALL : Disjoint ((NS ∪ N_in G ar.hs.Hcur z) ∪ N_in G X' z) (N_in G D' z) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have hqD' := (mem_N_in.mp h2).2
      rcases Finset.mem_insert.mp hqD' with rfl | hq_er
      · rcases Finset.mem_union.mp h1 with h1' | hX2
        · rcases Finset.mem_union.mp h1' with hS | hH'
          · rcases Finset.mem_biUnion.mp hS with ⟨Y, hY, hqY⟩
            exact (Finset.mem_erase.mp hY).1 ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2.symm.trans (Finset.mem_filter.mp hc_X0).2)
          · exact Finset.disjoint_left.mp ar.hs.disj_otherAcc_Hcur
              (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hc_X0).2.symm ▸ hX_er)) (mem_N_in.mp hH').2
        · rcases Finset.mem_insert.mp (mem_N_in.mp hX2).2 with hEq | hX3
          · exact hc_notD (hEq ▸ compFinset_subset C hsw_Q)
          · exact (Finset.mem_erase.mp hX3).1 rfl
      · rcases Finset.mem_union.mp h1 with h1' | hX2
        · have hqA : q ∈ ar.hs.Acur := by
            rcases Finset.mem_union.mp h1' with hS | hH'
            · exact Finset.mem_union.mpr (Or.inl (hNS_sub hS))
            · exact Finset.mem_union.mpr (Or.inr (mem_N_in.mp hH').2)
          exact Finset.disjoint_left.mp hdisj_AD hqA (Finset.mem_erase.mp hq_er).2
        · rcases Finset.mem_insert.mp (mem_N_in.mp hX2).2 with rfl | hX3
          · exact (Finset.mem_erase.mp hq_er).1 rfl
          · exact Finset.disjoint_left.mp hdisj_AD
              (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (Finset.mem_erase.mp hX3).2).2.symm ▸ hX_er))))
              (Finset.mem_erase.mp hq_er).2
    have hsubN : ((NS ∪ N_in G ar.hs.Hcur z) ∪ N_in G X' z) ∪ N_in G D' z ⊆ G.neighborFinset z := by
      intro q hq; rcases Finset.mem_union.mp hq with h1 | hD
      · rcases Finset.mem_union.mp h1 with h2 | hX2
        · rcases Finset.mem_union.mp h2 with hS | hH'
          · rcases Finset.mem_biUnion.mp hS with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp hqY).1
          · exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp hH').1
        · exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp hX2).1
      · exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp hD).1
    have hcle := Finset.card_le_card hsubN
    rw [Finset.card_union_of_disjoint hdisj_ALL, Finset.card_union_of_disjoint hdisj_SHX,
      Finset.card_union_of_disjoint hdisj_SH, Finset.card_biUnion hdisj_S,
      SimpleGraph.card_neighborFinset_eq_degree] at hcle
    have hS_card : S_oth.card = accCount G c₀ iS - 2 := by
      dsimp only [S_oth]; rw [Finset.card_erase_of_mem hX_er, Finset.card_erase_of_mem hHacc]; rfl
    have hNS_lb : accCount G c₀ iS - 2 ≤ ∑ Y ∈ S_oth, (N_in G (colorClass c₀ Y) z).card := by
      calc accCount G c₀ iS - 2 = ∑ _Y ∈ S_oth, 1 := by simp [hS_card]
        _ ≤ _ := Finset.sum_le_sum hO
    unfold degIn; omega
  have hore_D' : HasOreDegreeLe (G.induce (D' : Set V)) (2 * 2) := by
    intro y₁ y₂ h12
    rw [degree_induce_eq_degIn, degree_induce_eq_degIn]
    have h1 := hdeg_D'_le y₁.1 y₁.2; have h2 := hdeg_D'_le y₂.1 y₂.2
    have hor := hmin.hadm.1 y₁.1 y₂.1 h12; have hr := accCount_add_inaccCount G c₀ iS; omega
  -- (c) `G[D']` is CLEAN (no exceptional biclique `K_{1,3}` component)!
  have hclean_D' : ∀ C' : (G.induce (D' : Set V)).ConnectedComponent,
      ¬ IsExceptionalBicliqueAt 2 ((G.induce (D' : Set V)).induce C'.supp) := by
    intro C' ⟨m, hm_odd, hm1, hm_le, ⟨φ⟩⟩
    have hm_cases : m = 1 ∨ m = 3 := by rcases hm_odd with ⟨t, ht⟩; omega
    let Q' := compFinset G D' C'
    -- Every `z ∈ Q'` has `degIn G D' z ∈ {1, 3}` and has a neighbor `z' ∈ Q'` with `degIn D' z + degIn D' z' = 4`,
    -- hence `degIn G D' z + a = G.degree z` and `¬ IsRegular G r z`!
    have hQ'_props : ∀ z ∈ Q', degIn G D' z = degIn G Q' z ∧ (degIn G D' z = 1 ∨ degIn G D' z = 3) ∧
        degIn G D' z + accCount G c₀ iS = G.degree z := by
      intro z hz
      have h1 := degIn_eq_degIn_compFinset C' hz
      have h2 := degIn_compFinset_eq_degree C' hz
      let zS : C'.supp := ⟨⟨z, Finset.mem_coe.mpr (mem_compFinset.mp hz).choose⟩, (mem_compFinset.mp hz).choose_spec⟩
      have hdeg_z : degIn G D' z = (completeBipartiteGraph (Fin m) (Fin (2 * 2 - m))).degree (φ zS) :=
        h1.trans (h2.trans (φ.degree_eq zS).symm)
      have hdeg_all_z : ∀ q : C'.supp, degIn G D' q.1.1 = (completeBipartiteGraph (Fin m) (Fin (2 * 2 - m))).degree (φ q) := fun q => by
        have hqQ : q.1.1 ∈ Q' := mem_compFinset.mpr ⟨Finset.mem_coe.mp q.1.2, q.2⟩
        have hq1 := degIn_eq_degIn_compFinset C' hqQ
        have hq2 := degIn_compFinset_eq_degree C' hqQ
        have hqe : (⟨⟨q.1.1, Finset.mem_coe.mpr (mem_compFinset.mp hqQ).choose⟩, (mem_compFinset.mp hqQ).choose_spec⟩ : C'.supp) = q :=
          Subtype.ext (Subtype.ext rfl)
        rw [hqe] at hq2; exact hq1.trans (hq2.trans (φ.degree_eq q).symm)
      have hdeg_inl : ∀ i : Fin m, (completeBipartiteGraph (Fin m) (Fin (2 * 2 - m))).degree (Sum.inl i) = 2 * 2 - m := fun i => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hN : (completeBipartiteGraph (Fin m) (Fin (2 * 2 - m))).neighborFinset (Sum.inl i) = Finset.univ.image Sum.inr := by
          ext q; rw [SimpleGraph.mem_neighborFinset]; cases q <;> simp [completeBipartiteGraph]
        rw [hN, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      have hdeg_inr : ∀ j : Fin (2 * 2 - m), (completeBipartiteGraph (Fin m) (Fin (2 * 2 - m))).degree (Sum.inr j) = m := fun j => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hN : (completeBipartiteGraph (Fin m) (Fin (2 * 2 - m))).neighborFinset (Sum.inr j) = Finset.univ.image Sum.inl := by
          ext q; rw [SimpleGraph.mem_neighborFinset]; cases q <;> simp [completeBipartiteGraph]
        rw [hN, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
      have h13 : degIn G D' z = 1 ∨ degIn G D' z = 3 := by
        rw [hdeg_z]; cases φ zS with
        | inl i => rw [hdeg_inl i]; omega
        | inr j => rw [hdeg_inr j]; omega
      have hex_nbr : ∃ w : C'.supp, G.Adj z w.1.1 ∧ degIn G D' z + degIn G D' w.1.1 = 4 := by
        cases hφ : φ zS with
        | inl i =>
          let w := φ.symm (Sum.inr ⟨0, by omega⟩)
          have hadj : G.Adj z w.1.1 :=
            show ((G.induce (D' : Set V)).induce C'.supp).Adj zS w from
              φ.map_adj_iff.mp (by rw [hφ, φ.apply_symm_apply]; simp [completeBipartiteGraph])
          refine ⟨w, hadj, ?_⟩
          rw [hdeg_z, hφ, hdeg_all_z w, φ.apply_symm_apply, hdeg_inl i, hdeg_inr ⟨0, by omega⟩]; omega
        | inr j =>
          let w := φ.symm (Sum.inl ⟨0, by omega⟩)
          have hadj : G.Adj z w.1.1 :=
            show ((G.induce (D' : Set V)).induce C'.supp).Adj zS w from
              φ.map_adj_iff.mp (by rw [hφ, φ.apply_symm_apply]; simp [completeBipartiteGraph])
          refine ⟨w, hadj, ?_⟩
          rw [hdeg_z, hφ, hdeg_all_z w, φ.apply_symm_apply, hdeg_inr j, hdeg_inl ⟨0, by omega⟩]; omega
      rcases hex_nbr with ⟨w, hzw, hsum4⟩
      have hle_z := hdeg_D'_le z (compFinset_subset C' hz)
      have hle_w := hdeg_D'_le w.1.1 w.1.2
      have hor := hmin.hadm.1 z w.1.1 hzw; have hr := accCount_add_inaccCount G c₀ iS
      exact ⟨h1, h13, by omega⟩
    -- No regular vertex lies in `Q'` → `Q' ⊆ B₀`!
    have hQ'_sub_B0 : Q' ⊆ Bset G c₀ iS := by
      intro z hz
      have hnot_reg : ¬ IsRegular G r z := fun hreg => by
        rcases hQ'_props z hz with ⟨_, h13, heq⟩
        have hr := accCount_add_inaccCount G c₀ iS; unfold IsRegular at hreg; omega
      have hzD' := compFinset_subset C' hz
      rcases Finset.mem_insert.mp hzD' with rfl | hz_er
      · exact False.elim (hnot_reg hc_reg)
      · rcases Finset.mem_union.mp (Finset.mem_erase.mp hz_er).2 with hzB | hzOut
        · exact (Finset.mem_sdiff.mp hzB).1
        · exfalso; rcases (ar.hOut_eq z).mp hzOut with rfl | ⟨rp, hrp, rfl⟩
          · exact hnot_reg hp_reg
          · exact hnot_reg ((ar.hprev_props rp hrp).2.2.2.2.2.2.2.2.2.2.1 rp.p_ins (ar.hprev_props rp hrp).2.1).1
    -- Every `z ∈ Q'` has `N_in G B₀ z = N_in G Q' z`, so `Q'` is ALREADY a `K_{1,3}` component of `G[B₀]`, contradicting `hclean`!
    have hQ'_closed_B0 : ∀ z ∈ Q', ∀ w ∈ Bset G c₀ iS, G.Adj z w → w ∈ Q' := by
      intro z hz w hwB hzw
      have hzB := hQ'_sub_B0 hz
      -- In `B₀`, `z` meets all `a` accessible classes, so `degIn G B₀ z + a ≤ G.degree z = degIn G Q' z + a`!
      have hdisj_A : Set.PairwiseDisjoint ((accClasses G c₀ iS) : Set (Fin r)) (fun Y => N_in G (colorClass c₀ Y) z) := by
        intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
      let NA := (accClasses G c₀ iS).biUnion (fun Y => N_in G (colorClass c₀ Y) z)
      have hdisj_AB : Disjoint NA (N_in G (Bset G c₀ iS) z) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2
          ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2 ▸ hY)
      have hsubN : NA ∪ N_in G (Bset G c₀ iS) z ⊆ G.neighborFinset z := by
        intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp hqY).1
        · exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp h2).1
      have hcle := Finset.card_le_card hsubN
      rw [Finset.card_union_of_disjoint hdisj_AB, Finset.card_biUnion hdisj_A,
        SimpleGraph.card_neighborFinset_eq_degree] at hcle
      have hNA_lb : accCount G c₀ iS ≤ ∑ Y ∈ accClasses G c₀ iS, (N_in G (colorClass c₀ Y) z).card := by
        calc accCount G c₀ iS = ∑ _Y ∈ accClasses G c₀ iS, 1 := by simp [accCount]
          _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
              rcases Bset_meets_acc hzB hY with ⟨q, hqY, hzq⟩; exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hzq, hqY⟩⟩)
      rcases hQ'_props z hz with ⟨heq1, _, heq2⟩
      have hsubQ : N_in G Q' z ⊆ N_in G (Bset G c₀ iS) z := fun q hq =>
        mem_N_in.mpr ⟨(mem_N_in.mp hq).1, hQ'_sub_B0 (mem_N_in.mp hq).2⟩
      have hN_eq : N_in G Q' z = N_in G (Bset G c₀ iS) z :=
        Finset.eq_of_subset_of_card_le hsubQ (by unfold degIn at heq1 heq2; omega)
      have hw_in : w ∈ N_in G Q' z := hN_eq ▸ mem_N_in.mpr ⟨hzw, hwB⟩
      exact (mem_N_in.mp hw_in).2
    -- Build the `ConnectedComponent` `C_B0` of `G[B₀]` with `C_B0.supp = Q'`, contradicting `hclean`!
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : C'.supp, True := ⟨φ.symm (Sum.inl ⟨0, by omega⟩), trivial⟩
    have hz₀Q : z₀.1.1 ∈ Q' := mem_compFinset.mpr ⟨Finset.mem_coe.mp z₀.1.2, z₀.2⟩
    let C_B0 : (G.induce (Bset G c₀ iS : Set V)).ConnectedComponent :=
      (G.induce (Bset G c₀ iS : Set V)).connectedComponentMk ⟨z₀.1.1, hQ'_sub_B0 hz₀Q⟩
    have hsupp_iff : ∀ q : ↥(Bset G c₀ iS : Set V), q ∈ C_B0.supp ↔ q.1 ∈ Q' := by
      intro q; constructor
      · intro hq; obtain ⟨w_p⟩ := SimpleGraph.ConnectedComponent.exact hq
        have hwalk : ∀ {a b' : ↥(Bset G c₀ iS : Set V)}, (G.induce (Bset G c₀ iS : Set V)).Walk a b' → a.1 ∈ Q' → b'.1 ∈ Q' := by
          intro a b' w'; induction w' with
          | nil => exact id
          | @cons a₁ a₂ _ h12 _ ih => intro ha1; exact ih (hQ'_closed_B0 a₁.1 ha1 a₂.1 a₂.2 h12)
        exact hwalk w_p.reverse hz₀Q
      · intro hqQ
        have hqC : (⟨q.1, compFinset_subset C' hqQ⟩ : ↥(D' : Set V)) ∈ C'.supp := (mem_compFinset.mp hqQ).choose_spec
        obtain ⟨w_p⟩ := SimpleGraph.ConnectedComponent.exact (hqC.trans z₀.2.symm)
        have hwalk : ∀ {a b' : ↥(D' : Set V)}, (G.induce (D' : Set V)).Walk a b' →
            (ha : a.1 ∈ Q') → (hb : b'.1 ∈ Q') →
            (G.induce (Bset G c₀ iS : Set V)).Reachable ⟨a.1, hQ'_sub_B0 ha⟩ ⟨b'.1, hQ'_sub_B0 hb⟩ := by
          intro a b' w'; induction w' with
          | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
          | @cons a₁ a₂ a₃ h12 w'' ih =>
            intro ha1 ha3
            have ha2Q : a₂.1 ∈ Q' := compFinset_closed C' ha1 a₂.2 h12
            exact SimpleGraph.Reachable.trans
              (SimpleGraph.Adj.reachable (show (G.induce (Bset G c₀ iS : Set V)).Adj ⟨a₁.1, hQ'_sub_B0 ha1⟩ ⟨a₂.1, hQ'_sub_B0 ha2Q⟩ from h12))
              (ih ha2Q ha3)
        exact SimpleGraph.ConnectedComponent.sound (hwalk w_p hqQ hz₀Q)
    let eIso : ((G.induce (Bset G c₀ iS : Set V)).induce C_B0.supp) ≃g ((G.induce (D' : Set V)).induce C'.supp) :=
      { toFun := fun q => ⟨⟨q.1.1, compFinset_subset C' ((hsupp_iff q.1).mp q.2)⟩, (mem_compFinset.mp ((hsupp_iff q.1).mp q.2)).choose_spec⟩
        invFun := fun q => ⟨⟨q.1.1, hQ'_sub_B0 (mem_compFinset.mpr ⟨Finset.mem_coe.mp q.1.2, q.2⟩)⟩,
          (hsupp_iff _).mpr (mem_compFinset.mpr ⟨Finset.mem_coe.mp q.1.2, q.2⟩)⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    exact hclean C_B0 ⟨m, hm_odd, hm1, by rw [hb_eq]; exact hm_le, ⟨eIso.trans (by rw [hb_eq]; exact φ)⟩⟩
  -- (d) Balance `D'` via `balance_nondivisible`, build `(c_tri, iL_tri)`, and prove `P c_tri iL_tri ∧ IsTerminal G c_tri iS X`!
  have hcard_D' : Fintype.card ↥(D' : Set V) = 2 * s + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    have h1 : st.center ∉ ar.hs.Dcur.erase u_sw := fun h => hc_notD (Finset.mem_erase.mp h).2
    have h2 := Finset.card_insert_of_notMem h1
    have h3 := Finset.card_erase_add_one (compFinset_subset C hsw_Q)
    have h4 := ar.hs.card_Dcur; have h5 := (card_Aset_and_Bset hnear hmin.hfail).2
    rw [hb_eq] at h5; dsimp only [D']; omega
  have hbr : 2 < r := by have := accCount_pos G c₀ iS; have := accCount_add_inaccCount G c₀ iS; omega
  have hndvd : ¬ 2 ∣ Fintype.card ↥(D' : Set V) := by rw [hcard_D']; omega
  rcases balance_nondivisible hmin (G.induce (D' : Set V)) (by omega : 2 ≤ 2) hbr hore_D'
      ⟨fun _ => hcol_D', fun h => by omega⟩ hndvd with ⟨fD, hfD_prop, hfD_eq⟩
  -- Find the unique surplus color `jL : Fin 2` of `fD` (`size s + 1`, other color `size s`)!
  have hex_jL : ∃ jL : Fin 2, (colorClass fD jL).card = s + 1 ∧ ∀ j : Fin 2, j ≠ jL → (colorClass fD j).card = s := by
    have hsum : (colorClass fD 0).card + (colorClass fD 1).card = 2 * s + 1 := by
      have hs1 := Finset.card_eq_sum_card_fiberwise (f := fD) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      have hfin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [Finset.card_univ, hcard_D', hfin, Finset.sum_pair (by decide)] at hs1
      change 2 * s + 1 = (colorClass fD 0).card + (colorClass fD 1).card at hs1
      exact hs1.symm
    have h01 := hfD_eq 0 1; have h10 := hfD_eq 1 0
    change (colorClass fD 0).card ≤ (colorClass fD 1).card + 1 at h01
    change (colorClass fD 1).card ≤ (colorClass fD 0).card + 1 at h10
    by_cases h0 : (colorClass fD 0).card = s + 1
    · exact ⟨0, h0, fun j hj => by have h1 : j = 1 := fin2_ne_eq_other hj; rw [h1]; omega⟩
    · exact ⟨1, by omega, fun j hj => by have h1 : j = 0 := fin2_ne_eq_other hj; rw [h1]; omega⟩
  rcases hex_jL with ⟨jL, hjL_card, hj_oth_card⟩
  have hiL_in : iL ∈ inaccClasses G c₀ iS := surplus_mem_inaccClasses hnear hmin.hfail
  obtain ⟨i₀, hi₀_er⟩ := Finset.card_pos.mp (show 0 < ((inaccClasses G c₀ iS).erase iL).card by
    have := Finset.card_erase_add_one hiL_in; change (inaccClasses G c₀ iS).card = 2 at hb_eq; omega)
  have hi₀_ne_L : i₀ ≠ iL := (Finset.mem_erase.mp hi₀_er).1
  have hi₀_in : i₀ ∈ inaccClasses G c₀ iS := (Finset.mem_erase.mp hi₀_er).2
  have hi₀_notAcc : i₀ ∉ accClasses G c₀ iS := (Finset.mem_sdiff.mp hi₀_in).2
  have hiL_notAcc : iL ∉ accClasses G c₀ iS := (Finset.mem_sdiff.mp hiL_in).2
  have hinacc_eq : inaccClasses G c₀ iS = {i₀, iL} := by
    refine (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hi₀_in, Finset.singleton_subset_iff.mpr hiL_in⟩) ?_).symm
    rw [Finset.card_pair hi₀_ne_L]; change (inaccClasses G c₀ iS).card = 2 at hb_eq; omega
  let c_tri : V → Fin r := fun z =>
    if hz : z ∈ D' then (if fD ⟨z, hz⟩ = jL then iL else i₀)
    else if z = u_sw then X
    else if z ∈ ar.hs.Hcur then H
    else c₀ z
  have hctri_case : ∀ z : V,
      (∃ hz : z ∈ D', fD ⟨z, hz⟩ = jL ∧ c_tri z = iL) ∨
      (∃ hz : z ∈ D', fD ⟨z, hz⟩ ≠ jL ∧ c_tri z = i₀) ∨
      (z = u_sw ∧ c_tri z = X) ∨
      (z ∈ ar.hs.Hcur ∧ c_tri z = H) ∨
      (z ∉ D' ∧ z ≠ u_sw ∧ z ∉ ar.hs.Hcur ∧ z ∈ otherAcc G c₀ iS H ∧ z ≠ st.center ∧ c_tri z = c₀ z) := by
    intro z
    by_cases h1 : z ∈ D'
    · by_cases hfL : fD ⟨z, h1⟩ = jL
      · exact Or.inl ⟨h1, hfL, by simp only [c_tri, h1, hfL, ↓reduceDIte, ↓reduceIte]⟩
      · exact Or.inr (Or.inl ⟨h1, hfL, by simp only [c_tri, h1, hfL, ↓reduceDIte, ↓reduceIte]⟩)
    · by_cases h2 : z = u_sw
      · exact Or.inr (Or.inr (Or.inl ⟨h2, by dsimp only [c_tri]; simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]⟩))
      · by_cases h3 : z ∈ ar.hs.Hcur
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by simp only [c_tri, h1, h2, h3, ↓reduceDIte, ↓reduceIte]⟩)))
        · have hz_nc : z ≠ st.center := fun h => h1 (h ▸ Finset.mem_insert_self _ _)
          have hz_nD : z ∉ ar.hs.Dcur := fun h => h1 (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h2, h⟩)))
          have hzA : z ∈ ar.hs.Acur := by rw [ar.hs.Acur_eq_compl_Dcur]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_nD⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, (Finset.mem_union.mp hzA).resolve_right h3, hz_nc,
            by simp only [c_tri, h1, h2, h3, ↓reduceDIte, ↓reduceIte]⟩)))
  have hctri_prop : IsProper G c_tri := by
    intro a b' hab hEq
    have hsw_miss : ∀ y ∈ colorClass c₀ X, y ≠ st.center → ¬ G.Adj u_sw y := fun y hy hne hadj => by
      have hm : y ∈ N_in G (colorClass c₀ X) u_sw := mem_N_in.mpr ⟨hadj, hy⟩
      rw [hsw_soloX] at hm; exact hne (Finset.mem_singleton.mp hm)
    have hH_ne_L : H ≠ iL := fun h => hiL_notAcc (h ▸ hHacc)
    have hH_ne_0 : H ≠ i₀ := fun h => hi₀_notAcc (h ▸ hHacc)
    have hX_ne_0 : X ≠ i₀ := fun h => hi₀_notAcc (h ▸ hXacc)
    rcases hctri_case a with ⟨haD, hfa1, hfa⟩ | ⟨haD, hfa1, hfa⟩ | ⟨hau, hfa⟩ | ⟨haH, hfa⟩ | ⟨_, _, _, haO, hanc, hfa⟩ <;>
    rcases hctri_case b' with ⟨hbD, hfb1, hfb⟩ | ⟨hbD, hfb1, hfb⟩ | ⟨hbu, hfb⟩ | ⟨hbH, hfb⟩ | ⟨_, _, _, hbO, hbnc, hfb⟩ <;>
    rw [hfa, hfb] at hEq
    · exact hfD_prop ⟨a, haD⟩ ⟨b', hbD⟩ hab (hfa1.trans hfb1.symm)
    · exact hi₀_ne_L hEq.symm
    · exact hXL hEq.symm
    · exact hH_ne_L hEq.symm
    · exact hiL_notAcc (hEq ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hbO)).2)
    · exact hi₀_ne_L hEq
    · exact hfD_prop ⟨a, haD⟩ ⟨b', hbD⟩ hab ((fin2_ne_eq_other hfa1).trans (fin2_ne_eq_other hfb1).symm)
    · exact hX_ne_0 hEq.symm
    · exact hH_ne_0 hEq.symm
    · exact hi₀_notAcc (hEq ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hbO)).2)
    · exact hXL hEq
    · exact hX_ne_0 hEq
    · exact hab.ne (hau.trans hbu.symm)
    · exact hHneX.symm hEq
    · exact hsw_miss b' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩) hbnc (hau ▸ hab)
    · exact hH_ne_L hEq
    · exact hH_ne_0 hEq
    · exact hHneX hEq
    · exact ar.hs.hH_indep a haH b' hbH hab
    · exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp hbO)).1 hEq.symm
    · exact hiL_notAcc (hEq.symm ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp haO)).2)
    · exact hi₀_notAcc (hEq.symm ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp haO)).2)
    · exact hsw_miss a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩) hanc (hbu ▸ hab.symm)
    · exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp haO)).1 hEq
    · exact hnear.2.1 a b' hab hEq
  have hctri_H : colorClass c_tri H = ar.hs.Hcur := by
    ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hctri_case z with ⟨hzD, _, hfz⟩ | ⟨hzD, _, hfz⟩ | ⟨hzu, hfz⟩ | ⟨hzH, hfz⟩ | ⟨_, _, hz_nH, hzO, _, hfz⟩
    · refine ⟨fun h => False.elim (hiL_notAcc ((hfz.symm.trans h) ▸ hHacc)), fun hH => False.elim ?_⟩
      rcases Finset.mem_insert.mp hzD with hzc | hz_er
      · exact Finset.disjoint_left.mp ar.hs.disj_otherAcc_Hcur (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hc_X0).2.symm ▸ hX_er)) (hzc ▸ hH)
      · exact hnotD_of_A (Finset.mem_union.mpr (Or.inr hH)) (Finset.mem_erase.mp hz_er).2
    · refine ⟨fun h => False.elim (hi₀_notAcc ((hfz.symm.trans h) ▸ hHacc)), fun hH => False.elim ?_⟩
      rcases Finset.mem_insert.mp hzD with hzc | hz_er
      · exact Finset.disjoint_left.mp ar.hs.disj_otherAcc_Hcur (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hc_X0).2.symm ▸ hX_er)) (hzc ▸ hH)
      · exact hnotD_of_A (Finset.mem_union.mpr (Or.inr hH)) (Finset.mem_erase.mp hz_er).2
    · exact ⟨fun h => False.elim (hHneX (hfz.symm.trans h).symm), fun hH => False.elim (hsw_notA (Finset.mem_union.mpr (Or.inr (hzu ▸ hH))))⟩
    · exact ⟨fun _ => hzH, fun _ => hfz⟩
    · exact ⟨fun h => False.elim ((Finset.mem_erase.mp (mem_otherAcc_iff.mp hzO)).1 (hfz.symm.trans h)), fun h => False.elim (hz_nH h)⟩
  have hctri_X : colorClass c_tri X = X' := by
    ext z; simp only [X', colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    rcases hctri_case z with ⟨hzD, _, hfz⟩ | ⟨hzD, _, hfz⟩ | ⟨hzu, hfz⟩ | ⟨hzH, hfz⟩ | ⟨_, hzu, _, _, hzc, hfz⟩
    · refine ⟨fun h => False.elim (hXL (hfz.symm.trans h).symm), fun h => False.elim ?_⟩
      rcases h with hzu | ⟨hzc, hzX⟩
      · rcases Finset.mem_insert.mp hzD with hEq | hz_er
        · exact hc_notD ((hzu.symm.trans hEq) ▸ compFinset_subset C hsw_Q)
        · exact (Finset.mem_erase.mp hz_er).1 hzu
      · rcases Finset.mem_insert.mp hzD with hEq | hz_er
        · exact hzc hEq
        · exact hnotD_of_A (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr (hzX.symm ▸ hX_er)))) (Finset.mem_erase.mp hz_er).2
    · refine ⟨fun h => False.elim (hi₀_notAcc ((hfz.symm.trans h) ▸ hXacc)), fun h => False.elim ?_⟩
      rcases h with hzu | ⟨hzc, hzX⟩
      · rcases Finset.mem_insert.mp hzD with hEq | hz_er
        · exact hc_notD ((hzu.symm.trans hEq) ▸ compFinset_subset C hsw_Q)
        · exact (Finset.mem_erase.mp hz_er).1 hzu
      · rcases Finset.mem_insert.mp hzD with hEq | hz_er
        · exact hzc hEq
        · exact hnotD_of_A (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr (hzX.symm ▸ hX_er)))) (Finset.mem_erase.mp hz_er).2
    · exact ⟨fun _ => Or.inl hzu, fun _ => hfz⟩
    · exact ⟨fun h => False.elim (hHneX (hfz.symm.trans h)), fun h => False.elim (by
        rcases h with hzu | ⟨_, hzX⟩
        · exact hsw_notA (Finset.mem_union.mpr (Or.inr (hzu ▸ hzH)))
        · exact Finset.disjoint_left.mp ar.hs.disj_otherAcc_Hcur (mem_otherAcc_iff.mpr (hzX.symm ▸ hX_er)) hzH)⟩
    · rw [hfz]; exact ⟨fun h => Or.inr ⟨hzc, h⟩, fun h => by rcases h with hzu' | ⟨_, hzX⟩; exact False.elim (hzu hzu'); exact hzX⟩
  have hctri_oth : ∀ Y ∈ ((accClasses G c₀ iS).erase H).erase X, colorClass c_tri Y = colorClass c₀ Y := by
    intro Y hY; ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
    have hYX := (Finset.mem_erase.mp hY).1; have hY_er := (Finset.mem_erase.mp hY).2
    have hYH := (Finset.mem_erase.mp hY_er).1; have hYacc := (Finset.mem_erase.mp hY_er).2
    rcases hctri_case z with ⟨hzD, _, hfz⟩ | ⟨hzD, _, hfz⟩ | ⟨hzu, hfz⟩ | ⟨hzH, hfz⟩ | ⟨_, _, _, _, _, hfz⟩
    · refine ⟨fun h => False.elim (hiL_notAcc ((hfz.symm.trans h) ▸ hYacc)), fun hY0 => False.elim ?_⟩
      rcases Finset.mem_insert.mp hzD with hzc | hz_er
      · exact hYX ((hzc ▸ hY0).symm.trans (Finset.mem_filter.mp hc_X0).2)
      · exact hnotD_of_A (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr (hY0.symm ▸ hY_er)))) (Finset.mem_erase.mp hz_er).2
    · refine ⟨fun h => False.elim (hi₀_notAcc ((hfz.symm.trans h) ▸ hYacc)), fun hY0 => False.elim ?_⟩
      rcases Finset.mem_insert.mp hzD with hzc | hz_er
      · exact hYX ((hzc ▸ hY0).symm.trans (Finset.mem_filter.mp hc_X0).2)
      · exact hnotD_of_A (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr (hY0.symm ▸ hY_er)))) (Finset.mem_erase.mp hz_er).2
    · exact ⟨fun h => False.elim (hYX (hfz.symm.trans h).symm), fun h => False.elim (hsw_notA (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((hzu ▸ h).symm ▸ hY_er)))))⟩
    · exact ⟨fun h => False.elim (hYH (hfz.symm.trans h).symm), fun h => False.elim (Finset.disjoint_left.mp ar.hs.disj_otherAcc_Hcur (mem_otherAcc_iff.mpr (h.symm ▸ hY_er)) hzH)⟩
    · rw [hfz]
  have hctri_iL_card : (colorClass c_tri iL).card = s + 1 := by
    have hbij : (colorClass c_tri iL).card = (colorClass fD jL).card := by
      refine Finset.card_bij (fun z hz => ⟨z, ?_⟩) ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
      · have hfz := (Finset.mem_filter.mp hz).2
        rcases hctri_case z with ⟨hzD, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, hzO, _, h⟩
        · exact hzD
        · exact False.elim (hi₀_ne_L (h.symm.trans hfz))
        · exact False.elim (hXL (h.symm.trans hfz))
        · exact False.elim (hiL_notAcc ((h.symm.trans hfz) ▸ hHacc))
        · exact False.elim (hiL_notAcc ((h.symm.trans hfz) ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hzO)).2))
      · intro z hz; have hfz := (Finset.mem_filter.mp hz).2
        rcases hctri_case z with ⟨_, hfj, _⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, hzO, _, h⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩
        · exact False.elim (hi₀_ne_L (h.symm.trans hfz))
        · exact False.elim (hXL (h.symm.trans hfz))
        · exact False.elim (hiL_notAcc ((h.symm.trans hfz) ▸ hHacc))
        · exact False.elim (hiL_notAcc ((h.symm.trans hfz) ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hzO)).2))
      · intro q hq
        refine ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
        have hqD : q.1 ∈ D' := q.2
        have hfq : fD ⟨q.1, hqD⟩ = jL := (Finset.mem_filter.mp hq).2
        simp only [c_tri, hqD, ↓reduceDIte, hfq, ↓reduceIte]
    rw [hbij, hjL_card]
  have hctri_i0_card : (colorClass c_tri i₀).card = s := by
    let jO : Fin 2 := if jL = 0 then 1 else 0
    have hjO_ne : jO ≠ jL := fin2_other_ne jL
    have hbij : (colorClass c_tri i₀).card = (colorClass fD jO).card := by
      refine Finset.card_bij (fun z hz => ⟨z, ?_⟩) ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
      · have hfz := (Finset.mem_filter.mp hz).2
        rcases hctri_case z with ⟨_, _, h⟩ | ⟨hzD, _, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, hzO, _, h⟩
        · exact False.elim (hi₀_ne_L (h.symm.trans hfz).symm)
        · exact hzD
        · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ hXacc))
        · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ hHacc))
        · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hzO)).2))
      · intro z hz; have hfz := (Finset.mem_filter.mp hz).2
        rcases hctri_case z with ⟨_, _, h⟩ | ⟨_, hfn, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, hzO, _, h⟩
        · exact False.elim (hi₀_ne_L (h.symm.trans hfz).symm)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fin2_ne_eq_other hfn⟩
        · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ hXacc))
        · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ hHacc))
        · exact False.elim (hi₀_notAcc ((h.symm.trans hfz) ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hzO)).2))
      · intro q hq; have hfq := (Finset.mem_filter.mp hq).2
        refine ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
        have hqD : q.1 ∈ D' := q.2
        have hfn : fD ⟨q.1, hqD⟩ ≠ jL := by simpa [hfq] using hjO_ne
        simp only [c_tri, hqD, ↓reduceDIte, hfn, ↓reduceIte]
    rw [hbij, hj_oth_card jO hjO_ne]
  have hctri_near : IsNearColoring G r s c_tri iS iL := by
    refine ⟨hnear.1, hctri_prop, ?_, hctri_iL_card, ?_⟩
    · by_cases hHS : H = iS
      · rw [← hHS, hctri_H, ar.hs.card_Hcur, hHS]; exact hnear.2.2.1
      · rw [hctri_oth iS (Finset.mem_erase.mpr ⟨hXS.symm, Finset.mem_erase.mpr ⟨fun h => hHS h.symm, mem_accClasses_self G c₀ iS⟩⟩)]
        exact hnear.2.2.1
    · intro i hiS hiL
      by_cases hiAcc : i ∈ accClasses G c₀ iS
      · by_cases hiH : i = H
        · subst i; rw [hctri_H, ar.hs.card_Hcur]; exact hnear.2.2.2.2 H hiS hiL
        · by_cases hiX : i = X
          · subst i; rw [hctri_X]
            have hni : u_sw ∉ (colorClass c₀ X).erase st.center := fun h =>
              hsw_notA (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2.symm ▸ hX_er))))
            rw [Finset.card_insert_of_notMem hni, Finset.card_erase_add_one hc_X0]; exact hnear.2.2.2.2 X hiS hiL
          · rw [hctri_oth i (Finset.mem_erase.mpr ⟨hiX, Finset.mem_erase.mpr ⟨hiH, hiAcc⟩⟩)]
            exact hnear.2.2.2.2 i hiS hiL
      · have hi_in : i ∈ inaccClasses G c₀ iS := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiAcc⟩
        rw [hinacc_eq] at hi_in
        rcases Finset.mem_insert.mp hi_in with hi0 | hL
        · rw [hi0]; exact hctri_i0_card
        · exact False.elim (hiL (Finset.mem_singleton.mp hL))
  have hacc_tri : accClasses G c_tri iS = accClasses G c₀ iS := by
    have hsub : accClasses G c₀ iS ⊆ accClasses G c_tri iS := fun Y hY =>
      (mem_accClasses_iff G c_tri iS Y).mpr
        (reachesIn_mono (Finset.subset_univ _) (hsurv st.center u_sw hc_X0 hc_immov hsw_B hsw_solo_all c_tri hctri_oth hctri_H hctri_X Y hY))
    exact (Finset.eq_of_subset_of_card_le hsub (hmax.2 c_tri iS iL hctri_near)).symm
  have hB_tri : Bset G c_tri iS = D' := by
    ext z; simp only [Bset, inaccClasses, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hacc_tri]
    rcases hctri_case z with ⟨hzD, _, hfz⟩ | ⟨hzD, _, hfz⟩ | ⟨hzu, hfz⟩ | ⟨hzH, hfz⟩ | ⟨hz_nD, _, _, hzO, _, hfz⟩
    · exact ⟨fun _ => hzD, fun _ => hfz.symm ▸ hiL_notAcc⟩
    · exact ⟨fun _ => hzD, fun _ => hfz.symm ▸ hi₀_notAcc⟩
    · exact ⟨fun h => False.elim (h (hfz.symm ▸ hXacc)), fun hD => False.elim (by
        rcases Finset.mem_insert.mp hD with hEq | her
        · exact hc_notD ((hzu.symm.trans hEq) ▸ compFinset_subset C hsw_Q)
        · exact (Finset.mem_erase.mp her).1 hzu)⟩
    · exact ⟨fun h => False.elim (h (hfz.symm ▸ hHacc)), fun hD => False.elim (by
        rcases Finset.mem_insert.mp hD with hzc | her
        · exact Finset.disjoint_left.mp ar.hs.disj_otherAcc_Hcur (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hc_X0).2.symm ▸ hX_er)) (hzc ▸ hzH)
        · exact hnotD_of_A (Finset.mem_union.mpr (Or.inr hzH)) (Finset.mem_erase.mp her).2)⟩
    · exact ⟨fun h => False.elim (h (hfz.symm ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hzO)).2)), fun hD => False.elim (hz_nD hD)⟩
  have hclean_tri : IsClean G c_tri iS := by
    have hb_tri : inaccCount G c_tri iS = 2 := by unfold inaccCount inaccClasses; rw [hacc_tri]; exact hb_eq
    rw [IsClean, hb_tri]
    let eBD : G.induce (Bset G c_tri iS : Set V) ≃g G.induce (D' : Set V) :=
      { toFun := fun q => ⟨q.1, hB_tri ▸ q.2⟩, invFun := fun q => ⟨q.1, hB_tri.symm ▸ q.2⟩
        left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => Subtype.ext rfl, map_rel_iff' := Iff.rfl }
    intro C_b hCb
    let C_d : (G.induce (D' : Set V)).ConnectedComponent := C_b.map eBD.toHom
    have heq_iso : ((G.induce (Bset G c_tri iS : Set V)).induce C_b.supp) ≃g ((G.induce (D' : Set V)).induce C_d.supp) :=
      { toFun := fun q => ⟨eBD q.1, congrArg (SimpleGraph.ConnectedComponent.map eBD.toHom) q.2⟩
        invFun := fun q => ⟨eBD.symm q.1, by
          have h1 : (G.induce (D' : Set V)).connectedComponentMk q.1 = C_b.map eBD.toHom := q.2
          obtain ⟨a₀, ha₀⟩ := C_b.nonempty_supp
          have h2 : (G.induce (D' : Set V)).Reachable q.1 (eBD a₀) :=
            SimpleGraph.ConnectedComponent.exact (h1.trans (by rw [← ha₀]; rfl))
          have h3 : (G.induce (Bset G c_tri iS : Set V)).Reachable (eBD.symm q.1) a₀ := by
            have := h2.map eBD.symm.toHom; simpa using this
          exact (SimpleGraph.ConnectedComponent.sound h3).trans ha₀⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    rcases hCb with ⟨m, hm1, hm2, hm3, ⟨φ⟩⟩
    exact hclean_D' C_d ⟨m, hm1, hm2, hm3, ⟨heq_iso.symm.trans φ⟩⟩
  exact ⟨c_tri, hctri_near, hacc_tri, hctri_oth, hctri_H, hctri_X, hB_tri, hclean_tri,
    hcard_D', hore_D', hcol_D', hclean_D'⟩

/-- Helper for Section 9.2 Case B: in a clean 2-color near-coloring `c_tri` with terminal target `X`,
any regular `z ∈ Bset G c_tri iS` solo at `y ∈ colorClass c_tri X` forces `degIn G (Bset G c_tri iS) y ≤ 3`. -/
private lemma solo_tri_deg_le3 (hmin : IsMinCounterexample r s G)
    {c_tri : V → Fin r} {iS iL X : Fin r} {D' : Finset V}
    (hctri_near : IsNearColoring G r s c_tri iS iL)
    (hbt : inaccCount G c_tri iS = 2) (hat : 2 ≤ accCount G c_tri iS)
    (hX_term_tri : IsTerminal G c_tri iS X) (hB_tri : Bset G c_tri iS = D')
    (hcard_D' : Fintype.card ↥(D' : Set V) = 2 * s + 1)
    (hore_D' : HasOreDegreeLe (G.induce (D' : Set V)) (2 * 2))
    (hcol_D' : (G.induce (D' : Set V)).Colorable 2)
    (hclean_D' : ∀ C' : (G.induce (D' : Set V)).ConnectedComponent,
      ¬ IsExceptionalBicliqueAt 2 ((G.induce (D' : Set V)).induce C'.supp))
    {z y : V} (hzD' : z ∈ D') (hz_reg : IsRegular G r z) (hyX : y ∈ colorClass c_tri X)
    (hz_solo : N_in G (colorClass c_tri X) z = {y}) :
    degIn G D' y ≤ 3 := by
  have hbr : 2 < r := by have := accCount_add_inaccCount G c_tri iS; omega
  let st_t := TermState.ofBase hctri_near hX_term_tri.1
  have hDt := TermState.D_ofBase hctri_near hX_term_tri.1
  have hbal_z := balance_delete_from_clean hmin (G.induce (D' : Set V)) (by omega : 2 ≤ 2) hbr
    hcard_D' hore_D' hcol_D' hclean_D' ⟨z, hzD'⟩
  let eDel : G.induce (st_t.D.erase z : Set V) ≃g
      ((G.induce (D' : Set V)).induce {q : ↥(D' : Set V) | q ≠ ⟨z, hzD'⟩}) :=
    { toFun := fun q => ⟨⟨q.1, hB_tri ▸ hDt ▸ (Finset.mem_erase.mp q.2).2⟩, fun h => (Finset.mem_erase.mp q.2).1 (congrArg Subtype.val h)⟩
      invFun := fun q => ⟨q.1.1, Finset.mem_erase.mpr ⟨fun h => q.2 (Subtype.ext h), hDt.symm ▸ hB_tri.symm ▸ q.1.2⟩⟩
      left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => Subtype.ext (Subtype.ext rfl), map_rel_iff' := Iff.rfl }
  have hz_del : st_t.IsDeletable z := ⟨hDt.symm ▸ hB_tri.symm ▸ hzD',
    by rw [hbt]; exact equitablyColorableFin_of_iso_cast' eDel hbal_z⟩
  have hy_immov : ¬ IsMovable G c_tri iS y := fun ⟨_, U, hUacc, hUX, hmiss⟩ => by
    have hcy : c_tri y = X := (Finset.mem_filter.mp hyX).2
    rw [hcy] at hUX
    exact st_t.solo_immovable hctri_near hmin.hfail (Or.inr ⟨hat, hX_term_tri⟩) hz_del
      ⟨hDt.symm ▸ hB_tri.symm ▸ hzD', hyX, hz_solo⟩ ⟨hX_term_tri.2.1, hyX, U, Finset.mem_erase.mpr ⟨hUX, hUacc⟩, hmiss⟩
  have hzy : G.Adj z y := (mem_N_in.mp (by rw [hz_solo]; exact Finset.mem_singleton_self y)).1
  have hy_deg_le : G.degree y ≤ r := by have := hmin.hadm.1 z y hzy; unfold IsRegular at hz_reg; omega
  have hdisj_A : Set.PairwiseDisjoint (((accClasses G c_tri iS).erase X) : Set (Fin r)) (fun Y => N_in G (colorClass c_tri Y) y) := by
    intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
  let NA := ((accClasses G c_tri iS).erase X).biUnion (fun Y => N_in G (colorClass c_tri Y) y)
  have hdisj_AB : Disjoint NA (N_in G D' y) := by
    rw [Finset.disjoint_left, ← hB_tri]; intro q h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2
      ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2 ▸ (Finset.mem_erase.mp hY).2)
  have hsubN : NA ∪ N_in G D' y ⊆ G.neighborFinset y := by
    intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset y q).mpr (mem_N_in.mp hqY).1
    · exact (G.mem_neighborFinset y q).mpr (mem_N_in.mp h2).1
  have hcle := Finset.card_le_card hsubN
  rw [Finset.card_union_of_disjoint hdisj_AB, Finset.card_biUnion hdisj_A, SimpleGraph.card_neighborFinset_eq_degree] at hcle
  have hNA_lb : accCount G c_tri iS - 1 ≤ ∑ Y ∈ (accClasses G c_tri iS).erase X, (N_in G (colorClass c_tri Y) y).card := by
    have her : ((accClasses G c_tri iS).erase X).card = accCount G c_tri iS - 1 := by
      rw [Finset.card_erase_of_mem hX_term_tri.1]; rfl
    calc accCount G c_tri iS - 1 = ∑ _Y ∈ (accClasses G c_tri iS).erase X, 1 := by simp [her]
      _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
          by_contra h0; push Not at h0
          exact hy_immov ⟨(Finset.mem_filter.mp hyX).2.symm ▸ hX_term_tri.1, Y, (Finset.mem_erase.mp hY).2,
            by rw [(Finset.mem_filter.mp hyX).2]; exact (Finset.mem_erase.mp hY).1,
            fun q hq hadj => by have := Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hadj, hq⟩⟩; omega⟩)
  have hr := accCount_add_inaccCount G c_tri iS; unfold degIn; omega

/-- Helper algebra for `triangle_extra_interchange`: derives eq. (11) from `hphi_sum` and `hdeg_rel`. -/
private lemma triangle_cost_sum_algebra
    {X₀ B₀ D' : Finset V} {c_ctr v p_last : V} {prev_ins : Finset V} {S_gain : Finset V}
    (hc_X0 : c_ctr ∈ X₀) (hvB : v ∈ B₀)
    (hS_sub : S_gain ⊆ N_in G X₀ p_last)
    {f : V → ℕ → ℚ} (hf : IsCostFn 2 f)
    (hconv : ∀ x d, 1 ≤ d → f x d - f x (d - 1) ≤ f x (d + 1) - f x d)
    (hphi_sum : ∑ y ∈ X₀, f y (degIn G B₀ y) ≤ ∑ y ∈ X₀.erase c_ctr, f y (degIn G D' y))
    (hzero_prev : ∀ y ∈ X₀.erase c_ctr, (∃ p ∈ prev_ins, G.Adj p y) → degIn G D' y ≤ 3)
    (hS_zero : ∀ y ∈ X₀.erase c_ctr, G.Adj p_last y → y ∉ S_gain → degIn G D' y ≤ 3)
    (hdeg_rel : ∀ y ∈ X₀.erase c_ctr, (∀ p ∈ prev_ins, ¬ G.Adj p y) →
      (¬ G.Adj p_last y → (G.Adj v y → degIn G D' y + 1 ≤ degIn G B₀ y) ∧
        (¬ G.Adj v y → degIn G D' y ≤ degIn G B₀ y)) ∧
      (G.Adj p_last y → (G.Adj v y → degIn G D' y ≤ degIn G B₀ y) ∧
        (¬ G.Adj v y → degIn G D' y ≤ degIn G B₀ y + 1))) :
    ∑ x ∈ N_in G X₀ v, (f x (degIn G B₀ x) - f x (degIn G B₀ x - 1)) ≤
    ∑ x ∈ S_gain, (f x (degIn G B₀ x + 1) - f x (degIn G B₀ x)) := by
  have hterm : ∀ y ∈ X₀,
      (if y ∈ N_in G X₀ v then f y (degIn G B₀ y) - f y (degIn G B₀ y - 1) else 0) -
      (if y ∈ S_gain then f y (degIn G B₀ y + 1) - f y (degIn G B₀ y) else 0) ≤
      f y (degIn G B₀ y) - (if y = c_ctr then (0 : ℚ) else f y (degIn G D' y)) := by
    intro y hyX
    have hzero_case : (if y = c_ctr then (0 : ℚ) else f y (degIn G D' y)) = 0 →
        (if y ∈ N_in G X₀ v then f y (degIn G B₀ y) - f y (degIn G B₀ y - 1) else 0) -
        (if y ∈ S_gain then f y (degIn G B₀ y + 1) - f y (degIn G B₀ y) else 0) ≤
        f y (degIn G B₀ y) - (if y = c_ctr then (0 : ℚ) else f y (degIn G D' y)) := by
      intro hz; rw [hz, sub_zero]
      have h1 : (if y ∈ N_in G X₀ v then f y (degIn G B₀ y) - f y (degIn G B₀ y - 1) else 0) ≤
          f y (degIn G B₀ y) := by
        split_ifs
        · linarith [hf.1 y (degIn G B₀ y - 1)]
        · exact hf.1 y _
      have h2 : 0 ≤ (if y ∈ S_gain then f y (degIn G B₀ y + 1) - f y (degIn G B₀ y) else 0) := by
        split_ifs
        · linarith [hf.2.1 y (degIn G B₀ y) (degIn G B₀ y + 1) (by omega)]
        · exact le_refl 0
      linarith
    by_cases hyc : y = c_ctr
    · exact hzero_case (by simp [hyc])
    · have hy_er : y ∈ X₀.erase c_ctr := Finset.mem_erase.mpr ⟨hyc, hyX⟩
      by_cases hhit_prev : ∃ p ∈ prev_ins, G.Adj p y
      · exact hzero_case (by simp only [hyc, ↓reduceIte]; exact hf.2.2 y _ (hzero_prev y hy_er hhit_prev))
      · push Not at hhit_prev
        have hbd := hdeg_rel y hy_er hhit_prev
        by_cases hyS : y ∈ S_gain
        · have hpy : G.Adj p_last y := (mem_N_in.mp (hS_sub hyS)).1
          simp only [hyS, hyc, ↓reduceIte]
          by_cases hvy : y ∈ N_in G X₀ v
          · simp only [hvy, ↓reduceIte]
            have hd1 : 1 ≤ degIn G B₀ y := Finset.card_pos.mpr ⟨v, mem_N_in.mpr ⟨(mem_N_in.mp hvy).1.symm, hvB⟩⟩
            have hc1 := hconv y (degIn G B₀ y) hd1
            have hmon := hf.2.1 y _ _ ((hbd.2 hpy).1 (mem_N_in.mp hvy).1)
            linarith
          · simp only [hvy, ↓reduceIte, zero_sub]
            have hmon := hf.2.1 y _ _ ((hbd.2 hpy).2 (fun h => hvy (mem_N_in.mpr ⟨h, hyX⟩)))
            linarith
        · by_cases hpy : G.Adj p_last y
          · exact hzero_case (by simp only [hyc, ↓reduceIte]; exact hf.2.2 y _ (hS_zero y hy_er hpy hyS))
          · simp only [hyS, hyc, ↓reduceIte, sub_zero]
            by_cases hvy : y ∈ N_in G X₀ v
            · simp only [hvy, ↓reduceIte]
              have hle := (hbd.1 hpy).1 (mem_N_in.mp hvy).1
              have hmon := hf.2.1 y (degIn G D' y) (degIn G B₀ y - 1) (by omega)
              linarith
            · simp only [hvy, ↓reduceIte]
              have hmon := hf.2.1 y _ _ ((hbd.1 hpy).2 (fun h => hvy (mem_N_in.mpr ⟨h, hyX⟩)))
              linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  have hsum_v : ∑ y ∈ X₀, (if y ∈ N_in G X₀ v then f y (degIn G B₀ y) - f y (degIn G B₀ y - 1) else 0) =
      ∑ y ∈ N_in G X₀ v, (f y (degIn G B₀ y) - f y (degIn G B₀ y - 1)) := by
    rw [← Finset.sum_filter]; congr 1; ext y; simp only [Finset.mem_filter, mem_N_in]; tauto
  have hsum_S : ∑ y ∈ X₀, (if y ∈ S_gain then f y (degIn G B₀ y + 1) - f y (degIn G B₀ y) else 0) =
      ∑ y ∈ S_gain, (f y (degIn G B₀ y + 1) - f y (degIn G B₀ y)) := by
    rw [← Finset.sum_filter]; congr 1; ext y
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hyS; exact (mem_N_in.mp (hS_sub hyS)).2
  have hsum_D' : ∑ y ∈ X₀, (if y = c_ctr then (0 : ℚ) else f y (degIn G D' y)) =
      ∑ y ∈ X₀.erase c_ctr, f y (degIn G D' y) := by
    rw [← Finset.add_sum_erase _ _ hc_X0]; simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl (fun y hy => by simp [(Finset.mem_erase.mp hy).1])
  rw [hsum_v, hsum_S, hsum_D'] at hsum
  linarith

/-- **Section 9.2 Case B (`triangle_extra_interchange`)**:
At `b = 2`, when a hard cycle `Q` (with insertion `p = ar.p_last`) meets its earliest prescribed pair
`st.clique = {u, u'}` at center `c = st.center` AND `¬ G.Adj p c`:
- Performing the extra interchange `u_sw ↔ c` at `X` yields a balanced CLEAN near-coloring `c_tri`!
- If `Q.card > 3`, this gives `Phi G f c_tri < Phi G f c₀` (strict contradiction when `0 < rootLoss`)!
- If `Q.card = 3`, this is a **triangle stop**: `Q = {p, u, u'}` (`G.Adj p u ∧ G.Adj p u'`), and eq. (11)
  holds with gain set `S_gain = (N_in G (colorClass c₀ X) ar.p_last).filter (· ∈ red.F)`! -/
theorem ActiveRun.triangle_extra_interchange (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G)
    {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P) (hP₀ : P c₀ iL)
    (hb_eq : inaccCount G c₀ iS = 2) (ha2 : 2 ≤ accCount G c₀ iS)
    (hclean : IsClean G c₀ iS) (hX_term : IsTerminal G c₀ iS X) (hsurv : ar.hs.SurvivesXSwap)
    (hvB : v ∈ Bset G c₀ iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c₀ iS) f)
    (hconv : ∀ x d, 1 ≤ d → f x d - f x (d - 1) ≤ f x (d + 1) - f x d)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c₀ iS X ≤ Phi G f c' iS X)
    (hloss_pos : 0 < ∑ x ∈ N_in G (colorClass c₀ X) v,
      (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)))
    (hP_tri : ∀ (u_sw c : V) (c_tri : V → Fin r) (iL_tri : Fin r),
      u_sw ∈ Bset G c₀ iS → IsRegular G r u_sw → c ∈ colorClass c₀ X → ¬ IsMovable G c₀ iS c →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) u_sw).card = 1) →
      IsNearColoring G r s c_tri iS iL_tri →
      (∀ Y ∈ ((accClasses G c₀ iS).erase H).erase X, colorClass c_tri Y = colorClass c₀ Y) →
      colorClass c_tri H = ar.hs.Hcur →
      colorClass c_tri X = insert u_sw ((colorClass c₀ X).erase c) →
      Bset G c_tri iS = insert c (ar.hs.Dcur.erase u_sw) →
      IsClean G c_tri iS →
      P c_tri iL_tri ∧ IsTerminal G c_tri iS X)
    (red : ReductionData G s c₀ iS X)
    (C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent)
    (hC : IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    {k : ℕ} (hk : k < red.steps.length) {u u' : V}
    (huu'_ne : u ≠ u') (hcl_eq : (red.steps[k]'hk).clique = {u, u'}) (huu'_adj : G.Adj u u')
    (huP : u ∈ (compFinset G ar.hs.Dcur C).erase ar.p_last)
    (hu'P : u' ∈ (compFinset G ar.hs.Dcur C).erase ar.p_last)
    (hp_nc : ¬ G.Adj ar.p_last (red.steps[k]'hk).center) :
    let Q := compFinset G ar.hs.Dcur C
    let st := red.steps[k]'hk
    Q = {ar.p_last, u, u'} ∧ G.Adj ar.p_last u ∧ G.Adj ar.p_last u' ∧
    u ∈ Bset G c₀ iS ∧ u' ∈ Bset G c₀ iS ∧
    st.center ∈ colorClass c₀ X ∧
    N_in G (colorClass c₀ X) u = {st.center} ∧ N_in G (colorClass c₀ X) u' = {st.center} ∧
    (N_in G (colorClass c₀ X) ar.p_last).card = 1 ∧
    ∑ x ∈ N_in G (colorClass c₀ X) v,
      (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)) ≤
    ∑ x ∈ (N_in G (colorClass c₀ X) ar.p_last).filter (· ∈ red.F),
      (f x (degIn G (Bset G c₀ iS) x + 1) - f x (degIn G (Bset G c₀ iS) x)) := by
  intro Q st
  have hb2 : 2 ≤ inaccCount G c₀ iS := by omega
  have hmax := (hfam.valid c₀ iL hP₀).1
  have hnear := hmax.1
  have hHacc := he.hH_acc
  have hHneX := he.hH_ne_X
  have hXacc := hX_term.1
  have hX_er : X ∈ (accClasses G c₀ iS).erase H := Finset.mem_erase.mpr ⟨hHneX.symm, hXacc⟩
  rcases ar.fresh_hardComp hmin hnear hb2 C hC with ⟨hp_Q, hdel_all, hdisj_prev, hP_comp⟩
  rcases trace_step_at red.hsteps_props hk with ⟨Ck, Dk, Hk, Hn, _, _, Rk, htr_k, hstep_k⟩
  have hst_inv := (trace_invariants red.hsteps_props).2.2.1 st (List.getElem_mem hk)
  have hc_X0 : st.center ∈ colorClass c₀ X := hst_inv.1
  have hc_immov : ¬ IsMovable G c₀ iS st.center := fun hm => hst_inv.2.2.1 (Finset.mem_filter.mpr ⟨hc_X0, hm⟩)
  have huQ : u ∈ Q := (Finset.mem_erase.mp huP).2
  have hu'Q : u' ∈ Q := (Finset.mem_erase.mp hu'P).2
  have huB : u ∈ Bset G c₀ iS := (Finset.mem_erase.mp (hP_comp.2.1 huP)).2
  have hu'B : u' ∈ Bset G c₀ iS := (Finset.mem_erase.mp (hP_comp.2.1 hu'P)).2
  have hcl_u : u ∈ st.clique := by rw [hcl_eq]; simp
  have hcl_u' : u' ∈ st.clique := by rw [hcl_eq]; simp
  have hu_c : G.Adj u st.center := (mem_N_in.mp (by rw [hstep_k.cut.solo u hcl_u]; exact Finset.mem_singleton_self _)).1
  have hu'_c : G.Adj u' st.center := (mem_N_in.mp (by rw [hstep_k.cut.solo u' hcl_u']; exact Finset.mem_singleton_self _)).1
  have hsoloX : ∀ z ∈ Q, G.Adj z st.center → N_in G (colorClass c₀ X) z = {st.center} := fun z hz hadj => by
    have h1 := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hz).2.2.2.1 X hX_er
    rcases Finset.card_eq_one.mp h1 with ⟨y, hy⟩
    have hm : st.center ∈ N_in G (colorClass c₀ X) z := mem_N_in.mpr ⟨hadj, hc_X0⟩
    rw [hy] at hm ⊢; rw [Finset.mem_singleton.mp hm]
  have hu_soloX := hsoloX u huQ hu_c
  have hu'_soloX := hsoloX u' hu'Q hu'_c
  have hp_cardX : (N_in G (colorClass c₀ X) ar.p_last).card = 1 :=
    (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hp_Q).2.2.2.1 X hX_er
  have hp_reg : IsRegular G r ar.p_last := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hp_Q).1
  have hQ_conn : (G.induce (Q : Set V)).Connected := compFinset_connected C
  have hQ_deg2 : ∀ z ∈ Q, degIn G Q z = 2 := fun z hz => by
    have h1 := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hz).2.2.1; rw [hb_eq] at h1; exact h1
  have hex_sw : ∃ u_sw u_stay : V, ({u_sw, u_stay} : Finset V) = {u, u'} ∧ u_sw ≠ u_stay ∧
      (Q.card > 3 → ¬ G.Adj ar.p_last u_sw) := by
    by_cases h1 : G.Adj ar.p_last u
    · by_cases h2 : G.Adj ar.p_last u'
      · have hQ3 := eq_triangle_of_connected_two_reg hQ_conn hQ_deg2 hp_Q huQ hu'Q h1 h2 huu'_adj
        have hc3 : Q.card = 3 := by
          rw [hQ3, Finset.card_insert_of_notMem (by simp [(Finset.mem_erase.mp huP).1.symm, (Finset.mem_erase.mp hu'P).1.symm]),
            Finset.card_pair huu'_ne]
        exact ⟨u, u', rfl, huu'_ne, fun h => by omega⟩
      · exact ⟨u', u, Finset.pair_comm u' u, huu'_ne.symm, fun _ => h2⟩
    · exact ⟨u, u', rfl, huu'_ne, fun _ => h1⟩
  rcases hex_sw with ⟨u_sw, u_stay, hsw_eq, hsw_ne, hsw_miss_p⟩
  have hsw_mem : u_sw ∈ ({u, u'} : Finset V) := by rw [← hsw_eq]; simp
  have hsw_Q : u_sw ∈ Q := by rcases Finset.mem_insert.mp hsw_mem with rfl | h; exact huQ; rw [Finset.mem_singleton.mp h]; exact hu'Q
  have hsw_B : u_sw ∈ Bset G c₀ iS := by rcases Finset.mem_insert.mp hsw_mem with rfl | h; exact huB; rw [Finset.mem_singleton.mp h]; exact hu'B
  have hsw_soloX : N_in G (colorClass c₀ X) u_sw = {st.center} := by
    rcases Finset.mem_insert.mp hsw_mem with rfl | h; exact hu_soloX; rw [Finset.mem_singleton.mp h]; exact hu'_soloX
  have hsw_solo_all := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hsw_Q).2.2.2.1
  have hsw_reg := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hsw_Q).1
  have hsw_solo_H := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hsw_Q).2.2.2.2
  let D' : Finset V := insert st.center (ar.hs.Dcur.erase u_sw)
  let X' : Finset V := insert u_sw ((colorClass c₀ X).erase st.center)
  have hsw_notA : u_sw ∉ ar.hs.Acur := by rw [ar.hs.Acur_eq_compl_Dcur]; simp [compFinset_subset C hsw_Q]
  have hbr : 2 < r := by have := accCount_pos G c₀ iS; have := accCount_add_inaccCount G c₀ iS; omega
  obtain ⟨c_tri, hctri_near, hacc_tri, hctri_oth, hctri_H, hctri_X, hB_tri, hclean_tri,
      hcard_D', hore_D', hcol_D', hclean_D'⟩ :=
    ar.triangle_extra_interchange_coloring hmin hmax hb_eq hclean hX_term hsurv red C hC hk
      huu'_ne hcl_eq huu'_adj huP hu'P hp_nc hsw_eq hsw_ne
  obtain ⟨hP_tri_c, hX_term_tri⟩ := hP_tri u_sw st.center c_tri iL hsw_B hsw_reg hc_X0 hc_immov hsw_solo_all
    hctri_near hctri_oth hctri_H hctri_X hB_tri hclean_tri
  change colorClass c_tri X = X' at hctri_X
  change Bset G c_tri iS = D' at hB_tri
  change Fintype.card ↥(D' : Set V) = 2 * s + 1 at hcard_D'
  change HasOreDegreeLe (G.induce (D' : Set V)) (2 * 2) at hore_D'
  change (G.induce (D' : Set V)).Colorable 2 at hcol_D'
  change ∀ C' : (G.induce (D' : Set V)).ConnectedComponent,
    ¬ IsExceptionalBicliqueAt 2 ((G.induce (D' : Set V)).induce C'.supp) at hclean_D'
  have hphi_le : Phi G f c₀ iS X ≤ Phi G f c_tri iS X := hmin_phi c_tri iL hP_tri_c
  -- 3. Now prove the cost bounds in `c_tri`!
  -- First, `degIn G D' u_sw ≤ 3` → `f u_sw (degIn G D' u_sw) = 0`!
  have hdeg_sw_le3 : degIn G D' u_sw ≤ 3 := by
    -- `u_sw` is regular (`r = a + 2`), meets all `a - 2` classes in `(acc₀.erase H).erase X`, and meets `ar.hs.Hcur`!
    let S_oth := ((accClasses G c₀ iS).erase H).erase X
    have hdisj_S : Set.PairwiseDisjoint (S_oth : Set (Fin r)) (fun Y => N_in G (colorClass c₀ Y) u_sw) := by
      intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    let NS := S_oth.biUnion (fun Y => N_in G (colorClass c₀ Y) u_sw)
    have hNS_sub : NS ⊆ otherAcc G c₀ iS H := fun q hq => by
      rcases Finset.mem_biUnion.mp hq with ⟨Y, hY, hqY⟩
      exact mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2.symm ▸ (Finset.mem_erase.mp hY).2)
    have hdisj_SH : Disjoint NS (N_in G ar.hs.Hcur u_sw) :=
      Finset.disjoint_left.mpr (fun q h1 h2 => Finset.disjoint_left.mp ar.hs.disj_otherAcc_Hcur (hNS_sub h1) (mem_N_in.mp h2).2)
    have hdisj_AD : Disjoint ar.hs.Acur ar.hs.Dcur := by rw [ar.hs.Acur_eq_compl_Dcur]; exact Finset.sdiff_disjoint
    have hdisj_SHD : Disjoint (NS ∪ N_in G ar.hs.Hcur u_sw) (N_in G D' u_sw) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_insert.mp (mem_N_in.mp h2).2 with rfl | hq_er
      · rcases Finset.mem_union.mp h1 with hS | hH'
        · rcases Finset.mem_biUnion.mp hS with ⟨Y, hY, hqY⟩
          exact (Finset.mem_erase.mp hY).1 ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2.symm.trans (Finset.mem_filter.mp hc_X0).2)
        · exact Finset.disjoint_left.mp ar.hs.disj_otherAcc_Hcur (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hc_X0).2.symm ▸ hX_er)) (mem_N_in.mp hH').2
      · have hqA : q ∈ ar.hs.Acur := by
          rcases Finset.mem_union.mp h1 with hS | hH'
          · exact Finset.mem_union.mpr (Or.inl (hNS_sub hS))
          · exact Finset.mem_union.mpr (Or.inr (mem_N_in.mp hH').2)
        exact Finset.disjoint_left.mp hdisj_AD hqA (Finset.mem_erase.mp hq_er).2
    have hsubN : (NS ∪ N_in G ar.hs.Hcur u_sw) ∪ N_in G D' u_sw ⊆ G.neighborFinset u_sw := by
      intro q hq; rcases Finset.mem_union.mp hq with h1 | hD
      · rcases Finset.mem_union.mp h1 with hS | hH'
        · rcases Finset.mem_biUnion.mp hS with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset _ _).mpr (mem_N_in.mp hqY).1
        · exact (G.mem_neighborFinset _ _).mpr (mem_N_in.mp hH').1
      · exact (G.mem_neighborFinset _ _).mpr (mem_N_in.mp hD).1
    have hcle := Finset.card_le_card hsubN
    rw [Finset.card_union_of_disjoint hdisj_SHD, Finset.card_union_of_disjoint hdisj_SH,
      Finset.card_biUnion hdisj_S, SimpleGraph.card_neighborFinset_eq_degree] at hcle
    have hS_card : S_oth.card = accCount G c₀ iS - 2 := by
      dsimp only [S_oth]; rw [Finset.card_erase_of_mem hX_er, Finset.card_erase_of_mem hHacc]; rfl
    have hNS_eq : ∑ Y ∈ S_oth, (N_in G (colorClass c₀ Y) u_sw).card = accCount G c₀ iS - 2 := by
      calc ∑ Y ∈ S_oth, (N_in G (colorClass c₀ Y) u_sw).card = ∑ _Y ∈ S_oth, 1 :=
            Finset.sum_congr rfl (fun Y hY => hsw_solo_all Y (Finset.mem_erase.mp hY).2)
        _ = accCount G c₀ iS - 2 := by simp [hS_card]
    have hr := accCount_add_inaccCount G c₀ iS; unfold IsRegular at hsw_reg; unfold degIn; omega
  -- Helper: for ANY regular `z ∈ D'` solo at `y ∈ X'` in `c_tri`, `degIn G D' y ≤ 3`!
  have hbt : inaccCount G c_tri iS = 2 := by unfold inaccCount inaccClasses; rw [hacc_tri]; exact hb_eq
  have hat : 2 ≤ accCount G c_tri iS := by unfold accCount; rw [hacc_tri]; exact ha2
  have hsolo_tri_le3 : ∀ z y : V, z ∈ D' → IsRegular G r z → y ∈ colorClass c_tri X →
      N_in G (colorClass c_tri X) z = {y} → degIn G D' y ≤ 3 :=
    fun _ _ hzD' hz_reg hyX hz_solo =>
      solo_tri_deg_le3 hmin hctri_near hbt hat hX_term_tri hB_tri hcard_D' hore_D' hcol_D' hclean_D'
        hzD' hz_reg hyX hz_solo
  -- For every `y ∈ (colorClass c₀ X).erase st.center`, `degIn G D' y = degIn G ar.hs.Dcur y`!
  have hdeg_D'_eq : ∀ y ∈ (colorClass c₀ X).erase st.center, degIn G D' y = degIn G ar.hs.Dcur y := by
    intro y hy
    have hyc := (Finset.mem_erase.mp hy).1; have hyX := (Finset.mem_erase.mp hy).2
    have hN : N_in G D' y = N_in G ar.hs.Dcur y := by
      ext q; simp only [D', mem_N_in, Finset.mem_insert, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro ⟨hadj, rfl | ⟨_, hqD⟩⟩
        · exact False.elim (hnear.2.1 y st.center hadj ((Finset.mem_filter.mp hyX).2.trans (Finset.mem_filter.mp hc_X0).2.symm))
        · exact ⟨hadj, hqD⟩
      · rintro ⟨hadj, hqD⟩
        refine ⟨hadj, Or.inr ⟨fun hEq => ?_, hqD⟩⟩
        have hm : y ∈ N_in G (colorClass c₀ X) u_sw := mem_N_in.mpr ⟨hEq ▸ hadj.symm, hyX⟩
        rw [hsw_soloX] at hm; exact hyc (Finset.mem_singleton.mp hm)
    unfold degIn; rw [hN]
  -- Every `rp ∈ ar.prev` has `rp.p_ins` solo at its unique `y ∈ X₀ \ {c}` in `c_tri`, so `degIn G D' y ≤ 3`!
  have hzero_prev : ∀ rp ∈ ar.prev, ∀ y ∈ (colorClass c₀ X).erase st.center, G.Adj rp.p_ins y → degIn G D' y ≤ 3 := by
    intro rp hrp y hy hadj
    have hpr := ar.hprev_props rp hrp
    have hp_D : rp.p_ins ∈ ar.hs.Dcur := Finset.mem_union.mpr (Or.inr ((ar.hOut_eq rp.p_ins).mpr (Or.inr ⟨rp, hrp, rfl⟩)))
    have hp_notQ : rp.p_ins ∉ Q := fun h => Finset.disjoint_left.mp (hdisj_prev rp hrp) h hpr.2.1
    have hp_ne_sw : rp.p_ins ≠ u_sw := fun h => hp_notQ (h ▸ hsw_Q)
    have hp_D' : rp.p_ins ∈ D' := Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hp_ne_sw, hp_D⟩))
    have hp_reg_r : IsRegular G r rp.p_ins := (hpr.2.2.2.2.2.2.2.2.2.2.1 rp.p_ins hpr.2.1).1
    have hp_solo0 : (N_in G (colorClass c₀ X) rp.p_ins).card = 1 :=
      (hpr.2.2.2.2.2.2.2.2.2.2.1 rp.p_ins hpr.2.1).2 X hX_er
    have hp_miss_sw : ¬ G.Adj rp.p_ins u_sw := fun h => hp_notQ (compFinset_closed C hsw_Q hp_D h.symm)
    have hp_solo_tri : N_in G (colorClass c_tri X) rp.p_ins = {y} := by
      have hp_solo0_y : N_in G (colorClass c₀ X) rp.p_ins = {y} := by
        rcases Finset.card_eq_one.mp hp_solo0 with ⟨q, hq⟩
        have hm : y ∈ N_in G (colorClass c₀ X) rp.p_ins := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hy).2⟩
        rw [hq] at hm ⊢; rw [Finset.mem_singleton.mp hm]
      rw [hctri_X]; ext q; simp only [X', mem_N_in, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      refine ⟨?_, fun hEq => hEq ▸ ⟨hadj, Or.inr ⟨(Finset.mem_erase.mp hy).1, (Finset.mem_erase.mp hy).2⟩⟩⟩
      rintro ⟨hq_adj, rfl | ⟨_, hqX⟩⟩
      · exact False.elim (hp_miss_sw hq_adj)
      · exact Finset.mem_singleton.mp (hp_solo0_y ▸ mem_N_in.mpr ⟨hq_adj, hqX⟩)
    exact hsolo_tri_le3 rp.p_ins y hp_D' hp_reg_r (by rw [hctri_X]; exact Finset.mem_insert.mpr (Or.inr hy)) hp_solo_tri
  -- For any `y ∈ (colorClass c₀ X).erase st.center` missed by all `rp ∈ ar.prev`, relate `degIn G ar.hs.Dcur y` to `degIn G B₀ y`:
  -- Every vertex in `ar.hs.OutH` is `ar.p_last` or some `rp.p_ins`, and `v ∈ ar.hs.InH`!
  have hdeg_rel : ∀ y ∈ (colorClass c₀ X).erase st.center, (∀ rp ∈ ar.prev, ¬ G.Adj rp.p_ins y) →
      (¬ G.Adj ar.p_last y → (G.Adj v y → degIn G D' y + 1 ≤ degIn G (Bset G c₀ iS) y) ∧
        (¬ G.Adj v y → degIn G D' y ≤ degIn G (Bset G c₀ iS) y)) ∧
      (G.Adj ar.p_last y → (G.Adj v y → degIn G D' y ≤ degIn G (Bset G c₀ iS) y) ∧
        (¬ G.Adj v y → degIn G D' y ≤ degIn G (Bset G c₀ iS) y + 1)) := by
    intro y hy hno_prev
    rw [hdeg_D'_eq y hy]
    have hsplit_sub : N_in G ar.hs.Dcur y ⊆ (if G.Adj ar.p_last y then {ar.p_last} else ∅) ∪
        ((N_in G (Bset G c₀ iS) y).erase v) := by
      intro q hq
      have hqy := (mem_N_in.mp hq).1; have hqD := (mem_N_in.mp hq).2
      rcases Finset.mem_union.mp hqD with hqB | hqOut
      · refine Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨fun hEq => (Finset.mem_sdiff.mp hqB).2 (hEq ▸ ar.hv_mem_In),
          mem_N_in.mpr ⟨hqy, (Finset.mem_sdiff.mp hqB).1⟩⟩))
      · rcases (ar.hOut_eq q).mp hqOut with rfl | ⟨rp, hrp, rfl⟩
        · exact Finset.mem_union.mpr (Or.inl (by simp [hqy.symm]))
        · exact False.elim (hno_prev rp hrp hqy.symm)
    have hle := (Finset.card_le_card hsplit_sub).trans (Finset.card_union_le _ _)
    unfold degIn
    constructor
    · intro hnp; simp only [hnp, ↓reduceIte, Finset.card_empty, zero_add] at hle
      constructor
      · intro hvy
        have hve := Finset.card_erase_add_one (mem_N_in.mpr ⟨hvy.symm, hvB⟩ : v ∈ N_in G (Bset G c₀ iS) y)
        omega
      · intro _; exact hle.trans (Finset.card_erase_le)
    · intro hp; simp only [hp, ↓reduceIte, Finset.card_singleton] at hle
      constructor
      · intro hvy
        have hve := Finset.card_erase_add_one (mem_N_in.mpr ⟨hvy.symm, hvB⟩ : v ∈ N_in G (Bset G c₀ iS) y)
        omega
      · intro _; have := Finset.card_erase_le (s := N_in G (Bset G c₀ iS) y) (a := v); omega
  -- Expand `Phi G f c₀ iS X ≤ Phi G f c_tri iS X`:
  have hphi_sum : ∑ y ∈ colorClass c₀ X, f y (degIn G (Bset G c₀ iS) y) ≤
      ∑ y ∈ (colorClass c₀ X).erase st.center, f y (degIn G D' y) := by
    unfold Phi at hphi_le
    rw [hctri_X, hB_tri] at hphi_le
    have hni : u_sw ∉ (colorClass c₀ X).erase st.center := fun h =>
      hsw_notA (Finset.mem_union.mpr (Or.inl (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2.symm ▸ hX_er))))
    rw [Finset.sum_insert hni, hf.2.2 u_sw _ (by rw [hb_eq]; exact hdeg_sw_le3), zero_add] at hphi_le
    exact hphi_le
  -- 4. First rule out `Q.card > 3`!
  have hQ_card_le3 : Q.card ≤ 3 := by
    by_contra hgt; push Not at hgt
    have hp_miss_sw : ¬ G.Adj ar.p_last u_sw := hsw_miss_p hgt
    -- `ar.p_last` is still solo at its unique `x ∈ X₀ \ {c}` in `c_tri`, so `degIn G D' x ≤ 3`!
    have hzero_p : ∀ y ∈ (colorClass c₀ X).erase st.center, G.Adj ar.p_last y → degIn G D' y ≤ 3 := by
      intro y hy hadj
      have hp_ne_sw : ar.p_last ≠ u_sw := fun h => by
        rcases Finset.mem_insert.mp hsw_mem with h1 | h2
        · exact (Finset.mem_erase.mp huP).1 (h1.symm.trans h.symm)
        · exact (Finset.mem_erase.mp hu'P).1 ((Finset.mem_singleton.mp h2).symm.trans h.symm)
      have hp_D' : ar.p_last ∈ D' := Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hp_ne_sw, compFinset_subset C hp_Q⟩))
      have hp_solo0_y : N_in G (colorClass c₀ X) ar.p_last = {y} := by
        rcases Finset.card_eq_one.mp hp_cardX with ⟨q, hq⟩
        have hm : y ∈ N_in G (colorClass c₀ X) ar.p_last := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hy).2⟩
        rw [hq] at hm ⊢; rw [Finset.mem_singleton.mp hm]
      have hp_solo_tri : N_in G (colorClass c_tri X) ar.p_last = {y} := by
        rw [hctri_X]; ext q; simp only [X', mem_N_in, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        refine ⟨?_, fun hEq => hEq ▸ ⟨hadj, Or.inr ⟨(Finset.mem_erase.mp hy).1, (Finset.mem_erase.mp hy).2⟩⟩⟩
        rintro ⟨hq_adj, rfl | ⟨_, hqX⟩⟩
        · exact False.elim (hp_miss_sw hq_adj)
        · exact Finset.mem_singleton.mp (hp_solo0_y ▸ mem_N_in.mpr ⟨hq_adj, hqX⟩)
      exact hsolo_tri_le3 ar.p_last y hp_D' hp_reg (by rw [hctri_X]; exact Finset.mem_insert.mpr (Or.inr hy)) hp_solo_tri
    have hterm : ∀ y ∈ colorClass c₀ X,
        (if y = st.center then (0 : ℚ) else f y (degIn G D' y)) +
        (if y ∈ N_in G (colorClass c₀ X) v then
          f y (degIn G (Bset G c₀ iS) y) - f y (degIn G (Bset G c₀ iS) y - 1) else 0) ≤
        f y (degIn G (Bset G c₀ iS) y) := by
      intro y hyX
      by_cases hyc : y = st.center
      · subst hyc; simp only [↓reduceIte, zero_add]
        split_ifs
        · linarith [hf.1 st.center (degIn G (Bset G c₀ iS) st.center - 1)]
        · exact hf.1 st.center _
      · simp only [hyc, ↓reduceIte]
        have hy_er : y ∈ (colorClass c₀ X).erase st.center := Finset.mem_erase.mpr ⟨hyc, hyX⟩
        by_cases hhit : (∃ rp ∈ ar.prev, G.Adj rp.p_ins y) ∨ G.Adj ar.p_last y
        · have hle3 : degIn G D' y ≤ 3 := by
            rcases hhit with ⟨rp, hrp, hadj⟩ | hadj
            · exact hzero_prev rp hrp y hy_er hadj
            · exact hzero_p y hy_er hadj
          rw [hf.2.2 y _ (by rw [hb_eq]; exact hle3), zero_add]
          split_ifs
          · linarith [hf.1 y (degIn G (Bset G c₀ iS) y - 1)]
          · exact hf.1 y _
        · push Not at hhit
          have hbd := (hdeg_rel y hy_er hhit.1).1 hhit.2
          by_cases hvy : y ∈ N_in G (colorClass c₀ X) v
          · simp only [hvy, ↓reduceIte]
            have hle := hbd.1 (mem_N_in.mp hvy).1
            have hmon := hf.2.1 y (degIn G D' y) (degIn G (Bset G c₀ iS) y - 1) (by omega)
            linarith
          · simp only [hvy, ↓reduceIte, add_zero]
            exact hf.2.1 y _ _ (hbd.2 (fun h => hvy (mem_N_in.mpr ⟨h, hyX⟩)))
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum
    have hsum1 : ∑ y ∈ colorClass c₀ X, (if y = st.center then (0 : ℚ) else f y (degIn G D' y)) =
        ∑ y ∈ (colorClass c₀ X).erase st.center, f y (degIn G D' y) := by
      rw [← Finset.add_sum_erase _ _ hc_X0]; simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl (fun y hy => by simp [(Finset.mem_erase.mp hy).1])
    have hsum2 : ∑ y ∈ colorClass c₀ X, (if y ∈ N_in G (colorClass c₀ X) v then
          f y (degIn G (Bset G c₀ iS) y) - f y (degIn G (Bset G c₀ iS) y - 1) else 0) =
        ∑ y ∈ N_in G (colorClass c₀ X) v,
          (f y (degIn G (Bset G c₀ iS) y) - f y (degIn G (Bset G c₀ iS) y - 1)) := by
      rw [← Finset.sum_filter]; congr 1; ext y; simp only [Finset.mem_filter, mem_N_in]; tauto
    rw [hsum1, hsum2] at hsum; linarith
  -- 5. Therefore `Q = {ar.p_last, u, u'}` is a TRIANGLE (`G.Adj ar.p_last u ∧ G.Adj ar.p_last u'`)!
  have hQ_eq : Q = {ar.p_last, u, u'} := by
    have hsub : ({ar.p_last, u, u'} : Finset V) ⊆ Q :=
      Finset.insert_subset_iff.mpr ⟨hp_Q, Finset.insert_subset_iff.mpr ⟨huQ, Finset.singleton_subset_iff.mpr hu'Q⟩⟩
    have hc3 : ({ar.p_last, u, u'} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [(Finset.mem_erase.mp huP).1.symm, (Finset.mem_erase.mp hu'P).1.symm]),
        Finset.card_pair huu'_ne]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hpu_adj : G.Adj ar.p_last u ∧ G.Adj ar.p_last u' := by
    have hNp_sub : N_in G Q ar.p_last ⊆ {u, u'} := by
      intro q hq; have hqQ := (mem_N_in.mp hq).2; rw [hQ_eq] at hqQ
      rcases Finset.mem_insert.mp hqQ with rfl | h1
      · exact False.elim ((mem_N_in.mp hq).1.ne rfl)
      · exact h1
    have hNp_eq : N_in G Q ar.p_last = {u, u'} :=
      Finset.eq_of_subset_of_card_le hNp_sub (by rw [Finset.card_pair huu'_ne]; have := hQ_deg2 ar.p_last hp_Q; unfold degIn at this; omega)
    exact ⟨(mem_N_in.mp (by rw [hNp_eq]; simp)).1, (mem_N_in.mp (by rw [hNp_eq]; simp)).1⟩
  -- 6. For the unique `x ∈ N_in G X₀ ar.p_last`: if `x ∉ red.F`, then `x` was originally immovable,
  --    meets `ar.hs.Hcur` (by `center_meets_Hcur_of_deletable_solo` with `ar.p_last`), and has `G.degree x ≤ r`,
  --    so `degIn G D' x = degIn G ar.hs.Dcur x ≤ 3` → `f x (degIn G D' x) = 0`!
  let S_gain := (N_in G (colorClass c₀ X) ar.p_last).filter (· ∈ red.F)
  have hS_zero : ∀ y ∈ (colorClass c₀ X).erase st.center, G.Adj ar.p_last y → y ∉ S_gain → degIn G D' y ≤ 3 := by
    intro y hy hadj hy_notS
    have hyX := (Finset.mem_erase.mp hy).2
    have hy_notF : y ∉ red.F := fun hF => hy_notS (Finset.mem_filter.mpr ⟨mem_N_in.mpr ⟨hadj, hyX⟩, hF⟩)
    have hy_immov : ¬ IsMovable G c₀ iS y := fun hm => hy_notF (red.hM_sub_F (Finset.mem_filter.mpr ⟨hyX, hm⟩))
    have hp_solo_y : N_in G (colorClass c₀ X) ar.p_last = {y} := by
      rcases Finset.card_eq_one.mp hp_cardX with ⟨q, hq⟩
      have hm : y ∈ N_in G (colorClass c₀ X) ar.p_last := mem_N_in.mpr ⟨hadj, hyX⟩
      rw [hq] at hm ⊢; rw [Finset.mem_singleton.mp hm]
    have hy_meets_H : Meets G ar.hs.Hcur y :=
      ar.hs.center_meets_Hcur_of_deletable_solo hnear hmin.hfail hyX (compFinset_subset C hp_Q) hp_solo_y (hdel_all ar.p_last hp_Q)
    have hy_deg_le : G.degree y ≤ r := by have := hmin.hadm.1 ar.p_last y hadj; unfold IsRegular at hp_reg; omega
    -- Reuse the exact same degree count as `degIn_Dcur_le_three_of_immov_reg` (using `G.degree y ≤ r`)!
    rw [hdeg_D'_eq y hy]
    let S_oth := ((accClasses G c₀ iS).erase H).erase X
    have hdisj_S : Set.PairwiseDisjoint (S_oth : Set (Fin r)) (fun Y => N_in G (colorClass c₀ Y) y) := by
      intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    let NS := S_oth.biUnion (fun Y => N_in G (colorClass c₀ Y) y)
    have hNS_sub : NS ⊆ otherAcc G c₀ iS H := fun q hq => by
      rcases Finset.mem_biUnion.mp hq with ⟨Y, hY, hqY⟩
      exact mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2.symm ▸ (Finset.mem_erase.mp hY).2)
    have hdisj_SH : Disjoint NS (N_in G ar.hs.Hcur y) :=
      Finset.disjoint_left.mpr (fun q h1 h2 => Finset.disjoint_left.mp ar.hs.disj_otherAcc_Hcur (hNS_sub h1) (mem_N_in.mp h2).2)
    have hdisj_AD : Disjoint ar.hs.Acur ar.hs.Dcur := by rw [ar.hs.Acur_eq_compl_Dcur]; exact Finset.sdiff_disjoint
    have hdisj_SHD : Disjoint (NS ∪ N_in G ar.hs.Hcur y) (N_in G ar.hs.Dcur y) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have hqA : q ∈ ar.hs.Acur := by
        rcases Finset.mem_union.mp h1 with hS | hH'
        · exact Finset.mem_union.mpr (Or.inl (hNS_sub hS))
        · exact Finset.mem_union.mpr (Or.inr (mem_N_in.mp hH').2)
      exact Finset.disjoint_left.mp hdisj_AD hqA (mem_N_in.mp h2).2
    have hsubN : (NS ∪ N_in G ar.hs.Hcur y) ∪ N_in G ar.hs.Dcur y ⊆ G.neighborFinset y := by
      intro q hq; rcases Finset.mem_union.mp hq with h1 | hD
      · rcases Finset.mem_union.mp h1 with hS | hH'
        · rcases Finset.mem_biUnion.mp hS with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset y q).mpr (mem_N_in.mp hqY).1
        · exact (G.mem_neighborFinset y q).mpr (mem_N_in.mp hH').1
      · exact (G.mem_neighborFinset y q).mpr (mem_N_in.mp hD).1
    have hcle := Finset.card_le_card hsubN
    rw [Finset.card_union_of_disjoint hdisj_SHD, Finset.card_union_of_disjoint hdisj_SH,
      Finset.card_biUnion hdisj_S, SimpleGraph.card_neighborFinset_eq_degree] at hcle
    have hS_card : S_oth.card = accCount G c₀ iS - 2 := by
      dsimp only [S_oth]; rw [Finset.card_erase_of_mem hX_er, Finset.card_erase_of_mem hHacc]; rfl
    have hNS_lb : accCount G c₀ iS - 2 ≤ ∑ Y ∈ S_oth, (N_in G (colorClass c₀ Y) y).card := by
      calc accCount G c₀ iS - 2 = ∑ _Y ∈ S_oth, 1 := by simp [hS_card]
        _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
            by_contra h0; push Not at h0
            exact hy_immov ⟨(Finset.mem_filter.mp hyX).2.symm ▸ hXacc, Y, (Finset.mem_erase.mp (Finset.mem_erase.mp hY).2).2,
              by rw [(Finset.mem_filter.mp hyX).2]; exact (Finset.mem_erase.mp hY).1,
              fun q hq hadj => by have := Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hadj, hq⟩⟩; omega⟩)
    have hNH_lb : 1 ≤ (N_in G ar.hs.Hcur y).card := by
      rcases hy_meets_H with ⟨q, hqH, hyq⟩; exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hyq, hqH⟩⟩
    have hr := accCount_add_inaccCount G c₀ iS; unfold degIn; omega
  -- 7. Assemble the triangle-stop eq. (11) inequality via `triangle_cost_sum_algebra`!
  refine ⟨hQ_eq, hpu_adj.1, hpu_adj.2, huB, hu'B, hc_X0, hu_soloX, hu'_soloX, hp_cardX, ?_⟩
  let prev_ins : Finset V := (ar.prev.map (·.p_ins)).toFinset
  have hmem_prev : ∀ p, p ∈ prev_ins ↔ ∃ rp ∈ ar.prev, rp.p_ins = p := fun p => by
    simp [prev_ins]
  exact triangle_cost_sum_algebra hc_X0 hvB (Finset.filter_subset _ _) (hb_eq ▸ hf) hconv hphi_sum
    (fun y hy ⟨p, hp, hadj⟩ => let ⟨rp, hrp, hEq⟩ := (hmem_prev p).mp hp; hzero_prev rp hrp y hy (hEq ▸ hadj))
    hS_zero
    (fun y hy hno => hdeg_rel y hy (fun rp hrp => hno rp.p_ins ((hmem_prev _).mpr ⟨rp, hrp, rfl⟩)))

end TriangleSection

end KKOre
