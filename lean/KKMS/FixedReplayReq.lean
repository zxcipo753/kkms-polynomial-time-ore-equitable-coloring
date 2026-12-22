module

public import KKMS.FixedReplayPin

@[expose] public section

/-!
# Section 9.9 Requests & Lemma 9.10 (`lem:collision`) (`b = 2, a ≥ 4`)

Implements:
1. `budgettwo` (eq. (9.7)): `d_B(v) + (d_X(v) - 1) + ∑_H (d_H(v) - 1) ≤ 2` for every `v ∈ sv.B`,
   plus `degB_le_three_of_nonMov` and `bipartite_attach_isolated_edge`.
2. `ReqStep`, `ReqReport`, and `runRequest`: executes a single request from `(H, y)`
   (`H ∈ sv.env.Hs`, `y ∈ sv.D`, `d_H(y) = 1`), returning either a `PhaseExit` (`calls = 0`),
   a strictly better `SavedTwo` (`replayIndex` increases), or a complete `ReqReport` with all
   Section 9.9 invariants (including eq. (9.6) at bipartite stops and the odd-cycle state at odd stops).
3. **Lemma 9.10 (`lem:collision`)**:
   - `collision_disjoint`: distinct roots in one helper have disjoint continuing insertions,
     replaced pairs, and departures; continuing insertions miss `sv.C`.
   - `collision_nonadj_exit`: two nonadjacent roots sharing an endpoint `p` yield `PhaseExit` (`calls = 0`).
   - `collision_deg1_twoC`: two degree-1 sharing roots `y ∈ sv.Y, t ∈ sv.D` at `p` either exit,
     improve `replayIndex`, or satisfy `2 ≤ degIn G sv.C p` (odd-stop extra replaced-pair trial).
-/

namespace KKMS.FixedReplayReq

open SimpleGraph Finset FixedPhase LeafRouting AccessTree FixedOneInacc FixedBalance
  FixedChains FixedChainLoop FixedLocalEngine FixedLocalTest FixedHelpers FixedCounting
  FixedReplayCore FixedReplayPin

variable {n r s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Computable bipartiteness test on `U` via `TwoColorOrient.allComponentShores`. -/
def isBipartiteBool_req (U : Finset (Fin n)) : Bool :=
  (allComponentShores G U).isSome

lemma isBipartiteBool_req_iff (U : Finset (Fin n)) :
    isBipartiteBool_req G U = true ↔ IsBipartiteOn G U := by
  unfold isBipartiteBool_req allComponentShores
  obtain ⟨hprops, hdisj, hcov⟩ := componentsOf_spec G U
  have hmapM : ∀ (ls : List (Finset (Fin n))),
      (∀ C ∈ ls, C ⊆ U ∧ C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C) ∧
        (∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y)) →
      ((ls.mapM (fun C => bipartiteShores G C)).isSome = true ↔
        ∀ C ∈ ls, ∃ P Q : Finset (Fin n), Disjoint P Q ∧ P ∪ Q = C ∧ IsIndep G P ∧ IsIndep G Q) := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons C tl ih =>
      have hC := hls C List.mem_cons_self
      have hsp := bipartiteShores_spec G hC.2.2.2
      simp only [List.mapM_cons]
      cases hbc : bipartiteShores G C with
      | none =>
        rw [hbc] at hsp
        simp only [bind, Option.bind, Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hall; exact hsp (hall C List.mem_cons_self)
      | some ab =>
        rw [hbc] at hsp
        simp only [bind, pure, Option.bind]
        cases htlM : tl.mapM (fun C => bipartiteShores G C) with
        | none =>
          rw [htlM] at ih
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at ih ⊢
          intro hall; exact (ih (fun D hD => hls D (List.mem_cons_of_mem C hD))) (fun D hD => hall D (List.mem_cons_of_mem C hD))
        | some rest =>
          rw [htlM] at ih
          simp only [Option.isSome_some, true_iff] at ih ⊢
          intro D hD
          rcases List.mem_cons.mp hD with rfl | hDtl
          · exact ⟨ab.1, ab.2, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩
          · exact ih (fun E hE => hls E (List.mem_cons_of_mem C hE)) D hDtl
  rw [hmapM (componentsOf G U) hprops]
  constructor
  · intro hall
    have hexAll : ∀ (ls : List (Finset (Fin n))),
        (∀ C ∈ ls, C ⊆ U ∧ (∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C) ∧
          ∃ P Q : Finset (Fin n), Disjoint P Q ∧ P ∪ Q = C ∧ IsIndep G P ∧ IsIndep G Q) →
        ls.Pairwise Disjoint →
        ∃ P : Finset (Fin n), P ⊆ ls.foldr (· ∪ ·) ∅ ∧ IsIndep G P ∧ IsIndep G (ls.foldr (· ∪ ·) ∅ \ P) := by
      intro ls; induction ls with
      | nil =>
        intro _ _; exact ⟨∅, Subset.rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
      | cons C tl ih =>
        intro hls hpw
        obtain ⟨hCU, hCcl, PC, QC, hdisjPQ, hPQ, hPi, hQi⟩ := hls C List.mem_cons_self
        obtain ⟨Ptl, hPtlSub, hPtlI, hQtlI⟩ := ih (fun D hD => hls D (List.mem_cons_of_mem C hD)) (List.pairwise_cons.mp hpw).2
        have hDisjCTl : Disjoint C (tl.foldr (· ∪ ·) ∅) := by
          refine Finset.disjoint_left.mpr fun x hxC hxTl => ?_
          have hmem : ∀ (l : List (Finset (Fin n))), x ∈ l.foldr (· ∪ ·) ∅ → ∃ D ∈ l, x ∈ D := by
            intro l; induction l with
            | nil => intro h; exact (notMem_empty x h).elim
            | cons D t iht => intro h; rcases mem_union.mp h with h1 | h2; exact ⟨D, List.mem_cons_self, h1⟩; obtain ⟨E, hE, hxE⟩ := iht h2; exact ⟨E, List.mem_cons_of_mem _ hE, hxE⟩
          obtain ⟨D, hD, hxD⟩ := hmem tl hxTl
          exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hpw).1 D hD) hxC hxD
        have hNoEdge : ∀ x ∈ C, ∀ y ∈ tl.foldr (· ∪ ·) ∅, ¬ G.Adj x y := fun x hxC y hyTl hxy => by
          have hyU : y ∈ U := by
            have hsub : ∀ (l : List (Finset (Fin n))), (∀ D ∈ l, D ⊆ U) → l.foldr (· ∪ ·) ∅ ⊆ U := by
              intro l; induction l with
              | nil => intro _; exact empty_subset U
              | cons D t iht => intro hl; exact union_subset (hl D List.mem_cons_self) (iht fun E hE => hl E (List.mem_cons_of_mem _ hE))
            exact hsub tl (fun D hD => (hls D (List.mem_cons_of_mem C hD)).1) hyTl
          exact Finset.disjoint_left.mp hDisjCTl (hCcl x hxC y hyU hxy) hyTl
        have hPCsub : PC ⊆ C := hPQ ▸ subset_union_left
        have hQCsub : QC ⊆ C := hPQ ▸ subset_union_right
        have hSdiffEq : (C ∪ tl.foldr (· ∪ ·) ∅) \ (PC ∪ Ptl) = QC ∪ (tl.foldr (· ∪ ·) ∅ \ Ptl) := by
          ext x; simp only [mem_sdiff, mem_union]
          constructor
          · rintro ⟨hxC | hxTl, hxNot⟩
            · push Not at hxNot
              left; exact (mem_union.mp (hPQ.symm ▸ hxC)).resolve_left hxNot.1
            · push Not at hxNot
              right; exact ⟨hxTl, hxNot.2⟩
          · rintro (hxQ | ⟨hxTl, hxNotPtl⟩)
            · refine ⟨Or.inl (hQCsub hxQ), fun h => h.elim (Finset.disjoint_right.mp hdisjPQ hxQ)
                (fun hxPtl => Finset.disjoint_left.mp hDisjCTl (hQCsub hxQ) (hPtlSub hxPtl))⟩
            · refine ⟨Or.inr hxTl, fun h => h.elim
                (fun hxPC => Finset.disjoint_left.mp hDisjCTl (hPCsub hxPC) hxTl) hxNotPtl⟩
        refine ⟨PC ∪ Ptl, union_subset_union hPCsub hPtlSub, ?_, ?_⟩
        · intro x hx y hy hxy
          rcases mem_union.mp hx with hx1 | hx2 <;> rcases mem_union.mp hy with hy1 | hy2
          · exact hPi x hx1 y hy1 hxy
          · exact hNoEdge x (hPCsub hx1) y (hPtlSub hy2) hxy
          · exact hNoEdge y (hPCsub hy1) x (hPtlSub hx2) hxy.symm
          · exact hPtlI x hx2 y hy2 hxy
        · simp only [List.foldr_cons]; rw [hSdiffEq]; intro x hx y hy hxy
          rcases mem_union.mp hx with hx1 | hx2 <;> rcases mem_union.mp hy with hy1 | hy2
          · exact hQi x hx1 y hy1 hxy
          · exact hNoEdge x (hQCsub hx1) y (sdiff_subset hy2) hxy
          · exact hNoEdge y (hQCsub hy1) x (sdiff_subset hx2) hxy.symm
          · exact hQtlI x hx2 y hy2 hxy
    obtain ⟨P, hPsub, hPi, hQi⟩ := hexAll (componentsOf G U) (fun C hC =>
      ⟨(hprops C hC).1, (hprops C hC).2.2.1, hall C hC⟩) hdisj
    exact ⟨P, hcov ▸ hPsub, hPi, hcov ▸ hQi⟩
  · rintro ⟨P, _, hPi, hQi⟩ C hC
    have hCU : C ⊆ U := (hprops C hC).1
    refine ⟨P ∩ C, (U \ P) ∩ C, ?_, ?_,
      fun x hx y hy => hPi x (mem_inter.mp hx).1 y (mem_inter.mp hy).1,
      fun x hx y hy => hQi x (mem_inter.mp hx).1 y (mem_inter.mp hy).1⟩
    · exact Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (mem_inter.mp hx2).1).2 (mem_inter.mp hx1).1
    · ext x; simp only [mem_union, mem_inter, mem_sdiff]
      constructor
      · rintro (⟨_, hxC⟩ | ⟨_, hxC⟩) <;> exact hxC
      · intro hxC; by_cases hxP : x ∈ P; exact Or.inl ⟨hxP, hxC⟩; exact Or.inr ⟨⟨hCU hxC, hxP⟩, hxC⟩

/-! ### 1. Degree budget (eq. (9.7)), helper degree bound, and isolated-edge bipartite attachment -/

/-- **Eq. (9.7) (`eq:budgettwo`)**: every original side vertex `v ∈ sv.B` satisfies
`d_B(v) + (d_X(v) - 1) + ∑_{H ∈ Hs} (d_H(v) - 1) ≤ 2`. -/
theorem budgettwo {V : Finset (Fin n)} {A : Finset (Fin r)}
    (sv : SavedTwo G V A s) (hd : ∀ x ∈ V, degIn G V x ≤ r) {v : Fin n} (hv : v ∈ sv.B) :
    degIn G sv.B v + (degIn G sv.X0 v - 1) +
      ∑ H ∈ sv.env.Hs, (degIn G (colorClassOn sv.U0 sv.env.c H) v - 1) ≤ 2 := by
  have hHit : ∀ k ∈ A, 1 ≤ degIn G (colorClassOn sv.U0 sv.env.c k) v := fun k hk => by
    obtain ⟨u, hu, hvu⟩ := sv.env.st.contacts v hv k hk
    exact card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨hu, hvu⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑A) (fun k => nbrsIn G (colorClassOn sv.U0 sv.env.c k) v) := by
    intro k1 _ k2 _ hne
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    exact hne ((mem_filter.mp ((mem_nbrsIn G).mp hz1).1).2.symm.trans (mem_filter.mp ((mem_nbrsIn G).mp hz2).1).2)
  have hsubU : A.biUnion (fun k => nbrsIn G (colorClassOn sv.U0 sv.env.c k) v) ⊆ nbrsIn G sv.U0 v := by
    intro z hz; obtain ⟨k, _, hzk⟩ := mem_biUnion.mp hz
    exact (mem_nbrsIn G).mpr ⟨(mem_filter.mp ((mem_nbrsIn G).mp hzk).1).1, ((mem_nbrsIn G).mp hzk).2⟩
  have hsumAll : ∑ k ∈ A, degIn G (colorClassOn sv.U0 sv.env.c k) v ≤ degIn G sv.U0 v := by
    have h1 := card_le_card hsubU; rwa [card_biUnion hdisj] at h1
  have hExcessAll : ∑ k ∈ A, (degIn G (colorClassOn sv.U0 sv.env.c k) v - 1) + A.card =
      ∑ k ∈ A, degIn G (colorClassOn sv.U0 sv.env.c k) v := by
    have h1 : ∀ k ∈ A, (degIn G (colorClassOn sv.U0 sv.env.c k) v - 1) + 1 =
        degIn G (colorClassOn sv.U0 sv.env.c k) v := fun k hk => by have := hHit k hk; omega
    calc ∑ k ∈ A, (degIn G (colorClassOn sv.U0 sv.env.c k) v - 1) + A.card
        = ∑ k ∈ A, ((degIn G (colorClassOn sv.U0 sv.env.c k) v - 1) + 1) := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ = ∑ k ∈ A, degIn G (colorClassOn sv.U0 sv.env.c k) v := sum_congr rfl h1
  have hSubA : insert sv.env.X sv.env.Hs ⊆ A :=
    insert_subset (mem_of_mem_erase sv.env.hX) (fun H hH => mem_of_mem_erase (sv.env.hHs hH))
  have hSubLe : (degIn G sv.X0 v - 1) + ∑ H ∈ sv.env.Hs, (degIn G (colorClassOn sv.U0 sv.env.c H) v - 1) ≤
      ∑ k ∈ A, (degIn G (colorClassOn sv.U0 sv.env.c k) v - 1) := by
    have h1 := sum_le_sum_of_subset hSubA (f := fun k => degIn G (colorClassOn sv.U0 sv.env.c k) v - 1)
    rwa [sum_insert sv.env.hXnotHs] at h1
  have hsp : degIn G sv.U0 v + degIn G sv.B v = degIn G V v := degIn_sdiff G sv.env.st.sub v
  have hAb : A.card + 2 = r := sv.env.st.hAb
  have hleR : degIn G V v ≤ r := hd v (sv.env.st.sub hv)
  omega

/-- Every non-movable helper member `p ∈ H0 \ movable ... H` has at most `3` neighbors in `sv.B`. -/
lemma degB_le_three_of_nonMov {V : Finset (Fin n)} {A : Finset (Fin r)}
    (sv : SavedTwo G V A s) (hd : ∀ x ∈ V, degIn G V x ≤ r) {H : Fin r} (hH : H ∈ sv.env.Hs)
    {p : Fin n} (hpH : p ∈ colorClassOn sv.U0 sv.env.c H)
    (hpNotMov : p ∉ movable G sv.U0 sv.env.c A H) :
    degIn G sv.B p ≤ 3 := by
  have hHA : H ∈ A := mem_of_mem_erase (sv.env.hHs hH)
  have hpV : p ∈ V := sdiff_subset (mem_filter.mp hpH).1
  have hHit : ∀ k ∈ A.erase H, 1 ≤ degIn G (colorClassOn sv.U0 sv.env.c k) p := by
    intro k hk
    have hnot : ¬ (∃ k' ∈ A, k' ≠ H ∧ ∀ y ∈ colorClassOn sv.U0 sv.env.c k', ¬ G.Adj p y) :=
      fun h => hpNotMov (mem_filter.mpr ⟨hpH, h⟩)
    push Not at hnot
    obtain ⟨z, hz, hpz⟩ := hnot k (mem_of_mem_erase hk) (mem_erase.mp hk).1
    exact card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨hz, hpz⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(A.erase H)) (fun k => nbrsIn G (colorClassOn sv.U0 sv.env.c k) p) := by
    intro k1 _ k2 _ hne
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    exact hne ((mem_filter.mp ((mem_nbrsIn G).mp hz1).1).2.symm.trans (mem_filter.mp ((mem_nbrsIn G).mp hz2).1).2)
  have hsubU : (A.erase H).biUnion (fun k => nbrsIn G (colorClassOn sv.U0 sv.env.c k) p) ⊆ nbrsIn G sv.U0 p := by
    intro z hz; obtain ⟨k, _, hzk⟩ := mem_biUnion.mp hz
    exact (mem_nbrsIn G).mpr ⟨(mem_filter.mp ((mem_nbrsIn G).mp hzk).1).1, ((mem_nbrsIn G).mp hzk).2⟩
  have hge : (A.erase H).card ≤ degIn G sv.U0 p := by
    have h1 := card_le_card hsubU; rw [card_biUnion hdisj] at h1
    exact (show (A.erase H).card ≤ ∑ k ∈ A.erase H, degIn G (colorClassOn sv.U0 sv.env.c k) p by
      simpa using sum_le_sum hHit).trans h1
  have hAb : A.card + 2 = r := sv.env.st.hAb
  have hAer : (A.erase H).card + 1 = A.card := by rw [card_erase_of_mem hHA]; have := card_pos.mpr ⟨H, hHA⟩; omega
  have hsp : degIn G sv.U0 p + degIn G sv.B p = degIn G V p := degIn_sdiff G sv.env.st.sub p
  have hleR := hd p hpV
  omega

/-- Attaching `g ∉ O` to one end `b` of an isolated edge `{a, b}` in bipartite `O` (missing `a`)
and to at most one vertex of `O \ {a, b}` preserves bipartiteness! -/
theorem bipartite_attach_isolated_edge {O : Finset (Fin n)} {a b g : Fin n}
    (hbip : IsBipartiteOn G O) (haO : a ∈ O) (hbO : b ∈ O) (habNe : a ≠ b)
    (hIsoA : nbrsIn G O a = {b}) (hIsoB : nbrsIn G O b = {a})
    (_hgNotO : g ∉ O) (hgaNot : ¬ G.Adj g a) (hgRest : degIn G (O \ {a, b}) g ≤ 1) :
    IsBipartiteOn G (insert g O) := by
  by_cases hexZ : ∃ z ∈ O \ {a, b}, G.Adj g z
  · obtain ⟨z, hzR, hgz⟩ := hexZ
    have huniq : ∀ w ∈ O \ {a, b}, G.Adj g w → w = z := fun w hw hgw =>
      card_le_one.mp hgRest w ((mem_nbrsIn G).mpr ⟨hw, hgw⟩) z ((mem_nbrsIn G).mpr ⟨hzR, hgz⟩)
    obtain ⟨P, hPO, hPi, hQi⟩ := hbip
    have habAdj : G.Adj a b := ((mem_nbrsIn G).mp (hIsoA.symm ▸ mem_singleton_self b)).2
    have hza : z ≠ a := fun e => (mem_sdiff.mp hzR).2 (e ▸ mem_insert_self _ _)
    have hzb : z ≠ b := fun e => (mem_sdiff.mp hzR).2 (e ▸ mem_insert_of_mem (mem_singleton_self _))
    -- Rearrange `(a, b)` inside `(P, O \ P)` freely since `{a, b}` is isolated in `O`!
    have hSwap : ∀ (P1 : Finset (Fin n)), P1 ⊆ O → (P1 \ {a, b} = P \ {a, b}) →
        ((a ∈ P1 ∧ b ∉ P1) ∨ (a ∉ P1 ∧ b ∈ P1)) →
        (∀ x ∈ P1, ∀ y ∈ P1, ¬ G.Adj x y) ∧ (∀ x ∈ O \ P1, ∀ y ∈ O \ P1, ¬ G.Adj x y) := by
      intro P1 hP1O hEqR hOpp
      have hRestIff : ∀ x ∈ O \ {a, b}, x ∈ P1 ↔ x ∈ P := fun x hx => by
        have hxNot : x ∉ ({a, b} : Finset (Fin n)) := (mem_sdiff.mp hx).2
        have h1 : x ∈ P1 \ {a, b} ↔ x ∈ P \ {a, b} := by rw [hEqR]
        simpa [mem_sdiff, hxNot] using h1
      have hNoCross : ∀ x ∈ ({a, b} : Finset (Fin n)), ∀ y ∈ O \ {a, b}, ¬ G.Adj x y := by
        intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx2
        · exact (mem_sdiff.mp hy).2 ((mem_singleton.mp (hIsoA ▸ (mem_nbrsIn G).mpr ⟨sdiff_subset hy, hxy⟩)) ▸ mem_insert_of_mem (mem_singleton_self _))
        · obtain rfl := mem_singleton.mp hx2
          exact (mem_sdiff.mp hy).2 ((mem_singleton.mp (hIsoB ▸ (mem_nbrsIn G).mpr ⟨sdiff_subset hy, hxy⟩)) ▸ mem_insert_self _ _)
      refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
      · by_cases hxAB : x ∈ ({a, b} : Finset (Fin n)) <;> by_cases hyAB : y ∈ ({a, b} : Finset (Fin n))
        · rcases mem_insert.mp hxAB with rfl | hx2 <;> rcases mem_insert.mp hyAB with rfl | hy2
          · exact G.loopless.irrefl _ hxy
          · obtain rfl := mem_singleton.mp hy2; rcases hOpp with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 hy; exact h1 hx
          · obtain rfl := mem_singleton.mp hx2; rcases hOpp with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 hx; exact h1 hy
          · exact G.loopless.irrefl _ ((mem_singleton.mp hx2) ▸ (mem_singleton.mp hy2) ▸ hxy)
        · exact hNoCross x hxAB y (mem_sdiff.mpr ⟨hP1O hy, hyAB⟩) hxy
        · exact hNoCross y hyAB x (mem_sdiff.mpr ⟨hP1O hx, hxAB⟩) hxy.symm
        · exact hPi x ((hRestIff x (mem_sdiff.mpr ⟨hP1O hx, hxAB⟩)).mp hx)
            y ((hRestIff y (mem_sdiff.mpr ⟨hP1O hy, hyAB⟩)).mp hy) hxy
      · obtain ⟨hxO, hxNot⟩ := mem_sdiff.mp hx; obtain ⟨hyO, hyNot⟩ := mem_sdiff.mp hy
        by_cases hxAB : x ∈ ({a, b} : Finset (Fin n)) <;> by_cases hyAB : y ∈ ({a, b} : Finset (Fin n))
        · rcases mem_insert.mp hxAB with rfl | hx2 <;> rcases mem_insert.mp hyAB with rfl | hy2
          · exact G.loopless.irrefl _ hxy
          · obtain rfl := mem_singleton.mp hy2; rcases hOpp with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxNot h1; exact hyNot h2
          · obtain rfl := mem_singleton.mp hx2; rcases hOpp with ⟨h1, _⟩ | ⟨_, h2⟩; exact hyNot h1; exact hxNot h2
          · exact G.loopless.irrefl _ ((mem_singleton.mp hx2) ▸ (mem_singleton.mp hy2) ▸ hxy)
        · exact hNoCross x hxAB y (mem_sdiff.mpr ⟨hyO, hyAB⟩) hxy
        · exact hNoCross y hyAB x (mem_sdiff.mpr ⟨hxO, hxAB⟩) hxy.symm
        · exact hQi x (mem_sdiff.mpr ⟨hxO, fun h => hxNot ((hRestIff x (mem_sdiff.mpr ⟨hxO, hxAB⟩)).mpr h)⟩)
            y (mem_sdiff.mpr ⟨hyO, fun h => hyNot ((hRestIff y (mem_sdiff.mpr ⟨hyO, hyAB⟩)).mpr h)⟩) hxy
    by_cases hzP : z ∈ P
    · -- Put `b ∈ P1, a ∉ P1`, and put `g ∉ P1`!
      set P1 := insert b (P \ {a, b})
      have hP1O : P1 ⊆ O := insert_subset hbO (Subset.trans sdiff_subset hPO)
      have hEqR : P1 \ {a, b} = P \ {a, b} := by ext x; simp only [P1, mem_sdiff, mem_insert, mem_singleton]; tauto
      have hOpp : (a ∈ P1 ∧ b ∉ P1) ∨ (a ∉ P1 ∧ b ∈ P1) := Or.inr ⟨by simp [P1, habNe], mem_insert_self b _⟩
      obtain ⟨hP1i, hQ1i⟩ := hSwap P1 hP1O hEqR hOpp
      refine ⟨P1, Subset.trans hP1O (subset_insert g O), hP1i, fun x hx y hy hxy => ?_⟩
      obtain ⟨hxI, hxNot⟩ := mem_sdiff.mp hx; obtain ⟨hyI, hyNot⟩ := mem_sdiff.mp hy
      rcases mem_insert.mp hxI with hxg | hxO <;> rcases mem_insert.mp hyI with hyg | hyO
      · exact G.loopless.irrefl _ (hxg ▸ hyg ▸ hxy)
      · rw [hxg] at hxy
        by_cases hyAB : y ∈ ({a, b} : Finset (Fin n))
        · rcases mem_insert.mp hyAB with rfl | hy2
          · exact hgaNot hxy
          · exact hyNot ((mem_singleton.mp hy2) ▸ mem_insert_self b _)
        · have hyz := huniq y (mem_sdiff.mpr ⟨hyO, hyAB⟩) hxy
          exact hyNot (hyz ▸ mem_insert_of_mem (mem_sdiff.mpr ⟨hzP, (mem_sdiff.mp hzR).2⟩))
      · rw [hyg] at hxy
        by_cases hxAB : x ∈ ({a, b} : Finset (Fin n))
        · rcases mem_insert.mp hxAB with rfl | hx2
          · exact hgaNot hxy.symm
          · exact hxNot ((mem_singleton.mp hx2) ▸ mem_insert_self b _)
        · have hxz := huniq x (mem_sdiff.mpr ⟨hxO, hxAB⟩) hxy.symm
          exact hxNot (hxz ▸ mem_insert_of_mem (mem_sdiff.mpr ⟨hzP, (mem_sdiff.mp hzR).2⟩))
      · exact hQ1i x (mem_sdiff.mpr ⟨hxO, hxNot⟩) y (mem_sdiff.mpr ⟨hyO, hyNot⟩) hxy
    · -- `z ∉ P`: put `a ∈ P1, b ∉ P1`, and put `g ∈ insert g P1`!
      set P1 := insert a (P \ {a, b})
      have hP1O : P1 ⊆ O := insert_subset haO (Subset.trans sdiff_subset hPO)
      have hEqR : P1 \ {a, b} = P \ {a, b} := by ext x; simp only [P1, mem_sdiff, mem_insert, mem_singleton]; tauto
      have hOpp : (a ∈ P1 ∧ b ∉ P1) ∨ (a ∉ P1 ∧ b ∈ P1) := Or.inl ⟨mem_insert_self a _, by simp [P1, habNe.symm]⟩
      obtain ⟨hP1i, hQ1i⟩ := hSwap P1 hP1O hEqR hOpp
      refine ⟨insert g P1, insert_subset_insert g hP1O, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
      · rcases mem_insert.mp hx with hxg | hx1 <;> rcases mem_insert.mp hy with hyg | hy1
        · exact G.loopless.irrefl _ (hxg ▸ hyg ▸ hxy)
        · rw [hxg] at hxy
          rcases mem_insert.mp hy1 with rfl | hyR
          · exact hgaNot hxy
          · have hyz := huniq y (mem_sdiff.mpr ⟨hPO (mem_sdiff.mp hyR).1, (mem_sdiff.mp hyR).2⟩) hxy
            exact hzP (hyz ▸ (mem_sdiff.mp hyR).1)
        · rw [hyg] at hxy
          rcases mem_insert.mp hx1 with rfl | hxR
          · exact hgaNot hxy.symm
          · have hxz := huniq x (mem_sdiff.mpr ⟨hPO (mem_sdiff.mp hxR).1, (mem_sdiff.mp hxR).2⟩) hxy.symm
            exact hzP (hxz ▸ (mem_sdiff.mp hxR).1)
        · exact hP1i x hx1 y hy1 hxy
      · obtain ⟨hxI, hxNot⟩ := mem_sdiff.mp hx; obtain ⟨hyI, hyNot⟩ := mem_sdiff.mp hy
        have hxO : x ∈ O := (mem_insert.mp hxI).resolve_left fun h => hxNot (h ▸ mem_insert_self g P1)
        have hyO : y ∈ O := (mem_insert.mp hyI).resolve_left fun h => hyNot (h ▸ mem_insert_self g P1)
        exact hQ1i x (mem_sdiff.mpr ⟨hxO, fun h => hxNot (mem_insert_of_mem h)⟩)
          y (mem_sdiff.mpr ⟨hyO, fun h => hyNot (mem_insert_of_mem h)⟩) hxy
  · push Not at hexZ
    have hdeg1 : degIn G O g ≤ 1 := by
      have hsub : nbrsIn G O g ⊆ {b} := fun w hw => by
        obtain ⟨hwO, hgw⟩ := (mem_nbrsIn G).mp hw
        by_cases hwAB : w ∈ ({a, b} : Finset (Fin n))
        · rcases mem_insert.mp hwAB with rfl | hw2
          · exact (hgaNot hgw).elim
          · exact hw2
        · exact (hexZ w (mem_sdiff.mpr ⟨hwO, hwAB⟩) hgw).elim
      have := card_le_card hsub; simpa [degIn] using this
    exact isBipartiteOn_insert_le_one G hbip hdeg1

/-! ### 1b. General bipartite replay allowing pendant or non-original-side-attached replacements -/

set_option maxHeartbeats 1200000 in
omit [DecidableRel G.Adj] in
/-- Generalization of `replayStepInd`: each replaced pair `it'` only needs ONE endpoint `a` whose
`D'0`-neighbors lie in `insert b S` for some `S ⊆ D'0` disjoint from `D0` and `schedVerts sched'`
(covering both pendant pairs `S = ∅` and Lemma 9.10's extra pair `gv` with `S = {p}`). -/
lemma replayStepInd_gen_fn_spec {M M1 : Finset (Fin n)} {G0 Gcur G'0 : SimpleGraph (Fin n)}
    [inst0 : DecidableRel G0.Adj] [inst'0 : DecidableRel G'0.Adj]
    {D0 Dcur D'0 C0 Ccur : Finset (Fin n)} {q0 : ℕ} {sched sched' : List (TwoItem n)}
    {Gbase : SimpleGraph (Fin n)} {Dbase Cbase : Finset (Fin n)} {recs0 : List (DelRec n)}
    (hch : TwoChain M G0 Gcur D0 Dcur C0 Ccur sched)
    (hlen : sched'.length = sched.length)
    (hst0 : TwoState G0 D0 C0 M q0) (hst'0 : TwoState G'0 D'0 C0 M1 q0)
    (hdel0 : DelChainValid ∅ ∅ 2 Gbase G'0 Dbase D'0 Cbase C0 recs0)
    (hAgree : ∀ x ∈ D0 ∩ D'0, ∀ y ∈ D0 ∩ D'0, G'0.Adj x y ↔ G0.Adj x y)
    (hCagree : ∀ x ∈ D'0, ∀ c ∈ C0, G'0.Adj x c ↔ G.Adj x c)
    (hCagree0 : ∀ x ∈ D0, ∀ c ∈ C0, G0.Adj x c ↔ G.Adj x c)
    (hRep : ∀ (i : ℕ) (hi : i < sched.length),
      let it := sched[i]
      let it' := sched'[i]'(by omega)
      it'.c = it.c ∧
      ((it' = it ∧ it.u1 ∈ D'0 ∧ it.u2 ∈ D'0) ∨
       (it'.u1 ∈ D'0 ∧ it'.u2 ∈ D'0 ∧ it'.u1 ≠ it'.u2 ∧ G'0.Adj it'.u1 it'.u2 ∧
        (∃ S : Finset (Fin n), S ⊆ D'0 ∧ Disjoint S D0 ∧ Disjoint S (schedVerts sched') ∧
          (nbrsIn G'0 D'0 it'.u1 ⊆ insert it'.u2 S ∨ nbrsIn G'0 D'0 it'.u2 ⊆ insert it'.u1 S)) ∧
        (∀ c' ∈ C0, G.Adj it'.u1 c' ↔ c' = it.c) ∧ (∀ c' ∈ C0, G.Adj it'.u2 c' ↔ c' = it.c) ∧
        (nbrsIn G0 D0 it.u1 ⊆ {it.u2} ∨ nbrsIn G0 D0 it.u2 ⊆ {it.u1}) ∧
        (∀ j (hj : j < sched'.length), j ≠ i →
          it'.u1 ≠ sched'[j].u1 ∧ it'.u1 ≠ sched'[j].u2 ∧ it'.u2 ≠ sched'[j].u1 ∧ it'.u2 ≠ sched'[j].u2)))) :
    match replayStepInd_fn M1 G'0 D'0 C0 q0 sched' recs0 with
    | .markSolo G'mid instMid D'mid C'mid v m qMid recs =>
      ∃ pref : List (TwoItem n),
        TwoChain M1 G'0 G'mid D'0 D'mid C0 C'mid pref ∧
        DelChainValid ∅ ∅ 2 Gbase G'mid Dbase D'mid Cbase C'mid recs ∧
        recs.length = recs0.length + pref.length ∧
        qMid + pref.length = q0 ∧ @TwoState n G'mid instMid D'mid C'mid M1 qMid ∧
        v ∈ D'mid ∧ m ∈ M1 ∧ G'mid.Adj v m ∧ ∀ c' ∈ C'mid.erase m, ¬ G'mid.Adj v c'
    | .done G'fin instFin D'fin qFin recs =>
      TwoChain M1 G'0 G'fin D'0 D'fin C0 Ccur sched' ∧
      DelChainValid ∅ ∅ 2 Gbase G'fin Dbase D'fin Cbase Ccur recs ∧
      recs.length = recs0.length + sched'.length ∧
      qFin + sched'.length = q0 ∧ @TwoState n G'fin instFin D'fin Ccur M1 qFin ∧
      D'fin = D'0 \ schedVerts sched' ∧
      (∀ x ∈ Dcur ∩ D'fin, ∀ y ∈ Dcur ∩ D'fin, G'fin.Adj x y ↔ Gcur.Adj x y) := by
  induction hch generalizing G'0 D'0 q0 sched' inst0 inst'0 recs0 with
  | nil G0 D0 C0 =>
    cases sched' with
    | nil =>
      dsimp only [replayStepInd_fn]
      exact ⟨TwoChain.nil G'0 D'0 C0, hdel0, by simp, by simp, hst'0, by simp [schedVerts], hAgree⟩
    | cons _ _ => simp at hlen
  | @cons G0 G1 G2 D0 D2 C0 C2 it tl hu1 hu2 hne hc h12 h1c h2c hs1 hs2 hGsp htl ih =>
    cases sched' with
    | nil => simp at hlen
    | cons it' tl' =>
      have hlenTl : tl'.length = tl.length := by simpa using hlen
      have h0 := hRep 0 (by simp)
      dsimp only [List.getElem_cons_zero] at h0
      obtain ⟨hcEq, hCase0⟩ := h0
      have hcC0 : it.c ∈ C0 := (mem_sdiff.mp hc).1
      have hStepFacts : it'.u1 ∈ D'0 ∧ it'.u2 ∈ D'0 ∧ it'.u1 ≠ it'.u2 ∧ G'0.Adj it'.u1 it'.u2 ∧
          G'0.Adj it'.u1 it.c ∧ G'0.Adj it'.u2 it.c ∧
          (∀ c' ∈ C0.erase it.c, ¬ G'0.Adj it'.u1 c') ∧ (∀ c' ∈ C0.erase it.c, ¬ G'0.Adj it'.u2 c') := by
        rcases hCase0 with ⟨hitEq, h1D', h2D'⟩ | ⟨h1D', h2D', hne', h12', _, hs1', hs2', _, _⟩
        · rw [hitEq]
          refine ⟨h1D', h2D', hne, (hAgree _ (mem_inter.mpr ⟨hu1, h1D'⟩) _ (mem_inter.mpr ⟨hu2, h2D'⟩)).mpr h12,
            (hCagree _ h1D' _ hcC0).mpr ((hCagree0 _ hu1 _ hcC0).mp h1c),
            (hCagree _ h2D' _ hcC0).mpr ((hCagree0 _ hu2 _ hcC0).mp h2c),
            fun c' hc' hadj => hs1 c' hc' ((hCagree0 _ hu1 _ (mem_of_mem_erase hc')).mpr ((hCagree _ h1D' _ (mem_of_mem_erase hc')).mp hadj)),
            fun c' hc' hadj => hs2 c' hc' ((hCagree0 _ hu2 _ (mem_of_mem_erase hc')).mpr ((hCagree _ h2D' _ (mem_of_mem_erase hc')).mp hadj))⟩
        · refine ⟨h1D', h2D', hne', h12',
            (hCagree _ h1D' _ hcC0).mpr ((hs1' it.c hcC0).mpr rfl),
            (hCagree _ h2D' _ hcC0).mpr ((hs2' it.c hcC0).mpr rfl),
            fun c' hc' hadj => (mem_erase.mp hc').1 ((hs1' c' (mem_of_mem_erase hc')).mp ((hCagree _ h1D' _ (mem_of_mem_erase hc')).mp hadj)),
            fun c' hc' hadj => (mem_erase.mp hc').1 ((hs2' c' (mem_of_mem_erase hc')).mp ((hCagree _ h2D' _ (mem_of_mem_erase hc')).mp hadj))⟩
      obtain ⟨h1D', h2D', hne', h12', h1c', h2c', hs1', hs2'⟩ := hStepFacts
      unfold replayStepInd_fn
      by_cases hcM1 : it'.c ∈ M1
      · rw [ite_eq_left hcM1]; dsimp only
        exact ⟨[], TwoChain.nil G'0 D'0 C0, hdel0, by simp, by simp, hst'0,
          h1D', hcM1, hcEq ▸ h1c', hcEq ▸ hs1'⟩
      · rw [ite_eq_right hcM1]
        have hqPos : 1 ≤ q0 := by have := card_pos.mpr ⟨it.c, hcC0⟩; have := hst0.hCcard; omega
        obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hqPos
        set D1 := D0 \ {it.u1, it.u2}
        set D'1 := D'0 \ {it'.u1, it'.u2}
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
        have hc'Mem : it'.c ∈ C0 \ M1 := mem_sdiff.mpr ⟨hcEq ▸ hcC0, hcM1⟩
        obtain ⟨hst'1, hRec'1, hOut'1, _⟩ := twoStep_spec G'0 hst'0 h1D' h2D' hne' hc'Mem h12'
          (hcEq ▸ h1c') (hcEq ▸ h2c') (hcEq ▸ hs1') (hcEq ▸ hs2')
        set G1 := splicePair G0 D1 it.u1 it.u2
        set G'1 := splicePair G'0 D'1 it'.u1 it'.u2
        have hd'1 : degIn G'0 D'1 it'.u1 ≤ 1 := by
          have hsp : degIn G'0 D'1 it'.u1 + degIn G'0 ({it'.u1, it'.u2} : Finset (Fin n)) it'.u1 = degIn G'0 D'0 it'.u1 :=
            degIn_sdiff G'0 (insert_subset h1D' (singleton_subset_iff.mpr h2D')) it'.u1
          have h1 : 1 ≤ degIn G'0 ({it'.u1, it'.u2} : Finset (Fin n)) it'.u1 :=
            card_pos.mpr ⟨it'.u2, (mem_nbrsIn G'0).mpr ⟨mem_insert_of_mem (mem_singleton_self _), h12'⟩⟩
          have h2 := hst'0.hDdeg it'.u1 h1D'; omega
        have hd'2 : degIn G'0 D'1 it'.u2 ≤ 1 := by
          have hsp : degIn G'0 D'1 it'.u2 + degIn G'0 ({it'.u1, it'.u2} : Finset (Fin n)) it'.u2 = degIn G'0 D'0 it'.u2 :=
            degIn_sdiff G'0 (insert_subset h1D' (singleton_subset_iff.mpr h2D')) it'.u2
          have h1 : 1 ≤ degIn G'0 ({it'.u1, it'.u2} : Finset (Fin n)) it'.u2 :=
            card_pos.mpr ⟨it'.u1, (mem_nbrsIn G'0).mpr ⟨mem_insert_self _ _, h12'.symm⟩⟩
          have h2 := hst'0.hDdeg it'.u2 h2D'; omega
        have hsp0 := (splicePair_spec G0 hd1 hd2).2
        have hsp' := (splicePair_spec G'0 hd'1 hd'2).2
        have hAgree1 : ∀ x ∈ D1 ∩ D'1, ∀ y ∈ D1 ∩ D'1, G'1.Adj x y ↔ G1.Adj x y := by
          intro x hx y hy
          obtain ⟨hx1, hx'1⟩ := mem_inter.mp hx; obtain ⟨hy1, hy'1⟩ := mem_inter.mp hy
          rcases hCase0 with ⟨hitEq, h1D'', h2D''⟩ | ⟨_, _, _, _, ⟨S, _, hSD0, _, hPen'⟩, _, _, hOldPen, _⟩
          · rw [hsp' x y, hsp0 x y, hitEq]
            have hxy := hAgree x (mem_inter.mpr ⟨sdiff_subset hx1, sdiff_subset hx'1⟩)
              y (mem_inter.mpr ⟨sdiff_subset hy1, sdiff_subset hy'1⟩)
            have h1x := hAgree it.u1 (mem_inter.mpr ⟨hu1, h1D''⟩) x (mem_inter.mpr ⟨sdiff_subset hx1, sdiff_subset hx'1⟩)
            have h2y := hAgree it.u2 (mem_inter.mpr ⟨hu2, h2D''⟩) y (mem_inter.mpr ⟨sdiff_subset hy1, sdiff_subset hy'1⟩)
            have h1y := hAgree it.u1 (mem_inter.mpr ⟨hu1, h1D''⟩) y (mem_inter.mpr ⟨sdiff_subset hy1, sdiff_subset hy'1⟩)
            have h2x := hAgree it.u2 (mem_inter.mpr ⟨hu2, h2D''⟩) x (mem_inter.mpr ⟨sdiff_subset hx1, sdiff_subset hx'1⟩)
            simp only [hxy, h1x, h2y, h1y, h2x, hx1, hy1, hx'1, hy'1, true_and]
          · have hG'1eq : G'1.Adj x y ↔ G'0.Adj x y := by
              rw [hsp' x y]; constructor
              · rintro (h | ⟨_, hx'D, hy'D, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
                · exact h
                · rcases hPen' with hp1 | hp2
                  · rcases mem_insert.mp (hp1 ((mem_nbrsIn G'0).mpr ⟨sdiff_subset hx'D, h1⟩)) with rfl | hxS
                    · exact ((mem_sdiff.mp hx'D).2 (mem_insert_of_mem (mem_singleton_self _))).elim
                    · exact (Finset.disjoint_left.mp hSD0 hxS (sdiff_subset hx1)).elim
                  · rcases mem_insert.mp (hp2 ((mem_nbrsIn G'0).mpr ⟨sdiff_subset hy'D, h2⟩)) with rfl | hyS
                    · exact ((mem_sdiff.mp hy'D).2 (mem_insert_self _ _)).elim
                    · exact (Finset.disjoint_left.mp hSD0 hyS (sdiff_subset hy1)).elim
                · rcases hPen' with hp1 | hp2
                  · rcases mem_insert.mp (hp1 ((mem_nbrsIn G'0).mpr ⟨sdiff_subset hy'D, h1⟩)) with rfl | hyS
                    · exact ((mem_sdiff.mp hy'D).2 (mem_insert_of_mem (mem_singleton_self _))).elim
                    · exact (Finset.disjoint_left.mp hSD0 hyS (sdiff_subset hy1)).elim
                  · rcases mem_insert.mp (hp2 ((mem_nbrsIn G'0).mpr ⟨sdiff_subset hx'D, h2⟩)) with rfl | hxS
                    · exact ((mem_sdiff.mp hx'D).2 (mem_insert_self _ _)).elim
                    · exact (Finset.disjoint_left.mp hSD0 hxS (sdiff_subset hx1)).elim
              · exact Or.inl
            have hG1eq : G1.Adj x y ↔ G0.Adj x y := by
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
            rw [hG'1eq, hG1eq]
            exact hAgree x (mem_inter.mpr ⟨sdiff_subset hx1, sdiff_subset hx'1⟩)
              y (mem_inter.mpr ⟨sdiff_subset hy1, sdiff_subset hy'1⟩)
        have hCagree1 : ∀ x ∈ D'1, ∀ c ∈ C1, G'1.Adj x c ↔ G.Adj x c := fun x hx c hc' =>
          (hOut'1 x c (Or.inr fun h => Finset.disjoint_left.mp hst'0.hDC (sdiff_subset h) (mem_of_mem_erase hc'))).trans
            (hCagree x (sdiff_subset hx) c (mem_of_mem_erase hc'))
        have hCagree01 : ∀ x ∈ D1, ∀ c ∈ C1, G1.Adj x c ↔ G.Adj x c := fun x hx c hc' =>
          (hOut1 x c (Or.inr fun h => Finset.disjoint_left.mp hst0.hDC (sdiff_subset h) (mem_of_mem_erase hc'))).trans
            (hCagree0 x (sdiff_subset hx) c (mem_of_mem_erase hc'))
        have hTlVertsD1 : schedVerts tl ⊆ D1 := (twoChain_verts_in_D0 htl).1
        have hRepTl : ∀ (i : ℕ) (hi : i < tl.length),
            let jt := tl[i]
            let jt' := tl'[i]'(by omega)
            jt'.c = jt.c ∧
            ((jt' = jt ∧ jt.u1 ∈ D'1 ∧ jt.u2 ∈ D'1) ∨
             (jt'.u1 ∈ D'1 ∧ jt'.u2 ∈ D'1 ∧ jt'.u1 ≠ jt'.u2 ∧ G'1.Adj jt'.u1 jt'.u2 ∧
              (∃ S : Finset (Fin n), S ⊆ D'1 ∧ Disjoint S D1 ∧ Disjoint S (schedVerts tl') ∧
                (nbrsIn G'1 D'1 jt'.u1 ⊆ insert jt'.u2 S ∨ nbrsIn G'1 D'1 jt'.u2 ⊆ insert jt'.u1 S)) ∧
              (∀ c' ∈ C1, G.Adj jt'.u1 c' ↔ c' = jt.c) ∧ (∀ c' ∈ C1, G.Adj jt'.u2 c' ↔ c' = jt.c) ∧
              (nbrsIn G1 D1 jt.u1 ⊆ {jt.u2} ∨ nbrsIn G1 D1 jt.u2 ⊆ {jt.u1}) ∧
              (∀ j (hj : j < tl'.length), j ≠ i →
                jt'.u1 ≠ tl'[j].u1 ∧ jt'.u1 ≠ tl'[j].u2 ∧ jt'.u2 ≠ tl'[j].u1 ∧ jt'.u2 ≠ tl'[j].u2))) := by
          intro i hi
          have hiS := hRep (i + 1) (by simp; omega)
          dsimp only [List.getElem_cons_succ] at hiS
          obtain ⟨hjcEq, hjCase⟩ := hiS
          set jt := tl[i]
          set jt' := tl'[i]'(by omega)
          have hjt1D1 : jt.u1 ∈ D1 := hTlVertsD1 (mem_schedVerts.mpr ⟨jt, List.getElem_mem hi, Or.inl rfl⟩)
          have hjt2D1 : jt.u2 ∈ D1 := hTlVertsD1 (mem_schedVerts.mpr ⟨jt, List.getElem_mem hi, Or.inr rfl⟩)
          refine ⟨hjcEq, ?_⟩
          rcases hjCase with ⟨hjEq, hj1D'0, hj2D'0⟩ | ⟨hj1D'0, hj2D'0, hjne', hj12', ⟨S, hSD'0, hSD0, hSsched, hjPen⟩, hjs1, hjs2, hjOld, hjDisj⟩
          · left
            have hNotT' : jt.u1 ∉ ({it'.u1, it'.u2} : Finset (Fin n)) ∧ jt.u2 ∉ ({it'.u1, it'.u2} : Finset (Fin n)) := by
              rcases hCase0 with ⟨hitEq, _, _⟩ | ⟨_, _, _, _, _, _, _, _, h0Disj⟩
              · rw [hitEq]; exact ⟨(mem_sdiff.mp hjt1D1).2, (mem_sdiff.mp hjt2D1).2⟩
              · have hd := h0Disj (i + 1) (by simp; omega) (by omega)
                dsimp only [List.getElem_cons_succ] at hd
                change it'.u1 ≠ jt'.u1 ∧ it'.u1 ≠ jt'.u2 ∧ it'.u2 ≠ jt'.u1 ∧ it'.u2 ≠ jt'.u2 at hd
                rw [hjEq] at hd
                simp only [mem_insert, mem_singleton]; push Not
                exact ⟨⟨hd.1.symm, hd.2.2.1.symm⟩, ⟨hd.2.1.symm, hd.2.2.2.symm⟩⟩
            exact ⟨hjEq, mem_sdiff.mpr ⟨hj1D'0, hNotT'.1⟩, mem_sdiff.mpr ⟨hj2D'0, hNotT'.2⟩⟩
          · right
            have hd0 := hjDisj 0 (by simp) (by omega)
            dsimp only [List.getElem_cons_zero] at hd0
            have hj1D'1 : jt'.u1 ∈ D'1 := mem_sdiff.mpr ⟨hj1D'0, by simp [hd0.1, hd0.2.1]⟩
            have hj2D'1 : jt'.u2 ∈ D'1 := mem_sdiff.mpr ⟨hj2D'0, by simp [hd0.2.2.1, hd0.2.2.2]⟩
            have hSD'1 : S ⊆ D'1 := fun z hz => mem_sdiff.mpr ⟨hSD'0 hz, fun h => by
              rcases mem_insert.mp h with rfl | h2
              · exact Finset.disjoint_left.mp hSsched hz (by simp [schedVerts])
              · exact Finset.disjoint_left.mp hSsched hz ((mem_singleton.mp h2) ▸ by simp [schedVerts])⟩
            have hSTl : Disjoint S (schedVerts tl') :=
              Disjoint.mono_right (fun z hz => by simp only [schedVerts, List.foldr_cons, mem_insert]; exact Or.inr (Or.inr hz)) hSsched
            have hPenKeep : ∀ a b, a ∈ D'1 → b ∈ D'1 → nbrsIn G'0 D'0 a ⊆ insert b S → nbrsIn G'1 D'1 a ⊆ insert b S := by
              intro a b haD'1 hbD'1 haSub z hz
              obtain ⟨hzD'1, haz⟩ := (mem_nbrsIn G'1).mp hz
              rcases (hsp' a z).mp haz with h0 | ⟨_, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
              · exact haSub ((mem_nbrsIn G'0).mpr ⟨sdiff_subset hzD'1, h0⟩)
              · rcases mem_insert.mp (haSub ((mem_nbrsIn G'0).mpr ⟨h1D', h1.symm⟩)) with hEq | hS
                · exact ((mem_sdiff.mp hbD'1).2 (hEq ▸ mem_insert_self _ _)).elim
                · exact (Finset.disjoint_left.mp hSsched hS (by simp [schedVerts])).elim
              · rcases mem_insert.mp (haSub ((mem_nbrsIn G'0).mpr ⟨h2D', h2.symm⟩)) with hEq | hS
                · exact ((mem_sdiff.mp hbD'1).2 (hEq ▸ mem_insert_of_mem (mem_singleton_self _))).elim
                · exact (Finset.disjoint_left.mp hSsched hS (by simp [schedVerts])).elim
            have hOldKeep : ∀ a b, a ∈ D1 → b ∈ D1 → nbrsIn G0 D0 a ⊆ {b} → nbrsIn G1 D1 a ⊆ {b} := by
              intro a b haD1 hbD1 haSub z hz
              obtain ⟨hzD1, haz⟩ := (mem_nbrsIn G1).mp hz
              rcases (hsp0 a z).mp haz with h0 | ⟨_, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
              · exact haSub ((mem_nbrsIn G0).mpr ⟨sdiff_subset hzD1, h0⟩)
              · have : it.u1 = b := mem_singleton.mp (haSub ((mem_nbrsIn G0).mpr ⟨hu1, h1.symm⟩))
                exact ((mem_sdiff.mp hbD1).2 (this ▸ mem_insert_self _ _)).elim
              · have : it.u2 = b := mem_singleton.mp (haSub ((mem_nbrsIn G0).mpr ⟨hu2, h2.symm⟩))
                exact ((mem_sdiff.mp hbD1).2 (this ▸ mem_insert_of_mem (mem_singleton_self _))).elim
            refine ⟨hj1D'1, hj2D'1, hjne', (hsp' jt'.u1 jt'.u2).mpr (Or.inl hj12'),
              ⟨S, hSD'1, Disjoint.mono_right sdiff_subset hSD0, hSTl,
                hjPen.elim (fun h => Or.inl (hPenKeep jt'.u1 jt'.u2 hj1D'1 hj2D'1 h))
                  (fun h => Or.inr (hPenKeep jt'.u2 jt'.u1 hj2D'1 hj1D'1 h))⟩,
              fun c' hc' => hjs1 c' (mem_of_mem_erase hc'),
              fun c' hc' => hjs2 c' (mem_of_mem_erase hc'),
              hjOld.elim (fun h => Or.inl (hOldKeep jt.u1 jt.u2 hjt1D1 hjt2D1 h))
                (fun h => Or.inr (hOldKeep jt.u2 jt.u1 hjt2D1 hjt1D1 h)),
              fun j hj hji => by have h := hjDisj (j + 1) (by simp; omega) (by omega); simpa using h⟩
        have hst'1C1 : TwoState G'1 D'1 C1 M1 q' := by
          change TwoState G'1 D'1 (C0.erase it.c) M1 q'; exact hcEq ▸ hst'1
        have hdel1 : DelChainValid ∅ ∅ 2 Gbase G'1 Dbase D'1 Cbase C1
            (⟨{it'.u1, it'.u2}, it'.c, G'0, G'1, D'0, C0, inst'0⟩ :: recs0) :=
          ⟨hRec'1, rfl, rfl, by rw [hcEq], hdel0⟩
        have hsub1 : q' + 1 - 1 = q' := by omega
        have hih := ih hlenTl hst1 hst'1C1 hdel1 hAgree1 hCagree1 hCagree01 hRepTl
        have hC1eq : C0.erase it'.c = C1 := by rw [hcEq]
        rw [hsub1, hC1eq]
        cases hres : replayStepInd_fn M1 G'1 D'1 C1 q' tl'
            (⟨{it'.u1, it'.u2}, it'.c, G'0, G'1, D'0, C0, inst'0⟩ :: recs0) with
        | markSolo G'mid instMid D'mid C'mid v m qMid recs =>
          rw [hres] at hih; dsimp only at hih ⊢
          obtain ⟨pref, hchMid, hdelMid, hlenMid, hqMid, hstMid, hvMid, hmM1, hvm, hvonly⟩ := hih
          refine ⟨it' :: pref,
            TwoChain.cons G'0 G'1 G'mid D'0 D'mid C0 C'mid it' pref h1D' h2D' hne' hc'Mem h12'
              (hcEq ▸ h1c') (hcEq ▸ h2c') (hcEq ▸ hs1') (hcEq ▸ hs2') hsp' (hcEq ▸ hchMid),
            hdelMid, by simp at hlenMid ⊢; omega, by simp; omega, hstMid, hvMid, hmM1, hvm, hvonly⟩
        | done G'fin instFin D'fin qFin recs =>
          rw [hres] at hih; dsimp only at hih ⊢
          obtain ⟨hchFin, hdelFin, hlenFin, hqFin, hstFin, hD'finEq, hAgreeFin⟩ := hih
          refine ⟨TwoChain.cons G'0 G'1 G'fin D'0 D'fin C0 C2 it' tl' h1D' h2D' hne' hc'Mem h12'
              (hcEq ▸ h1c') (hcEq ▸ h2c') (hcEq ▸ hs1') (hcEq ▸ hs2') hsp' (hcEq ▸ hchFin),
            hdelFin, by simp at hlenFin ⊢; omega, by simp; omega, hstFin, ?_, hAgreeFin⟩
          rw [hD'finEq]; ext x; simp only [D'1, schedVerts, List.foldr_cons, mem_sdiff, mem_insert, mem_singleton]; tauto

set_option maxHeartbeats 1800000 in
/-- Generalized `testBipartiteReplay` using `replayStepInd_gen` (handles pendant replacements
`S = ∅` as well as Lemma 9.10's extra pair `gv` with `S = {p}`). -/
theorem testBipartiteReplay_gen_fn_spec {V B1 : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {H : Fin r} {c1 : Fin n → Fin r} {sd : SavedTwoData n r}
    (sv : SavedTwo G V A s) (hval : sd.Valid G V A s) (hSync : SavedTwoSync G sv sd)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hH : H ∈ sv.env.Hs)
    (st1 : PhaseState G V A sv.env.S 2 s c1 B1) (hbip1 : IsBipartiteOn G B1)
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn (V \ B1) c1 k = colorClassOn (V \ sv.env.D) sv.env.c k)
    (hMovKeep : movable G (V \ sv.env.D) sv.env.c A H ⊆ colorClassOn (V \ B1) c1 H)
    (sched' : List (TwoItem n)) (hlen : sched'.length = sv.exh.sched.length)
    (hRep : ∀ (i : ℕ) (hi : i < sv.exh.sched.length),
      let it := sv.exh.sched[i]
      let it' := sched'[i]'(by omega)
      it'.c = it.c ∧
      ((it' = it ∧ it.u1 ∈ B1 ∧ it.u2 ∈ B1) ∨
       (it'.u1 ∈ B1 ∧ it'.u2 ∈ B1 ∧ it'.u1 ≠ it'.u2 ∧ G.Adj it'.u1 it'.u2 ∧
        (∃ S : Finset (Fin n), S ⊆ B1 ∧ Disjoint S sv.B ∧ Disjoint S (schedVerts sched') ∧
          (nbrsIn G B1 it'.u1 ⊆ insert it'.u2 S ∨ nbrsIn G B1 it'.u2 ⊆ insert it'.u1 S)) ∧
        (∀ c' ∈ sv.X0, G.Adj it'.u1 c' ↔ c' = it.c) ∧ (∀ c' ∈ sv.X0, G.Adj it'.u2 c' ↔ c' = it.c) ∧
        (nbrsIn G sv.B it.u1 ⊆ {it.u2} ∨ nbrsIn G sv.B it.u2 ⊆ {it.u1}) ∧
        (∀ j (hj : j < sched'.length), j ≠ i →
          it'.u1 ≠ sched'[j].u1 ∧ it'.u1 ≠ sched'[j].u2 ∧ it'.u2 ≠ sched'[j].u1 ∧ it'.u2 ≠ sched'[j].u2)))) :
    match testBipartiteReplay_fn G (s := s) V B1 A hB sd H c1 sched' with
    | .exit ex => ex.Valid G V A s
    | .improve sd' =>
      sd'.Valid G V A s ∧
      replayIndex n sd.m (sd.Y G).card < replayIndex n sd'.m (sd'.Y G).card
    | .none =>
      let D1 := B1 \ schedVerts sched'
      (∀ v ∈ D1, 1 ≤ degIn G sv.C v) ∧
      sv.Y.card ≤ (D1.filter fun v => 2 ≤ degIn G sv.C v).card := by
  have hEq := savedTwoSync_eq G hSync
  obtain ⟨hS, hc, hD, hX, hHs, _, hGcur, hDcur, hCcur, _, hSched⟩ := hSync
  have hStruct1 : (2 = 2 → IsBipartiteOn G B1) ∧ (3 ≤ 2 → IsClean G B1 2) :=
    ⟨fun _ => hbip1, fun h => by omega⟩
  have hupd := updateHelperEnv_fn_spec G (hB := hB) hval.1 hd (hHs ▸ hH) (hS ▸ st1) hStruct1
    (hD ▸ hc ▸ hOtherEq) (hD ▸ hc ▸ hMovKeep) (fun h => by omega)
  unfold testBipartiteReplay_fn
  cases hup : updateHelperEnv_fn G (s := s) V A hB sd.hs H c1 B1 (by omega) (fun h => by omega) with
  | inl exOt =>
    rcases exOt with ⟨ex, ot⟩
    rw [hup] at hupd; dsimp only; exact hupd.1
  | inr hs1 =>
    rw [hup] at hupd; dsimp only
    obtain ⟨hval1, hS1, hc1, hB1, hX1, _, _⟩ := hupd
    have hXmem : sd.hs.X ∈ A.erase sd.hs.S := hS ▸ hX ▸ sv.env.hX
    have hXneH : sd.hs.X ≠ H := fun e => sv.env.hXnotHs (hX ▸ e ▸ hH)
    have hXeq : colorClassOn (V \ B1) c1 sd.hs.X = sd.X0 V := by
      rw [← hX, ← hEq.2.2.1]; exact hOtherEq sv.env.X (mem_erase.mpr ⟨fun e => sv.env.hXnotHs (e ▸ hH), mem_of_mem_erase sv.env.hX⟩)
    set M1 := movable G (V \ B1) c1 A sd.hs.X
    have hSt0 : TwoState G sd.B (sd.X0 V) (sd.M G V A) s := by
      have := twoState_of_phase G sv.env.st hd sv.env.hX (sv.env.hStruct.1 rfl)
      rwa [hD, hc, hX] at this
    have hSt1 : TwoState G B1 (colorClassOn (V \ B1) c1 sd.hs.X) M1 s :=
      twoState_of_phase G (hS ▸ st1) hd hXmem hbip1
    obtain ⟨htX1, hXleaf1⟩ := hval1.2.2 hs1.X (mem_insert_self _ _)
    rw [hS1, hc1, hB1] at htX1
    rw [hS1] at hXleaf1
    have hXleaf1' : sd.hs.X ∉ internal A sd.hs.S (hs1.treeOf hs1.X) := hX1 ▸ hXleaf1
    have hAS : A ≠ {sd.hs.S} := fun e => by
      have h1 := mem_erase.mp hXmem; rw [e] at h1; exact h1.1 (mem_singleton.mp h1.2)
    obtain ⟨⟨exh0, hG0, hD0, hC0, _, hSc0⟩⟩ := hval.2
    have hch0 : TwoChain (sd.M G V A) G sd.exh.Gcur sd.B sd.D (sd.X0 V) sd.C sd.exh.sched := by
      have := exh0.hchain; rwa [hG0, hD0, hC0, hSc0] at this
    have hrepSp := replayStepInd_gen_fn_spec G (Gbase := G) (Dbase := B1) (Cbase := colorClassOn (V \ B1) c1 sd.hs.X)
      (recs0 := []) (hXeq.symm ▸ hch0) (hSched ▸ hlen) (hXeq.symm ▸ hSt0) hSt1 ⟨rfl, rfl, rfl⟩
      (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      (by
        intro i hi
        have hi' : i < sv.exh.sched.length := hSched.symm ▸ hi
        simpa [hSched, hEq.1, hEq.2.2.1, hXeq] using hRep i hi')
    cases hrep : replayStepInd_fn M1 G B1 (colorClassOn (V \ B1) c1 sd.hs.X) s sched' [] with
    | markSolo G'mid instMid D'mid C'mid v m qMid recs =>
      rw [hrep] at hrepSp; dsimp only
      let : DecidableRel G'mid.Adj := instMid
      obtain ⟨pref, _, hdelMid, hlenMid, hqMid, hstMid, hvMid, hmM1, _, hvonly⟩ := hrepSp
      have hDerc : (D'mid.erase v).card = 2 * qMid := by rw [card_erase_of_mem hvMid, hstMid.hDcard]; omega
      have hg : IsEqualOn G'mid (D'mid.erase v) 2 (balanceTwo G'mid (D'mid.erase v) qMid) :=
        balanceTwo_spec G'mid hDerc (isBipartiteOn_subset G'mid (erase_subset _ _) hstMid.hBip)
          (fun x hx => (degIn_mono G'mid (erase_subset _ _) x).trans (hstMid.hDdeg x (mem_of_mem_erase hx)))
      have hMif : (if A = {sd.hs.S} then ∅ else M1) = M1 := ite_eq_right hAS
      have hfullX := (hS ▸ st1).full sd.hs.X hXmem
      exact localExit_markSolo_fn_spec G (hB := hB) (hS ▸ st1) (Or.inr ⟨hXmem, htX1, hXleaf1'⟩)
        hdelMid (by simp at hlenMid; omega) hstMid.hDcard
        (by simp at hlenMid; rw [hstMid.hCcard, hfullX]; omega)
        (by rw [hMif]; exact hstMid.hMC) hvMid (by rw [hMif]; exact hmM1) hvonly hstMid.hCind hg
    | done G'fin instFin D'fin qFin recs =>
      rw [hrep] at hrepSp; dsimp only
      let : DecidableRel G'fin.Adj := instFin
      obtain ⟨hchFin, hdelFin, hlenFin, hqFin, _, hD'finEq, _⟩ := hrepSp
      have hexhSp := exhaustTwoFrom_fn_spec G (hB := hB) (hS ▸ st1) hXmem htX1 hXleaf1' hbip1 hd
        hchFin hdelFin (by simpa using hlenFin) hqFin
      cases hexh : exhaustTwoFrom_fn G V B1 A hB sd.hs.S sd.hs.X (hs1.treeOf hs1.X) c1 qFin G'fin D'fin sd.C sched' recs with
      | inl ex => rw [hexh] at hexhSp; exact hexhSp
      | inr exh1 =>
        rw [hexh] at hexhSp; dsimp only at hexhSp ⊢
        obtain ⟨hexh1Val, hlenGe, hEqSame⟩ := hexhSp
        set sd1 : SavedTwoData n r := ⟨hs1, exh1⟩
        have hsd1Val : sd1.Valid G V A s := ⟨hval1, by rwa [hB1, hc1, hX1]⟩
        have hm1LeN : sd1.m ≤ n := by
          obtain ⟨⟨e1, _, _, _, _, hsc1⟩⟩ := hexh1Val
          have h1 : sd1.m ≤ s := by change exh1.sched.length ≤ s; rw [← hsc1]; have := e1.hq; omega
          have h2 : s ≤ n := by
            have := (hS ▸ st1).full sd.hs.X hXmem
            have := card_le_univ (colorClassOn (V \ B1) c1 sd.hs.X); simp at this; omega
          omega
        have hYleN : (sd.Y G).card ≤ n := by simpa using card_le_univ (sd.Y G)
        by_cases hImp : sd.m < sd1.m ∨ (sd.m = sd1.m ∧ (sd1.Y G).card < (sd.Y G).card)
        · rw [ite_eq_left hImp]; dsimp only
          exact ⟨hsd1Val, (replay_progress hm1LeN hYleN hImp).1⟩
        · rw [ite_eq_right hImp]; dsimp only
          have hmsEq : exh1.sched.length = sched'.length := by
            unfold SavedTwoData.m at hImp; dsimp only [sd1] at hImp; rw [← hSched] at hImp; omega
          obtain ⟨hD1eq, hC1eq⟩ := hEqSame hmsEq
          have hD1eq' : exh1.Dcur = B1 \ schedVerts sched' := hD1eq.trans hD'finEq
          have hY1eq : sd1.Y G = (B1 \ schedVerts sched').filter (fun v => 2 ≤ degIn G sv.C v) := by
            unfold SavedTwoData.Y SavedTwoData.D SavedTwoData.C; dsimp only [sd1]; rw [hD1eq', hC1eq, ← hEq.2.2.2.2.2.1]
          obtain ⟨⟨e1, _, hD1e, hC1e, _, _⟩⟩ := hexh1Val
          refine ⟨fun v hv => ?_, ?_⟩
          · obtain ⟨c', hc', hvc'⟩ := e1.hAllHit v (hD1e.symm ▸ hD1eq'.symm ▸ hv)
            exact card_pos.mpr ⟨c', (mem_nbrsIn G).mpr ⟨hEq.2.2.2.2.2.1.symm ▸ hC1eq ▸ hC1e ▸ hc', hvc'⟩⟩
          · have h1 : sd.m = sd1.m := by
              change sd.exh.sched.length = exh1.sched.length; rw [← hSched]; omega
            rw [← hY1eq, hEq.2.2.2.2.2.2.2.1]
            by_contra hlt; exact hImp (Or.inr ⟨h1, Nat.lt_of_not_ge hlt⟩)

/-! ### 2. Request Steps, Invariants, and Execution (`runRequest`) -/

/-- One continuation step in a Section 9.9 request at helper `H`: replaces `sv.exh.sched[idx]`
(whose endpoints are `{u, v}` and center is `c ∉ sv.C`) by the isolated edge `(p, v)` with
`u` departing into `H` and `p` entering from `H`. -/
structure ReqStep (n : ℕ) where
  idx : ℕ
  p : Fin n
  u : Fin n
  v : Fin n
  c : Fin n
  deriving DecidableEq

/-- Continuing insertions `p` of a request step list. -/
def contIns (steps : List (ReqStep n)) : Finset (Fin n) :=
  (steps.map ReqStep.p).toFinset

/-- All departures of a request (`y` together with `st.u` for each step `st`). -/
def deps (y : Fin n) (steps : List (ReqStep n)) : Finset (Fin n) :=
  insert y (steps.map ReqStep.u).toFinset

/-- Final departure of a request (`y` if `steps = []`, else `stLast.u`). -/
def lastDep (y : Fin n) (steps : List (ReqStep n)) : Fin n :=
  match steps.getLast? with
  | none => y
  | some st => st.u

/-- Replaced schedule indices of a request. -/
def repIdxs (steps : List (ReqStep n)) : Finset ℕ :=
  (steps.map ReqStep.idx).toFinset

/-- Retained partners `st.v` of a request. -/
def retParts (steps : List (ReqStep n)) : Finset (Fin n) :=
  (steps.map ReqStep.v).toFinset

/-- The `j`-th incoming departure (`y` for `j = 0`, else `steps[j-1].u`). -/
def prevDepAt (y : Fin n) (steps : List (ReqStep n)) (j : ℕ) : Fin n :=
  match j with
  | 0 => y
  | k + 1 => if hk : k < steps.length then steps[k].u else y

/-- Apply a list of `ReqStep`s to a base schedule `sched0`. -/
def applySteps (sched0 : List (TwoItem n)) : List (ReqStep n) → List (TwoItem n)
  | [] => sched0
  | st :: tl => applySteps (sched0.set st.idx { u1 := st.p, u2 := st.v, c := st.c }) tl

lemma applySteps_length (sched0 : List (TwoItem n)) (steps : List (ReqStep n)) :
    (applySteps sched0 steps).length = sched0.length := by
  induction steps generalizing sched0 with
  | nil => rfl
  | cons st tl ih => simp [applySteps, ih]

lemma applySteps_append (sched0 : List (TwoItem n)) (s1 s2 : List (ReqStep n)) :
    applySteps sched0 (s1 ++ s2) = applySteps (applySteps sched0 s1) s2 := by
  induction s1 generalizing sched0 with
  | nil => rfl
  | cons st tl ih => simp [applySteps, ih]

lemma applySteps_getElem_of_notMem (sched0 : List (TwoItem n)) (steps : List (ReqStep n))
    (i : ℕ) (hi : i < sched0.length) (hnot : i ∉ repIdxs steps) :
    (applySteps sched0 steps)[i]'(by rw [applySteps_length]; exact hi) = sched0[i] := by
  induction steps generalizing sched0 with
  | nil => rfl
  | cons st tl ih =>
    have hne : i ≠ st.idx := fun e => hnot (List.mem_toFinset.mpr (by simp [e]))
    have hnotTl : i ∉ repIdxs tl := fun h => hnot (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))
    simp only [applySteps]
    rw [ih (sched0.set st.idx _) (by simp [hi]) hnotTl, List.getElem_set_ne hne.symm]

lemma applySteps_getElem_of_mem (sched0 : List (TwoItem n)) (steps : List (ReqStep n))
    (hNodup : (steps.map ReqStep.idx).Nodup)
    (j : ℕ) (hj : j < steps.length) (hi : steps[j].idx < sched0.length) :
    (applySteps sched0 steps)[steps[j].idx]'(by rw [applySteps_length]; exact hi) =
      { u1 := steps[j].p, u2 := steps[j].v, c := steps[j].c } := by
  induction steps generalizing sched0 j with
  | nil => simp at hj
  | cons st tl ih =>
    rw [List.map_cons, List.nodup_cons] at hNodup
    cases j with
    | zero =>
      dsimp only [List.getElem_cons_zero] at hi ⊢
      have hnotTl : st.idx ∉ repIdxs tl := fun h => hNodup.1 (List.mem_toFinset.mp h)
      simp only [applySteps]
      rw [applySteps_getElem_of_notMem (sched0.set st.idx _) tl st.idx (by simp [hi]) hnotTl,
        List.getElem_set_self]
    | succ k =>
      dsimp only [List.getElem_cons_succ] at hi ⊢
      simp only [applySteps]
      exact ih (sched0.set st.idx _) hNodup.2 k (by simpa using hj) (by simp [hi])

/-- Valid continuation step list for a request from `(H, y)` up to its current frontier `(w, pNext)`. -/
structure ValidReqSteps {V : Finset (Fin n)} {A : Finset (Fin r)}
    (sv : SavedTwo G V A s) (H : Fin r) (y : Fin n) (steps : List (ReqStep n)) : Prop where
  hH : H ∈ sv.env.Hs
  hyD : y ∈ sv.D
  hyH1 : degIn G (colorClassOn sv.U0 sv.env.c H) y = 1
  hIdxNodup : (steps.map ReqStep.idx).Nodup
  hPNodup : (steps.map ReqStep.p).Nodup
  hIdxLt : ∀ (j : ℕ) (hj : j < steps.length), steps[j].idx < sv.exh.sched.length
  hSteps : ∀ (j : ℕ) (hj : j < steps.length),
    let st := steps[j]
    let H0 := colorClassOn sv.U0 sv.env.c H
    st.idx < sv.exh.sched.length ∧
    st.p ∈ H0 \ movable G sv.U0 sv.env.c A H ∧
    st.c = (sv.exh.sched[st.idx]'(hIdxLt j hj)).c ∧
    st.c ∈ sv.X0 \ sv.C ∧
    (∀ x ∈ sv.X0, G.Adj st.p x ↔ x = st.c) ∧
    ({st.u, st.v} : Finset (Fin n)) = {(sv.exh.sched[st.idx]'(hIdxLt j hj)).u1, (sv.exh.sched[st.idx]'(hIdxLt j hj)).u2} ∧
    st.u ≠ st.v ∧
    G.Adj st.p st.u ∧ G.Adj st.p st.v ∧ G.Adj st.u st.v ∧
    G.Adj st.u st.c ∧ G.Adj st.v st.c ∧
    (∀ x ∈ sv.X0, G.Adj st.u x ↔ x = st.c) ∧
    (∀ x ∈ sv.X0, G.Adj st.v x ↔ x = st.c) ∧
    nbrsIn G sv.B st.u = {st.v} ∧
    nbrsIn G (sv.B.erase y) st.v = {st.u} ∧
    G.Adj (prevDepAt y steps j) st.p ∧
    nbrsIn G sv.B st.p = {prevDepAt y steps j, st.u, st.v} ∧
    (∀ k (hk : k < steps.length), j < k → st.u ≠ steps[k].u ∧ st.u ≠ steps[k].v ∧ st.v ≠ steps[k].u ∧ st.v ≠ steps[k].v) ∧
    (∀ (hjp : j + 1 < steps.length), nbrsIn G H0 st.u = {st.p, (steps[j + 1]'hjp).p} ∧ st.p ≠ (steps[j + 1]'hjp).p)

/-- Completed request report for `(H, y)` when no trial exited or improved `replayIndex`. -/
structure ReqReport {V : Finset (Fin n)} {A : Finset (Fin r)}
    (sv : SavedTwo G V A s) (H : Fin r) (y : Fin n) where
  steps : List (ReqStep n)
  pEnd : Fin n
  isOdd : Bool
  hValid : ValidReqSteps G sv H y steps
  hpEndH0 : pEnd ∈ colorClassOn sv.U0 sv.env.c H \ movable G sv.U0 sv.env.c A H
  hpEndUsable : pEnd ∈ usableClass sv.U0 sv.env.c sv.env.omitW H
  hpEndNotCont : pEnd ∉ contIns steps
  hpEndHitC : 1 ≤ degIn G sv.C pEnd
  hLastAdj : G.Adj (lastDep y steps) pEnd
  hLastNbrH : ∀ (j : ℕ) (hj : j < steps.length), j + 1 = steps.length →
    nbrsIn G (colorClassOn sv.U0 sv.env.c H) steps[j].u = {steps[j].p, pEnd} ∧ steps[j].p ≠ pEnd
  hFirstNbrH : steps = [] → nbrsIn G (colorClassOn sv.U0 sv.env.c H) y = {pEnd}
  hSideHitH1 : ∀ z ∈ (sv.B ∪ contIns steps) \ deps y steps,
    ∃ h ∈ (colorClassOn sv.U0 sv.env.c H ∪ deps y steps) \ insert pEnd (contIns steps), G.Adj z h
  hBipStop : isOdd = false → y ∈ sv.Y → 2 ≤ degIn G sv.C pEnd
  -- Odd-stop witness fields (active when `isOdd = true`)
  K : Finset (Fin n)
  c1 : Fin n → Fin r
  cEnd : Fin n
  hOddData : isOdd = true →
    let O := (sv.B ∪ contIns steps) \ deps y steps
    let B1 := insert pEnd O
    let sched' := applySteps sv.exh.sched steps
    pEnd ∉ O ∧
    PhaseState G V A sv.env.S 2 s c1 B1 ∧
    IsBipartiteOn G O ∧
    (∀ x ∈ B1, degIn G B1 x ≤ 2) ∧
    (∀ x ∈ B1, ∀ k ∈ A, 1 ≤ degIn G (colorClassOn (V \ B1) c1 k) x) ∧
    (∀ k ∈ A.erase H, colorClassOn (V \ B1) c1 k = colorClassOn sv.U0 sv.env.c k) ∧
    colorClassOn (V \ B1) c1 H = (colorClassOn sv.U0 sv.env.c H ∪ deps y steps) \ insert pEnd (contIns steps) ∧
    movable G sv.U0 sv.env.c A H ⊆ colorClassOn (V \ B1) c1 H ∧
    K ⊆ O ∧ K.Nonempty ∧ Even K.card ∧
    (∀ x ∈ K, ∀ y' ∈ O, G.Adj x y' → y' ∈ K) ∧
    (∀ x ∈ K, ∀ y' ∈ K, ReachIn G K x y') ∧
    (∀ x ∈ insert pEnd K, degIn G (insert pEnd K) x = 2 ∧ degIn G B1 x = 2) ∧
    (∀ x ∈ insert pEnd K, ∀ y' ∈ B1, G.Adj x y' → y' ∈ insert pEnd K) ∧
    cEnd ∈ sv.C ∧
    (∀ x ∈ sv.X0, G.Adj pEnd x ↔ x = cEnd) ∧
    (∀ c' ∈ sv.X0 \ sv.M, c' ≠ cEnd → degIn G B1 c' ≤ 3) ∧
    O \ schedVerts sched' = sv.D.erase y ∧
    IsPrescRep G G G sv.B O sv.X0 pEnd sv.exh.sched sched'

/-- Helper: every item in `sv.exh.sched` has its endpoints in `sv.B \ sv.D`, distinct across distinct indices,
and its center in `sv.X0 \ sv.C`! -/
lemma sched_items_disjoint_and_notC {V : Finset (Fin n)} {A : Finset (Fin r)}
    (sv : SavedTwo G V A s) (hd : ∀ x ∈ V, degIn G V x ≤ r) :
    (∀ i (hi : i < sv.exh.sched.length),
      let it := sv.exh.sched[i]
      it.u1 ∈ sv.B \ sv.D ∧ it.u2 ∈ sv.B \ sv.D ∧ it.u1 ≠ it.u2 ∧
      it.c ∈ sv.X0 \ sv.C ∧ it.c ∉ sv.M) ∧
    (∀ i (hi : i < sv.exh.sched.length) j (hj : j < sv.exh.sched.length), i ≠ j →
      let it := sv.exh.sched[i]; let jt := sv.exh.sched[j]
      it.u1 ≠ jt.u1 ∧ it.u1 ≠ jt.u2 ∧ it.u2 ≠ jt.u1 ∧ it.u2 ≠ jt.u2 ∧ it.c ≠ jt.c) := by
  have hSt0 : TwoState G sv.B sv.X0 sv.M s :=
    twoState_of_phase G sv.env.st hd sv.env.hX (sv.env.hStruct.1 rfl)
  -- Prove by induction on `TwoChain`!
  have hGen : ∀ {M' : Finset (Fin n)} {Ga Gb : SimpleGraph (Fin n)} {Da Db Ca Cb : Finset (Fin n)} {sc : List (TwoItem n)},
      TwoChain M' Ga Gb Da Db Ca Cb sc →
      (∀ i (hi : i < sc.length),
        sc[i].u1 ∈ Da \ Db ∧ sc[i].u2 ∈ Da \ Db ∧ sc[i].u1 ≠ sc[i].u2 ∧
        sc[i].c ∈ Ca \ Cb ∧ sc[i].c ∉ M') ∧
      (∀ i (hi : i < sc.length) j (hj : j < sc.length), i ≠ j →
        sc[i].u1 ≠ sc[j].u1 ∧ sc[i].u1 ≠ sc[j].u2 ∧ sc[i].u2 ≠ sc[j].u1 ∧ sc[i].u2 ≠ sc[j].u2 ∧ sc[i].c ≠ sc[j].c) := by
    intro M' Ga Gb Da Db Ca Cb sc hch
    induction hch with
    | nil => exact ⟨fun i hi => by simp at hi, fun i hi => by simp at hi⟩
    | @cons Ga G1 Gb Da Db Ca Cb it tl hu1 hu2 hne hc _ _ _ _ _ _ htl ih =>
      have hVerts := twoChain_verts_in_D0 htl
      have hCsub : ∀ {M'' : Finset (Fin n)} {G1' G2' : SimpleGraph (Fin n)} {D1' D2' C1' C2' : Finset (Fin n)} {tl' : List (TwoItem n)},
          TwoChain M'' G1' G2' D1' D2' C1' C2' tl' → C2' ⊆ C1' := by
        intro M'' G1' G2' D1' D2' C1' C2' tl' h'; induction h' with
        | nil => exact Subset.rfl
        | cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih' => exact Subset.trans ih' (erase_subset _ _)
      have hDbSub : Db ⊆ Da \ {it.u1, it.u2} := hVerts.2.symm ▸ sdiff_subset
      have hCbSub : Cb ⊆ Ca.erase it.c := hCsub htl
      refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
      · cases i with
        | zero =>
          dsimp only [List.getElem_cons_zero]
          exact ⟨mem_sdiff.mpr ⟨hu1, fun h => (mem_sdiff.mp (hDbSub h)).2 (mem_insert_self _ _)⟩,
            mem_sdiff.mpr ⟨hu2, fun h => (mem_sdiff.mp (hDbSub h)).2 (mem_insert_of_mem (mem_singleton_self _))⟩,
            hne, mem_sdiff.mpr ⟨(mem_sdiff.mp hc).1, fun h => (mem_erase.mp (hCbSub h)).1 rfl⟩, (mem_sdiff.mp hc).2⟩
        | succ k =>
          dsimp only [List.getElem_cons_succ]
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih.1 k (by simpa using hi)
          exact ⟨mem_sdiff.mpr ⟨sdiff_subset (mem_sdiff.mp h1).1, (mem_sdiff.mp h1).2⟩,
            mem_sdiff.mpr ⟨sdiff_subset (mem_sdiff.mp h2).1, (mem_sdiff.mp h2).2⟩, h3,
            mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp h4).1, (mem_sdiff.mp h4).2⟩, h5⟩
      · cases i with
        | zero =>
          cases j with
          | zero => exact (hij rfl).elim
          | succ k =>
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            obtain ⟨h1, h2, _, h4, _⟩ := ih.1 k (by simpa using hj)
            have h1Not := (mem_sdiff.mp (mem_sdiff.mp h1).1).2
            have h2Not := (mem_sdiff.mp (mem_sdiff.mp h2).1).2
            have hcNe := (mem_erase.mp (mem_sdiff.mp h4).1).1
            simp only [mem_insert, mem_singleton] at h1Not h2Not; push Not at h1Not h2Not
            exact ⟨h1Not.1.symm, h2Not.1.symm, h1Not.2.symm, h2Not.2.symm, hcNe.symm⟩
        | succ k =>
          cases j with
          | zero =>
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            obtain ⟨h1, h2, _, h4, _⟩ := ih.1 k (by simpa using hi)
            have h1Not := (mem_sdiff.mp (mem_sdiff.mp h1).1).2
            have h2Not := (mem_sdiff.mp (mem_sdiff.mp h2).1).2
            have hcNe := (mem_erase.mp (mem_sdiff.mp h4).1).1
            simp only [mem_insert, mem_singleton] at h1Not h2Not; push Not at h1Not h2Not
            exact ⟨h1Not.1, h1Not.2, h2Not.1, h2Not.2, hcNe⟩
          | succ l =>
            dsimp only [List.getElem_cons_succ]
            exact ih.2 k (by simpa using hi) l (by simpa using hj) (by omega)
  exact hGen sv.exh.hchain

/-- Pure-data mirror of `ReqReport` returned by computable `runRequest_fn`. -/
structure ReqReportData (n r : ℕ) : Type where
  steps : List (ReqStep n)
  pEnd : Fin n
  isOdd : Bool
  K : Finset (Fin n)
  c1 : Fin n → Fin r
  cEnd : Fin n

/-- Synchronization predicate between logical `ReqReport` and pure-data `ReqReportData`. -/
abbrev ReqReportSync {V : Finset (Fin n)} {A : Finset (Fin r)} {sv : SavedTwo G V A s}
    {H : Fin r} {y : Fin n} (rp : ReqReport G sv H y) (rd : ReqReportData n r) : Prop :=
  rp.steps = rd.steps ∧ rp.pEnd = rd.pEnd ∧ rp.isOdd = rd.isOdd ∧
  rp.K = rd.K ∧ rp.c1 = rd.c1 ∧ rp.cEnd = rd.cEnd

/-- Outcome of computable `runRequest_fn`. -/
inductive ReqOut (n r : ℕ) : Type where
  | exit (ex : PhaseExit n r)
  | improve (sd' : SavedTwoData n r)
  | report (rd : ReqReportData n r)

/-- Computable Section 9.9 request execution loop (`runRequest_loop_fn`). -/
def runRequest_loop_fn (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (H : Fin r) (y : Fin n) :
    ℕ → List (ReqStep n) → (Fin n → Fin r) → Fin n → ReqOut n r
  | 0, _, _, _ => .exit (.equal sd.hs.c)
  | fuel + 1, steps, cCur, pNext =>
    let O := (sd.B ∪ contIns steps) \ deps y steps
    let w := lastDep y steps
    let Bcur := insert w O
    let sched' := applySteps sd.exh.sched steps
    let bal : Unit → (Fin n → Fin 2) × Option FixedSchedule.CallTree :=
      fun _ => (balanceTwo G (Bcur.erase w) s, none)
    match soloExchange G V Bcur A hB sd.hs.S H (sd.hs.treeOf H) cCur w pNext bal with
    | some (ex, _) => .exit ex
    | none =>
      let B1 := insert pNext O
      let c1 := Function.update cCur w H
      if isBipartiteBool_req G B1 then
        match testBipartiteReplay_fn G (s := s) V B1 A hB sd H c1 sched' with
        | .exit ex => .exit ex
        | .improve sd' => .improve sd'
        | .none => .report ⟨steps, pNext, false, ∅, c1, pNext⟩
      else
        let K := oddCycleK_fn G O pNext
        let cEnd := match (nbrsIn G (sd.X0 V) pNext).sort (· ≤ ·) with
          | c :: _ => c
          | [] => pNext
        if cEnd ∈ sd.C then
          .report ⟨steps, pNext, true, K, c1, cEnd⟩
        else
          match pinScheduled_fn G s V O A hB sd H c1 pNext cEnd sched' with
          | some ex => .exit ex
          | none =>
            match (List.range sd.exh.sched.length).find? (fun i =>
                if hi : i < sd.exh.sched.length then decide (sd.exh.sched[i].c = cEnd) else false) with
            | none => .exit (.equal c1)
            | some idx =>
              if hidx : idx < sd.exh.sched.length then
                let it := sd.exh.sched[idx]
                let uv := if G.Adj y it.u1 then (it.u2, it.u1) else (it.u1, it.u2)
                let u := uv.1
                let v := uv.2
                let pNext' := match (nbrsIn G (colorClassOn (V \ B1) c1 H) u).sort (· ≤ ·) with
                  | z :: _ => z
                  | [] => pNext
                let stNew : ReqStep n := { idx := idx, p := pNext, u := u, v := v, c := cEnd }
                runRequest_loop_fn s V A hB sd H y fuel (steps ++ [stNew]) c1 pNext'
              else .exit (.equal c1)

/-- Computable Section 9.9 request execution (`runRequest_fn`). -/
def runRequest_fn (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (H : Fin r) (y : Fin n) : ReqOut n r :=
  let H0 := colorClassOn (sd.U0 V) sd.hs.c H
  let p0 := match (nbrsIn G H0 y).sort (· ≤ ·) with
    | p :: _ => p
    | [] => y
  runRequest_loop_fn G s V A hB sd H y (n + 1) [] sd.hs.c p0

set_option maxHeartbeats 3200000 in
theorem runRequest_fn_spec {V : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {sd : SavedTwoData n r}
    (sv : SavedTwo G V A s) (hval : sd.Valid G V A s) (hSync : SavedTwoSync G sv sd)
    (hd : ∀ x ∈ V, degIn G V x ≤ r)
    {H : Fin r} (hH : H ∈ sv.env.Hs) {y : Fin n} (hyD : y ∈ sv.D)
    (hyH1 : degIn G (colorClassOn sv.U0 sv.env.c H) y = 1) :
    match runRequest_fn G s V A hB sd H y with
    | .exit ex => ex.Valid G V A s
    | .improve sd' =>
      sd'.Valid G V A s ∧
      replayIndex n sd.m (sd.Y G).card < replayIndex n sd'.m (sd'.Y G).card
    | .report rd => Nonempty { rp : ReqReport G sv H y // ReqReportSync G rp rd } := by
  have hEq := savedTwoSync_eq G hSync
  have ⟨hS, hc, hD, hX, hHs, _, _, _, _, _, hSched⟩ := hSync
  set H0 := colorClassOn sv.U0 sv.env.c H
  have hHA : H ∈ A := mem_of_mem_erase (sv.env.hHs hH)
  have hHneS : H ≠ sv.env.S := (mem_erase.mp (sv.env.hHs hH)).1
  have hXneH : sv.env.X ≠ H := fun e => sv.env.hXnotHs (e ▸ hH)
  have hXA : sv.env.X ∈ A := mem_of_mem_erase sv.env.hX
  have hyB : y ∈ sv.B := sv.exh.hDsub hyD
  have hSchedProps := sched_items_disjoint_and_notC G sv hd
  have hSt0 : TwoState G sv.B sv.X0 sv.M s :=
    twoState_of_phase G sv.env.st hd sv.env.hX (sv.env.hStruct.1 rfl)
  set tH := sd.hs.treeOf H
  obtain ⟨htH, hHleaf⟩ := hval.1.2.2 H (mem_insert_of_mem (hHs ▸ hH))
  rw [← hS, ← hc, ← hD] at htH
  rw [← hS] at hHleaf
  have hH0subV : H0 ⊆ V := Subset.trans (filter_subset _ _) sdiff_subset
  have hDisjBH0 : Disjoint sv.B H0 :=
    Finset.disjoint_left.mpr fun x hxB hxH => (mem_sdiff.mp (mem_filter.mp hxH).1).2 hxB
  have hDisjBX0 : Disjoint sv.B sv.X0 := hSt0.hDC
  have hDisjH0X0 : Disjoint H0 sv.X0 :=
    Finset.disjoint_left.mpr fun x hxH hxX => hXneH ((mem_filter.mp hxX).2.symm.trans (mem_filter.mp hxH).2)
  have hBvertsEq : sv.B \ schedVerts sv.exh.sched = sv.D := (twoChain_verts_in_D0 sv.exh.hchain).2.symm
  suffices hLoop : ∀ (fuel : ℕ) (steps : List (ReqStep n)) (cCur : Fin n → Fin r)
      (pNext : Fin n),
      let O := (sv.B ∪ contIns steps) \ deps y steps
      let w := lastDep y steps
      let Bcur := insert w O
      let Hcur := (H0 ∪ deps y steps) \ insert w (contIns steps)
      let sched' := applySteps sv.exh.sched steps
      steps.length + fuel = n + 1 →
      ValidReqSteps G sv H y steps →
      w ∉ O ∧
      PhaseState G V A sv.env.S 2 s cCur Bcur ∧
      Valid A sv.env.S (AccessTree.edge G (V \ Bcur) cCur) tH ∧
      IsBipartiteOn G O ∧
      (∀ x ∈ O, degIn G O x ≤ 2) ∧
      (∀ k ∈ A.erase H, colorClassOn (V \ Bcur) cCur k = colorClassOn sv.U0 sv.env.c k) ∧
      colorClassOn (V \ Bcur) cCur H = Hcur ∧
      movable G sv.U0 sv.env.c A H ⊆ Hcur ∧
      pNext ∈ H0 \ contIns steps ∧
      nbrsIn G Hcur w = {pNext} ∧
      (∀ (j : ℕ) (hj : j < steps.length), j + 1 = steps.length →
        nbrsIn G H0 steps[j].u = {steps[j].p, pNext} ∧ steps[j].p ≠ pNext) ∧
      (steps = [] → nbrsIn G H0 y = {pNext}) ∧
      (∀ c' ∈ sv.X0 \ sv.M, degIn G O c' ≤ 3) ∧
      O \ schedVerts sched' = sv.D.erase y ∧
      (∀ i (hi : i < sv.exh.sched.length),
        let it := sv.exh.sched[i]
        let it' := sched'[i]'(by rw [applySteps_length]; exact hi)
        it'.c = it.c ∧
        ((it' = it ∧ it.u1 ∈ O ∧ it.u2 ∈ O) ∨
         (it'.u1 ∈ O ∧ it'.u2 ∈ O ∧ it'.u1 ≠ it'.u2 ∧ G.Adj it'.u1 it'.u2 ∧
          nbrsIn G O it'.u1 = {it'.u2} ∧ nbrsIn G O it'.u2 = {it'.u1} ∧
          it'.u1 ∈ contIns steps ∧
          (∀ c' ∈ sv.X0, G.Adj it'.u1 c' ↔ c' = it.c) ∧ (∀ c' ∈ sv.X0, G.Adj it'.u2 c' ↔ c' = it.c) ∧
          (nbrsIn G sv.B it.u1 ⊆ {it.u2} ∨ nbrsIn G sv.B it.u2 ⊆ {it.u1}) ∧
          (∀ j (hj : j < sched'.length), j ≠ i →
            it'.u1 ≠ sched'[j].u1 ∧ it'.u1 ≠ sched'[j].u2 ∧ it'.u2 ≠ sched'[j].u1 ∧ it'.u2 ≠ sched'[j].u2)))) →
      match runRequest_loop_fn G s V A hB sd H y fuel steps cCur pNext with
      | .exit ex => ex.Valid G V A s
      | .improve sd' =>
        sd'.Valid G V A s ∧
        replayIndex n sd.m (sd.Y G).card < replayIndex n sd'.m (sd'.Y G).card
      | .report rd => Nonempty { rp : ReqReport G sv H y // ReqReportSync G rp rd } by
    unfold runRequest_fn
    have hH0sd : colorClassOn (sd.U0 V) sd.hs.c H = H0 := by rw [← hEq.2.1, ← hc]
    obtain ⟨p0, hp0⟩ : (nbrsIn G H0 y).Nonempty := card_pos.mp (by unfold degIn at hyH1; omega)
    have hNbr0 : nbrsIn G H0 y = {p0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp0) (by rw [card_singleton]; unfold degIn at hyH1; exact hyH1.le)).symm
    have hp0H0 : p0 ∈ H0 := ((mem_nbrsIn G).mp hp0).1
    have hp0Sort : (nbrsIn G (colorClassOn (sd.U0 V) sd.hs.c H) y).sort (· ≤ ·) = [p0] := by
      rw [hH0sd, hNbr0]; simp
    dsimp only; rw [hp0Sort, ← hc]; dsimp only
    have hO0 : (sv.B ∪ contIns ([] : List (ReqStep n))) \ deps y [] = sv.B.erase y := by
      ext x; simp [contIns, deps, mem_sdiff, mem_erase, and_comm]
    have hB0 : insert (lastDep y []) ((sv.B ∪ contIns []) \ deps y []) = sv.B := by
      rw [hO0]; simp [lastDep, insert_erase hyB]
    have hH0eq : (H0 ∪ deps y []) \ insert (lastDep y []) (contIns []) = H0 := by
      ext x; simp only [contIns, deps, lastDep, List.getLast?_nil, List.map_nil, List.toFinset_nil,
        mem_sdiff, mem_union, mem_insert, notMem_empty, or_false]
      constructor
      · rintro ⟨hxH | rfl, hne⟩; exact hxH; exact (hne rfl).elim
      · intro hxH; exact ⟨Or.inl hxH, fun h => Finset.disjoint_left.mp hDisjBH0 (h ▸ hyB) hxH⟩
    have hSt0Valid : ValidReqSteps G sv H y [] :=
      ⟨hH, hyD, hyH1, by simp, by simp, fun j hj => by simp at hj, fun j hj => by simp at hj⟩
    refine hLoop (n + 1) [] sv.env.c p0 (by simp) hSt0Valid ?_
    refine ⟨by rw [hO0]; exact notMem_erase y sv.B,
      by rw [hB0]; exact sv.env.st,
      by rw [hB0]; exact htH,
      by rw [hO0]; exact isBipartiteOn_subset G (erase_subset y sv.B) (sv.env.hStruct.1 rfl),
      by rw [hO0]; exact fun x hx => (degIn_mono G (erase_subset y sv.B) x).trans (hSt0.hDdeg x (mem_of_mem_erase hx)),
      by rw [hB0]; exact fun _ _ => rfl,
      by rw [hB0, hH0eq]; rfl,
      by rw [hH0eq]; exact filter_subset _ _,
      mem_sdiff.mpr ⟨hp0H0, by simp [contIns]⟩,
      by rw [hH0eq]; exact hNbr0,
      fun j hj => by simp at hj,
      fun _ => hNbr0,
      by rw [hO0]; exact fun c' hc' => (degIn_mono G (erase_subset y sv.B) c').trans (hSt0.hCdeg c' hc'),
      by rw [hO0]; simp only [applySteps]; ext x; simp only [mem_sdiff, mem_erase, ← hBvertsEq]; tauto,
      fun i hi => by
        rw [hO0]; dsimp only [applySteps]
        refine ⟨rfl, Or.inl ⟨rfl, ?_, ?_⟩⟩
        · have h1 := (hSchedProps.1 i hi).1
          exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp h1).2 (e ▸ hyD), (mem_sdiff.mp h1).1⟩
        · have h2 := (hSchedProps.1 i hi).2.1
          exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp h2).2 (e ▸ hyD), (mem_sdiff.mp h2).1⟩⟩
  -- Inductive step on `fuel`!
  intro fuel
  induction fuel with
  | zero =>
    intro steps cCur pNext _ _ _ _ _ hfuel hVal _
    -- Impossible: `steps.length = n + 1`, contradicting `hPNodup` (`(contIns steps).card ≤ n`)!
    have hcard : (contIns steps).card = steps.length := by
      unfold contIns; rw [List.toFinset_card_of_nodup hVal.hPNodup, List.length_map]
    have hle : (contIns steps).card ≤ n := by simpa using card_le_univ (contIns steps)
    omega
  | succ fuel ih =>
    intro steps cCur pNext O w Bcur Hcur sched' hfuel hVal hInv
    obtain ⟨hwNotO, stCur, htCur, hbipO, hdegO, hOtherCur, hHcurEq, hMovCur, hpNextMem,
      hNbrCur, hLastNbr, hFirstNbr, hCdegO, hOfinEq, hRepO⟩ := hInv
    have hpNextH0 : pNext ∈ H0 := (mem_sdiff.mp hpNextMem).1
    have hpNextNotCont : pNext ∉ contIns steps := (mem_sdiff.mp hpNextMem).2
    have hOcard : O.card = 2 * s := by
      have h1 := stCur.dcard; rw [card_insert_of_notMem hwNotO] at h1; omega
    have hBcurEr : Bcur.erase w = O := erase_insert hwNotO
    have hbalO : IsEqualOn G (Bcur.erase w) 2 (balanceTwo G (Bcur.erase w) s) :=
      balanceTwo_spec G (hBcurEr ▸ hOcard) (hBcurEr ▸ hbipO) (hBcurEr ▸ hdegO)
    let bal : Unit → (Fin n → Fin 2) × Option FixedSchedule.CallTree :=
      fun _ => (balanceTwo G (Bcur.erase w) s, none)
    have hpNextHcur : pNext ∈ colorClassOn (V \ Bcur) cCur H := by
      rw [hHcurEq]; exact ((mem_nbrsIn G).mp (hNbrCur.symm ▸ mem_singleton_self pNext)).1
    have hwSolo : nbrsIn G (colorClassOn (V \ Bcur) cCur H) w = {pNext} := hHcurEq.symm ▸ hNbrCur
    have hExSpec := soloExchange_spec G (hB := hB) (bal := bal) stCur hd
      (Or.inr ⟨sv.env.hHs hH, htCur, hHleaf⟩) (mem_insert_self w O) hpNextHcur hwSolo
      ⟨hbalO, oracleTreeOk_none 2 Bcur.card s⟩
    unfold runRequest_loop_fn
    dsimp only
    rw [← hEq.1, ← hSched, ← hS]
    change match
      match soloExchange G V Bcur A hB sv.env.S H tH cCur w pNext bal with
      | some (ex, _) => ReqOut.exit ex
      | none =>
        let B1 := insert pNext O
        let c1 := Function.update cCur w H
        if isBipartiteBool_req G B1 then
          match testBipartiteReplay_fn G (s := s) V B1 A hB sd H c1 sched' with
          | .exit ex => .exit ex
          | .improve sd' => .improve sd'
          | .none => .report ⟨steps, pNext, false, ∅, c1, pNext⟩
        else
          let K := oddCycleK_fn G O pNext
          let cEnd := match (nbrsIn G (sd.X0 V) pNext).sort (· ≤ ·) with
            | c :: _ => c
            | [] => pNext
          if cEnd ∈ sd.C then
            .report ⟨steps, pNext, true, K, c1, cEnd⟩
          else
            match pinScheduled_fn G s V O A hB sd H c1 pNext cEnd sched' with
            | some ex => .exit ex
            | none =>
              match (List.range sv.exh.sched.length).find? (fun i =>
                  if hi : i < sv.exh.sched.length then decide (sv.exh.sched[i].c = cEnd) else false) with
              | none => .exit (.equal c1)
              | some idx =>
                if hidx : idx < sv.exh.sched.length then
                  let it := sv.exh.sched[idx]
                  let uv := if G.Adj y it.u1 then (it.u2, it.u1) else (it.u1, it.u2)
                  let u := uv.1
                  let v := uv.2
                  let pNext' := match (nbrsIn G (colorClassOn (V \ B1) c1 H) u).sort (· ≤ ·) with
                    | z :: _ => z
                    | [] => pNext
                  let stNew : ReqStep n := { idx := idx, p := pNext, u := u, v := v, c := cEnd }
                  runRequest_loop_fn G s V A hB sd H y fuel (steps ++ [stNew]) c1 pNext'
                else .exit (.equal c1) with
      | .exit ex => ex.Valid G V A s
      | .improve sd' =>
        sd'.Valid G V A s ∧
        replayIndex n sd.m (sd.Y G).card < replayIndex n sd'.m (sd'.Y G).card
      | .report rd => Nonempty { rp : ReqReport G sv H y // ReqReportSync G rp rd }
    cases hres : soloExchange G V Bcur A hB sv.env.S H tH cCur w pNext bal with
    | some p' =>
      dsimp only; exact (hExSpec.1 p'.1 p'.2 hres).1
    | none =>
      dsimp only
      obtain ⟨hpNotMovCur, hAdjSolos, st1, hOther1', hH1eq', hMov1', ht1⟩ := hExSpec.2 hres
      set B1 := insert pNext O
      set c1 := Function.update cCur w H
      have hB1eq : insert pNext (Bcur.erase w) = B1 := by rw [hBcurEr]
      rw [hB1eq] at st1 hOther1' hH1eq' hMov1' ht1
      have hpNotO : pNext ∉ O := fun hpO =>
        (mem_sdiff.mp (mem_filter.mp hpNextHcur).1).2 (mem_insert_of_mem hpO)
      have hOther1 : ∀ k ∈ A.erase H, colorClassOn (V \ B1) c1 k = colorClassOn sv.U0 sv.env.c k :=
        fun k hk => (hOther1' k hk).trans (hOtherCur k hk)
      have hMovKeep1 : movable G sv.U0 sv.env.c A H ⊆ colorClassOn (V \ B1) c1 H := by
        intro m hm
        have hmHcur : m ∈ colorClassOn (V \ Bcur) cCur H := hHcurEq.symm ▸ hMovCur hm
        have hmNotP : m ≠ pNext := fun e => by
          -- `m ∈ movable ... H` in `sv.env.st` means `m` misses some `k ∈ A.erase H` in `sv.env.st`,
          -- hence also in `stCur` (by `hOtherCur`), contradicting `hpNotMovCur`!
          obtain ⟨_, k, hkA, hkNe, hkMiss⟩ := mem_filter.mp hm
          exact hpNotMovCur (mem_filter.mpr ⟨hpNextHcur, k, hkA, hkNe, fun z hz => e ▸ hkMiss z (hOtherCur k (mem_erase.mpr ⟨hkNe, hkA⟩) ▸ hz)⟩)
        rw [hH1eq']; exact mem_insert_of_mem (mem_erase.mpr ⟨hmNotP, hmHcur⟩)
      have hpNotMov0 : pNext ∉ movable G sv.U0 sv.env.c A H := fun hm => by
        obtain ⟨_, k, hkA, hkNe, hkMiss⟩ := mem_filter.mp hm
        exact hpNotMovCur (mem_filter.mpr ⟨hpNextHcur, k, hkA, hkNe, fun z hz => hkMiss z (hOtherCur k (mem_erase.mpr ⟨hkNe, hkA⟩) ▸ hz)⟩)
      have hpUsable : pNext ∈ usableClass sv.U0 sv.env.c sv.env.omitW H :=
        mem_usableClass_of_not_movable G (fun _ hom => sv.env.omit_movable G hH hom) hpNextH0 hpNotMov0
      have hH1form : colorClassOn (V \ B1) c1 H = (H0 ∪ deps y steps) \ insert pNext (contIns steps) := by
        rw [hH1eq', hHcurEq]; dsimp only [Hcur]
        have hwDeps : w ∈ deps y steps := by
          unfold w lastDep deps
          cases hlast : steps.getLast? with
          | none => exact mem_insert_self y _
          | some st => exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨st, List.mem_of_getLast? hlast, rfl⟩))
        have hwNotCont : w ∉ contIns steps := fun h => by
          have hwB : w ∈ sv.B := by
            unfold w lastDep
            cases hlast : steps.getLast? with
            | none => exact hyB
            | some st =>
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_getLast? hlast)
              have hS := hVal.hSteps j hj
              have h1 := (hSchedProps.1 steps[j].idx hS.1).1
              have h2 := (hSchedProps.1 steps[j].idx hS.1).2.1
              have huMem : steps[j].u ∈ ({steps[j].u, steps[j].v} : Finset (Fin n)) := mem_insert_self _ _
              rw [hS.2.2.2.2.2.1] at huMem
              dsimp only
              rcases mem_insert.mp huMem with h' | h'
              · rw [h']; exact (mem_sdiff.mp h1).1
              · rw [mem_singleton.mp h']; exact (mem_sdiff.mp h2).1
          obtain ⟨st, hst, hpeq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
          exact Finset.disjoint_left.mp hDisjBH0 hwB (hpeq ▸ (mem_sdiff.mp (hVal.hSteps j hj).2.1).1)
        have hwNeP : w ≠ pNext := fun e => Finset.disjoint_left.mp hDisjBH0 (by
          unfold w lastDep at e
          cases hlast : steps.getLast? with
          | none => rw [hlast] at e; exact e ▸ hyB
          | some st =>
            rw [hlast] at e; dsimp only at e
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_getLast? hlast)
            have hS := hVal.hSteps j hj
            have huMem : steps[j].u ∈ ({steps[j].u, steps[j].v} : Finset (Fin n)) := mem_insert_self _ _
            rw [hS.2.2.2.2.2.1] at huMem
            rw [← e]
            rcases mem_insert.mp huMem with h' | h'
            · rw [h']; exact (mem_sdiff.mp (hSchedProps.1 steps[j].idx hS.1).1).1
            · rw [mem_singleton.mp h']; exact (mem_sdiff.mp (hSchedProps.1 steps[j].idx hS.1).2.1).1) hpNextH0
        ext x; simp only [mem_insert, mem_erase, mem_sdiff, mem_union]
        by_cases hxw : x = w
        · subst x; simp [hwDeps, hwNotCont, hwNeP]
        · by_cases hxp : x = pNext
          · subst x; simp [hxw]
          · simp [hxw, hxp]
      -- All vertices in `B1` hit all accessible classes, hence `degIn G B1 x ≤ 2`!
      have hAllContacts1 : ∀ x ∈ B1, ∀ k ∈ A, 1 ≤ degIn G (colorClassOn (V \ B1) c1 k) x := fun x hx k hk => by
        obtain ⟨z, hz, hxz⟩ := st1.contacts x hx k hk
        exact card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨hz, hxz⟩⟩
      have hdegB1 : ∀ x ∈ B1, degIn G B1 x ≤ 2 := fun x hx => by
        have hdisj : Set.PairwiseDisjoint (↑A) (fun k => nbrsIn G (colorClassOn (V \ B1) c1 k) x) := by
          intro k1 _ k2 _ hne
          refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
          exact hne ((mem_filter.mp ((mem_nbrsIn G).mp hz1).1).2.symm.trans (mem_filter.mp ((mem_nbrsIn G).mp hz2).1).2)
        have hsubU : A.biUnion (fun k => nbrsIn G (colorClassOn (V \ B1) c1 k) x) ⊆ nbrsIn G (V \ B1) x := by
          intro z hz; obtain ⟨k, _, hzk⟩ := mem_biUnion.mp hz
          exact (mem_nbrsIn G).mpr ⟨(mem_filter.mp ((mem_nbrsIn G).mp hzk).1).1, ((mem_nbrsIn G).mp hzk).2⟩
        have hge : A.card ≤ degIn G (V \ B1) x := by
          have h1 := card_le_card hsubU; rw [card_biUnion hdisj] at h1
          exact (show A.card ≤ ∑ k ∈ A, degIn G (colorClassOn (V \ B1) c1 k) x by
            simpa using sum_le_sum fun k hk => hAllContacts1 x hx k hk).trans h1
        have hsp : degIn G (V \ B1) x + degIn G B1 x = degIn G V x := degIn_sdiff G st1.sub x
        have hAb : A.card + 2 = r := st1.hAb
        have hleR := hd x (st1.sub hx)
        omega
      -- Check if every replaced pair in `sched'` is isolated in `B1` (`¬ G.Adj pNext it'.u1` since `it'.u1 ∈ contIns ⊆ H0`)!
      have hRepB1 : ∀ (i : ℕ) (hi : i < sv.exh.sched.length),
          let it := sv.exh.sched[i]
          let it' := sched'[i]'(by rw [applySteps_length]; exact hi)
          it'.c = it.c ∧
          ((it' = it ∧ it.u1 ∈ B1 ∧ it.u2 ∈ B1) ∨
           (it'.u1 ∈ B1 ∧ it'.u2 ∈ B1 ∧ it'.u1 ≠ it'.u2 ∧ G.Adj it'.u1 it'.u2 ∧
            nbrsIn G O it'.u1 = {it'.u2} ∧ nbrsIn G O it'.u2 = {it'.u1} ∧
            ¬ G.Adj pNext it'.u1 ∧
            (∀ c' ∈ sv.X0, G.Adj it'.u1 c' ↔ c' = it.c) ∧ (∀ c' ∈ sv.X0, G.Adj it'.u2 c' ↔ c' = it.c) ∧
            (nbrsIn G sv.B it.u1 ⊆ {it.u2} ∨ nbrsIn G sv.B it.u2 ⊆ {it.u1}) ∧
            (∀ j (hj : j < sched'.length), j ≠ i →
              it'.u1 ≠ sched'[j].u1 ∧ it'.u1 ≠ sched'[j].u2 ∧ it'.u2 ≠ sched'[j].u1 ∧ it'.u2 ≠ sched'[j].u2))) := by
        intro i hi
        obtain ⟨hcEq, hCase⟩ := hRepO i hi
        refine ⟨hcEq, ?_⟩
        rcases hCase with ⟨hEq, h1O, h2O⟩ | ⟨h1O, h2O, hne', h12', hIso1, hIso2, h1Cont, hs1, hs2, hOld, hDisj⟩
        · exact Or.inl ⟨hEq, mem_insert_of_mem h1O, mem_insert_of_mem h2O⟩
        · have h1H0 : (sched'[i]'(by rw [applySteps_length]; exact hi)).u1 ∈ H0 := by
            obtain ⟨st, hst, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h1Cont)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
            exact heq ▸ (mem_sdiff.mp (hVal.hSteps j hj).2.1).1
          have hNotP1 : ¬ G.Adj pNext (sched'[i]'(by rw [applySteps_length]; exact hi)).u1 := fun h =>
            sv.env.st.proper pNext (mem_filter.mp hpNextH0).1 _ (mem_filter.mp h1H0).1 h
              ((mem_filter.mp hpNextH0).2.trans (mem_filter.mp h1H0).2.symm)
          exact Or.inr ⟨mem_insert_of_mem h1O, mem_insert_of_mem h2O, hne', h12', hIso1, hIso2, hNotP1, hs1, hs2, hOld, hDisj⟩
      -- NOW SPLIT: Is `B1 = insert pNext O` bipartite or odd cycle?
      rcases bipartite_or_oddCycle_insert G hbipO hpNotO hdegB1 with
          hbip1 | ⟨K, a, b', hKO, haK, hbK, habNe, hpnbr, hKeven, hKclosed, hKconn, hKdeg, hQdeg, hQclosed⟩
      · -- ==================== CASE 1: `B1` IS BIPARTITE! ====================
        have hBipT : isBipartiteBool_req G B1 = true := (isBipartiteBool_req_iff G B1).mpr hbip1
        simp only [hBipT, ↓reduceIte]
        have hRepGen : ∀ (i : ℕ) (hi : i < sv.exh.sched.length),
            let it := sv.exh.sched[i]
            let it' := sched'[i]'(by rw [applySteps_length]; exact hi)
            it'.c = it.c ∧
            ((it' = it ∧ it.u1 ∈ B1 ∧ it.u2 ∈ B1) ∨
             (it'.u1 ∈ B1 ∧ it'.u2 ∈ B1 ∧ it'.u1 ≠ it'.u2 ∧ G.Adj it'.u1 it'.u2 ∧
              (∃ S : Finset (Fin n), S ⊆ B1 ∧ Disjoint S sv.B ∧ Disjoint S (schedVerts sched') ∧
                (nbrsIn G B1 it'.u1 ⊆ insert it'.u2 S ∨ nbrsIn G B1 it'.u2 ⊆ insert it'.u1 S)) ∧
              (∀ c' ∈ sv.X0, G.Adj it'.u1 c' ↔ c' = it.c) ∧ (∀ c' ∈ sv.X0, G.Adj it'.u2 c' ↔ c' = it.c) ∧
              (nbrsIn G sv.B it.u1 ⊆ {it.u2} ∨ nbrsIn G sv.B it.u2 ⊆ {it.u1}) ∧
              (∀ j (hj : j < sched'.length), j ≠ i →
                it'.u1 ≠ sched'[j].u1 ∧ it'.u1 ≠ sched'[j].u2 ∧ it'.u2 ≠ sched'[j].u1 ∧ it'.u2 ≠ sched'[j].u2))) := by
          intro i hi
          obtain ⟨hcEq, hCase⟩ := hRepB1 i hi
          refine ⟨hcEq, ?_⟩
          rcases hCase with h1 | ⟨h1, h2, hne', h12', hIso1, _, hNotP1, hs1, hs2, hOld, hDisj⟩
          · exact Or.inl h1
          · refine Or.inr ⟨h1, h2, hne', h12', ⟨∅, empty_subset _, disjoint_empty_left _, disjoint_empty_left _, Or.inl fun z hz => ?_⟩, hs1, hs2, hOld, hDisj⟩
            obtain ⟨hzB1, h1z⟩ := (mem_nbrsIn G).mp hz
            rcases mem_insert.mp hzB1 with rfl | hzO
            · exact (hNotP1 h1z.symm).elim
            · have hmem : z ∈ ({(sched'[i]'(by rw [applySteps_length]; exact hi)).u2} : Finset (Fin n)) :=
                hIso1 ▸ (mem_nbrsIn G).mpr ⟨hzO, h1z⟩
              simpa [insert_empty_eq] using hmem
        have htbr := testBipartiteReplay_gen_fn_spec G (hB := hB) sv hval hSync hd hH st1 hbip1 hOther1 hMovKeep1
            sched' (applySteps_length _ _) hRepGen
        cases htbrRes : testBipartiteReplay_fn G (s := s) V B1 A hB sd H c1 sched' with
        | exit ex => rw [htbrRes] at htbr; exact htbr
        | improve sd' => rw [htbrRes] at htbr; exact htbr
        | none =>
          rw [htbrRes] at htbr; dsimp only at htbr ⊢
          obtain ⟨hAllC, hYcardLe⟩ := htbr
          have hpNotVerts : pNext ∉ schedVerts sched' := fun h => by
            obtain ⟨it', hit'm, hpeq⟩ := mem_schedVerts.mp h
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hit'm
            have hi' : i < sv.exh.sched.length := by rwa [applySteps_length] at hi
            rcases (hRepO i hi').2 with ⟨hEq, h1O, h2O⟩ | ⟨h1O, h2O, _⟩
            · rw [hEq] at hpeq; rcases hpeq with rfl | rfl; exact hpNotO h1O; exact hpNotO h2O
            · rcases hpeq with rfl | rfl; exact hpNotO h1O; exact hpNotO h2O
          have hD1eq : B1 \ schedVerts sched' = insert pNext (sv.D.erase y) := by
            rw [← hOfinEq]; ext x; simp only [B1, mem_sdiff, mem_insert]
            by_cases hxp : x = pNext
            · subst x; simp [hpNotVerts]
            · simp [hxp]
          have hpHitC : 1 ≤ degIn G sv.C pNext := hAllC pNext (hD1eq ▸ mem_insert_self pNext _)
          have hBipStop : false = false → y ∈ sv.Y → 2 ≤ degIn G sv.C pNext := fun _ hyY => by
            by_contra hpLt2; push Not at hpLt2
            have hpNotD : pNext ∉ sv.D := fun h => Finset.disjoint_left.mp hDisjBH0 (sv.exh.hDsub h) hpNextH0
            have hFilt : (insert pNext (sv.D.erase y)).filter (fun v => 2 ≤ degIn G sv.C v) = sv.Y.erase y := by
              ext x; simp only [SavedTwo.Y, mem_filter, mem_insert, mem_erase]
              by_cases hxp : x = pNext
              · subst x; simp only [true_or, true_and, hpNotD, and_false]; omega
              · simp [hxp, and_assoc]
            rw [hD1eq, hFilt, card_erase_of_mem hyY] at hYcardLe
            have hpos : 1 ≤ sv.Y.card := card_pos.mpr ⟨y, hyY⟩
            omega
          exact ⟨⟨⟨steps, pNext, false, hVal, mem_sdiff.mpr ⟨hpNextH0, hpNotMov0⟩, hpUsable,
            hpNextNotCont, hpHitC, ((mem_nbrsIn G).mp (hNbrCur.symm ▸ mem_singleton_self pNext)).2,
            hLastNbr, hFirstNbr,
            fun z hz => by
              obtain ⟨h, hh, hzh⟩ := st1.contacts z (mem_insert_of_mem hz) H hHA
              exact ⟨h, hH1form ▸ hh, hzh⟩,
            hBipStop, ∅, c1, pNext, fun h => by cases h⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · -- ==================== CASE 2: `B1` HAS ODD CYCLE `Q = insert pNext K`! ====================
        have hNotBip : ¬ IsBipartiteOn G B1 := fun ⟨P, hPB1, hPi, hQi⟩ => by
          -- `insert pNext K` is an odd cycle (`hKeven : Even K.card`, connected 2-regular) inside `B1`!
          have hSub : insert pNext K ⊆ B1 := insert_subset_insert pNext hKO
          have hP' : IsIndep G (P ∩ insert pNext K) := fun x hx y hy => hPi x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
          have hQ' : IsIndep G ((insert pNext K) \ (P ∩ insert pNext K)) := fun x hx y hy =>
            hQi x (mem_sdiff.mpr ⟨hSub (mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩)⟩)
              y (mem_sdiff.mpr ⟨hSub (mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hy).1⟩)⟩)
          set S1 := P ∩ insert pNext K
          set S2 := (insert pNext K) \ S1
          have hCardSum : S1.card + S2.card = (insert pNext K).card := by
            rw [add_comm]; exact card_sdiff_add_card_eq_card (inter_subset_right : S1 ⊆ insert pNext K)
          have hCross1 : crossEdges G S1 S2 = 2 * S1.card := by
            unfold crossEdges
            calc ∑ x ∈ S1, degIn G S2 x = ∑ _x ∈ S1, 2 := sum_congr rfl fun x hx => by
                  have hxQ : x ∈ insert pNext K := (mem_inter.mp hx).2
                  have hEqN : nbrsIn G S2 x = nbrsIn G (insert pNext K) x := by
                    ext z; simp only [mem_nbrsIn, S2, mem_sdiff]
                    exact ⟨fun ⟨⟨hzQ, _⟩, hxz⟩ => ⟨hzQ, hxz⟩,
                      fun ⟨hzQ, hxz⟩ => ⟨⟨hzQ, fun hz1 => hP' x hx z hz1 hxz⟩, hxz⟩⟩
                  unfold degIn; rw [hEqN]; exact (hQdeg x hxQ).1
              _ = 2 * S1.card := by simp [Nat.mul_comm]
          have hCross2 : crossEdges G S2 S1 = 2 * S2.card := by
            unfold crossEdges
            calc ∑ x ∈ S2, degIn G S1 x = ∑ _x ∈ S2, 2 := sum_congr rfl fun x hx => by
                  have hxQ : x ∈ insert pNext K := (mem_sdiff.mp hx).1
                  have hEqN : nbrsIn G S1 x = nbrsIn G (insert pNext K) x := by
                    ext z; simp only [mem_nbrsIn]
                    constructor
                    · rintro ⟨hz1, hxz⟩; exact ⟨(mem_inter.mp hz1).2, hxz⟩
                    · rintro ⟨hzQ, hxz⟩
                      refine ⟨?_, hxz⟩
                      by_contra hzNot1; exact hQ' x hx z (mem_sdiff.mpr ⟨hzQ, hzNot1⟩) hxz
                  unfold degIn; rw [hEqN]; exact (hQdeg x hxQ).1
              _ = 2 * S2.card := by simp [Nat.mul_comm]
          have hEqC := crossEdges_comm G S1 S2
          have hS12 : S1.card = S2.card := by omega
          have hpNotK : pNext ∉ K := fun h => hpNotO (hKO h)
          rw [card_insert_of_notMem hpNotK] at hCardSum
          obtain ⟨k, hk⟩ := hKeven
          omega
        have hBipF : isBipartiteBool_req G B1 = false := Bool.eq_false_iff.mpr fun ht => hNotBip ((isBipartiteBool_req_iff G B1).mp ht)
        simp only [hBipF, Bool.false_eq_true, ↓reduceIte]
        have hKfnEq : oddCycleK_fn G O pNext = K := oddCycleK_fn_eq G hKO haK hbK hpnbr hKclosed hKconn
        rw [hKfnEq]
        -- Every `x ∈ insert pNext K` has `degIn G B1 x = 2`, hence `degIn G (colorClass k) x = 1` for EVERY `k ∈ A`!
        have hUniqueA : ∀ x ∈ insert pNext K, ∀ k ∈ A, degIn G (colorClassOn (V \ B1) c1 k) x = 1 := by
          intro x hx k hk
          have hxB1 : x ∈ B1 := insert_subset_insert pNext hKO hx
          have hdisj : Set.PairwiseDisjoint (↑A) (fun k' => nbrsIn G (colorClassOn (V \ B1) c1 k') x) := by
            intro k1 _ k2 _ hne
            refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
            exact hne ((mem_filter.mp ((mem_nbrsIn G).mp hz1).1).2.symm.trans (mem_filter.mp ((mem_nbrsIn G).mp hz2).1).2)
          have hsubU : A.biUnion (fun k' => nbrsIn G (colorClassOn (V \ B1) c1 k') x) ⊆ nbrsIn G (V \ B1) x := by
            intro z hz; obtain ⟨k', _, hzk⟩ := mem_biUnion.mp hz
            exact (mem_nbrsIn G).mpr ⟨(mem_filter.mp ((mem_nbrsIn G).mp hzk).1).1, ((mem_nbrsIn G).mp hzk).2⟩
          have hsum : ∑ k' ∈ A, degIn G (colorClassOn (V \ B1) c1 k') x ≤ degIn G (V \ B1) x := by
            have h1 := card_le_card hsubU; rwa [card_biUnion hdisj] at h1
          have hsplit : ∑ k' ∈ A, degIn G (colorClassOn (V \ B1) c1 k') x =
              degIn G (colorClassOn (V \ B1) c1 k) x + ∑ k' ∈ A.erase k, degIn G (colorClassOn (V \ B1) c1 k') x := by
            rw [← add_sum_erase A _ hk]
          have hrest : (A.erase k).card ≤ ∑ k' ∈ A.erase k, degIn G (colorClassOn (V \ B1) c1 k') x := by
            simpa using sum_le_sum fun k' hk' => hAllContacts1 x hxB1 k' (mem_of_mem_erase hk')
          have hAb : A.card + 2 = r := st1.hAb
          have hAer : (A.erase k).card + 1 = A.card := by rw [card_erase_of_mem hk]; have := card_pos.mpr ⟨k, hk⟩; omega
          have hsp : degIn G (V \ B1) x + degIn G B1 x = degIn G V x := degIn_sdiff G st1.sub x
          have hdeg2 : degIn G B1 x = 2 := (hQdeg x hx).2
          have hge1 := hAllContacts1 x hxB1 k hk
          have hleR := hd x (st1.sub hxB1)
          omega
        have hXeq1 : colorClassOn (V \ B1) c1 sv.env.X = sv.X0 := hOther1 sv.env.X (mem_erase.mpr ⟨hXneH, hXA⟩)
        have hpX1 : degIn G sv.X0 pNext = 1 := by
          have := hUniqueA pNext (mem_insert_self pNext K) sv.env.X hXA; rwa [hXeq1] at this
        obtain ⟨cEnd, hcEndMem⟩ : (nbrsIn G sv.X0 pNext).Nonempty := card_pos.mp (by unfold degIn at hpX1; omega)
        have hpNbrX : nbrsIn G sv.X0 pNext = {cEnd} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcEndMem) (by rw [card_singleton]; unfold degIn at hpX1; omega)).symm
        have hcEndX : cEnd ∈ sv.X0 := ((mem_nbrsIn G).mp hcEndMem).1
        have hpUniqueX : ∀ x ∈ sv.X0, G.Adj pNext x ↔ x = cEnd := fun x hx =>
          ⟨fun h => mem_singleton.mp (hpNbrX ▸ (mem_nbrsIn G).mpr ⟨hx, h⟩),
           fun h => h ▸ ((mem_nbrsIn G).mp hcEndMem).2⟩
        have hCdegOther : ∀ c' ∈ sv.X0 \ sv.M, c' ≠ cEnd → degIn G B1 c' ≤ 3 := fun c' hc' hneC => by
          have hno : ¬ G.Adj pNext c' := fun h => hneC ((hpUniqueX c' (mem_sdiff.mp hc').1).mp h)
          have heq : nbrsIn G B1 c' = nbrsIn G O c' := by
            ext z; simp only [B1, mem_nbrsIn, mem_insert]
            constructor; rintro ⟨rfl | hzO, hcz⟩; exact (hno hcz.symm).elim; exact ⟨hzO, hcz⟩
            rintro ⟨hzO, hcz⟩; exact ⟨Or.inr hzO, hcz⟩
          unfold degIn; rw [heq]; exact hCdegO c' hc'
        have hRepPin : IsPrescRep G G G sv.B O sv.X0 pNext sv.exh.sched sched' := by
          intro i hi hi'
          obtain ⟨hcEq, hCase⟩ := hRepB1 i hi
          refine ⟨hcEq, ?_⟩
          rcases hCase with ⟨hEq, h1B, h2B⟩ | ⟨h1B, h2B, hne', h12', hIso1, hIso2, hNotP1, hs1, hs2, hOld, hDisj⟩
          · obtain ⟨_, hCaseO⟩ := hRepO i hi
            rcases hCaseO with ⟨_, h1O, h2O⟩ | ⟨h1O, h2O, _⟩
            · exact Or.inl ⟨hEq, h1O, h2O⟩
            · exact Or.inl ⟨hEq, hEq ▸ h1O, hEq ▸ h2O⟩
          · obtain ⟨_, hCaseO⟩ := hRepO i hi
            rcases hCaseO with ⟨hEq, h1O, h2O⟩ | ⟨h1O, h2O, _⟩
            · exact Or.inl ⟨hEq, h1O, h2O⟩
            · exact Or.inr ⟨h1O, h2O, hne', h12', hIso1, hIso2, Or.inl hNotP1, hs1, hs2, hOld, hDisj⟩
        have hcEndSort : (nbrsIn G (sd.X0 V) pNext).sort (· ≤ ·) = [cEnd] := by
          rw [← hEq.2.2.1, hpNbrX]; simp
        rw [hcEndSort]; dsimp only
        rw [← hEq.2.2.2.2.2.1]
        by_cases hcEndC : cEnd ∈ sv.C
        · rw [ite_eq_left hcEndC]; dsimp only
          have hpHitC : 1 ≤ degIn G sv.C pNext := card_pos.mpr ⟨cEnd, (mem_nbrsIn G).mpr ⟨hcEndC, (hpUniqueX cEnd hcEndX).mpr rfl⟩⟩
          exact ⟨⟨⟨steps, pNext, true, hVal, mem_sdiff.mpr ⟨hpNextH0, hpNotMov0⟩, hpUsable,
            hpNextNotCont, hpHitC, ((mem_nbrsIn G).mp (hNbrCur.symm ▸ mem_singleton_self pNext)).2,
            hLastNbr, hFirstNbr,
            fun z hz => by
              obtain ⟨h, hh, hzh⟩ := st1.contacts z (mem_insert_of_mem hz) H hHA
              exact ⟨h, hH1form ▸ hh, hzh⟩,
            (fun h _ => by cases h), K, c1, cEnd,
            fun _ => ⟨hpNotO, st1, hbipO, hdegB1, hAllContacts1, hOther1, hH1form, hMovKeep1,
              hKO, ⟨a, haK⟩, hKeven, hKclosed, hKconn, hQdeg, hQclosed, hcEndC, hpUniqueX, hCdegOther, hOfinEq, hRepPin⟩⟩,
            rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        · rw [ite_eq_right hcEndC]
          have hFinHitC : ∀ z ∈ O \ schedVerts sched', ∃ c' ∈ sv.C, G.Adj z c' := fun z hz =>
            sv.exh.hAllHit z (mem_of_mem_erase (hOfinEq ▸ hz))
          have hpin := pinScheduled_fn_spec G (hB := hB) sv hval hSync hd hH st1 hpNotO hbipO hdegB1 hAllContacts1
              hOther1 hMovKeep1 hKO hKconn hQdeg hQclosed hcEndX hcEndC hpUniqueX hCdegOther
              (applySteps_length _ _) hFinHitC hRepPin
          cases hpinRes : pinScheduled_fn G s V O A hB sd H c1 pNext cEnd sched' with
          | some ex => rw [hpinRes] at hpin; exact hpin
          | none =>
            rw [hpinRes] at hpin; dsimp only at hpin ⊢
            obtain ⟨idx, hidx, hUnrep, hicEq, hKeq, hu1O, hu2O, hu12ne, hp1, hp2, h12, h1c, h2c, hs1, hs2⟩ := hpin
            have hFindIdx : (List.range sv.exh.sched.length).find? (fun i =>
                if hi : i < sv.exh.sched.length then decide (sv.exh.sched[i].c = cEnd) else false) = some idx := by
              cases hf : (List.range sv.exh.sched.length).find? (fun i =>
                  if hi : i < sv.exh.sched.length then decide (sv.exh.sched[i].c = cEnd) else false) with
              | none =>
                exfalso
                have hno := List.find?_eq_none.mp hf idx (List.mem_range.mpr hidx)
                simp [hidx, hicEq] at hno
              | some idx' =>
                have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
                have hsat := List.find?_some hf
                simp only [hmem, ↓reduceDIte, decide_eq_true_eq] at hsat
                by_cases hEqIdx : idx' = idx
                · rw [hEqIdx]
                · exfalso; exact (hSchedProps.2 idx' hmem idx hidx hEqIdx).2.2.2.2 (hsat.trans hicEq.symm)
            rw [hFindIdx]; dsimp only
            rw [dite_eq_left hidx]
            set it := sv.exh.sched[idx]
            have hIt1B : it.u1 ∈ sv.B := (mem_sdiff.mp (hSchedProps.1 idx hidx).1).1
            have hIt2B : it.u2 ∈ sv.B := (mem_sdiff.mp (hSchedProps.1 idx hidx).2.1).1
            -- Choose `(u, v) := if G.Adj y it.u1 then (it.u2, it.u1) else (it.u1, it.u2)`!
            generalize huvDef : (if G.Adj y it.u1 then (it.u2, it.u1) else (it.u1, it.u2)) = uv
            rcases uv with ⟨u, v⟩
            dsimp only
            have hUVprops : ({u, v} : Finset (Fin n)) = {it.u1, it.u2} ∧ u ≠ v ∧
                u ∈ O ∧ v ∈ O ∧ u ∈ sv.B ∧ v ∈ sv.B ∧ ¬ G.Adj y u ∧
                G.Adj pNext u ∧ G.Adj pNext v ∧ G.Adj u v ∧ G.Adj u cEnd ∧ G.Adj v cEnd ∧
                (∀ c' ∈ sv.X0, G.Adj u c' ↔ c' = cEnd) ∧ (∀ c' ∈ sv.X0, G.Adj v c' ↔ c' = cEnd) := by
              by_cases hy1 : G.Adj y it.u1
              · rw [ite_eq_left hy1] at huvDef; cases huvDef
                have hy2 : ¬ G.Adj y it.u2 := by
                  obtain ⟨P, _, hPi, hQi⟩ := sv.env.hStruct.1 rfl
                  intro hy2'
                  by_cases hyP : y ∈ P
                  · have h1Not : it.u1 ∉ P := fun h => hPi y hyP it.u1 h hy1
                    have h2Not : it.u2 ∉ P := fun h => hPi y hyP it.u2 h hy2'
                    exact hQi it.u1 (mem_sdiff.mpr ⟨hIt1B, h1Not⟩) it.u2 (mem_sdiff.mpr ⟨hIt2B, h2Not⟩) h12
                  · have h1P : it.u1 ∈ P := by by_contra h; exact hQi y (mem_sdiff.mpr ⟨hyB, hyP⟩) it.u1 (mem_sdiff.mpr ⟨hIt1B, h⟩) hy1
                    have h2P : it.u2 ∈ P := by by_contra h; exact hQi y (mem_sdiff.mpr ⟨hyB, hyP⟩) it.u2 (mem_sdiff.mpr ⟨hIt2B, h⟩) hy2'
                    exact hPi it.u1 h1P it.u2 h2P h12
                exact ⟨by ext z; simp only [mem_insert, mem_singleton]; tauto, hu12ne.symm,
                  hu2O, hu1O, hIt2B, hIt1B, hy2, hp2, hp1, h12.symm, h2c, h1c, hs2, hs1⟩
              · rw [ite_eq_right hy1] at huvDef; cases huvDef
                exact ⟨rfl, hu12ne, hu1O, hu2O, hIt1B, hIt2B, hy1, hp1, hp2, h12, h1c, h2c, hs1, hs2⟩
            obtain ⟨huvSet, huvNe, huO, hvO, huB, hvB, hyuNot, hpu, hpv, huv, huc, hvc, hsu, hsv⟩ := hUVprops
            have hidxNotRep : idx ∉ repIdxs steps := fun hmem => by
              obtain ⟨st, hst, hstIdx⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
              have hEqRep := applySteps_getElem_of_mem sv.exh.sched steps hVal.hIdxNodup j hj (hVal.hSteps j hj).1
              have h1 : (applySteps sv.exh.sched steps)[idx]'(by rw [applySteps_length]; exact hidx) =
                  { u1 := steps[j].p, u2 := steps[j].v, c := steps[j].c } := by
                simp only [← hstIdx]; exact hEqRep
              have h2 : it.u1 = steps[j].p := by
                have := congrArg TwoItem.u1 (hUnrep.symm.trans h1); exact this
              exact Finset.disjoint_left.mp hDisjBH0 hIt1B (h2 ▸ (mem_sdiff.mp (hVal.hSteps j hj).2.1).1)
            -- `u` is NOT adjacent to ANY vertex of `deps y steps` and NOT adjacent to ANY vertex of `contIns steps`!
            have huNotAdjStep : ∀ (j : ℕ) (hj : j < steps.length),
                u ≠ steps[j].u ∧ u ≠ steps[j].v ∧ v ≠ steps[j].u ∧ v ≠ steps[j].v ∧
                ¬ G.Adj steps[j].u u ∧ ¬ G.Adj steps[j].u v ∧ ¬ G.Adj steps[j].p u := by
              intro j hj
              have hSj := hVal.hSteps j hj
              have hidxNe : idx ≠ steps[j].idx := fun e => hidxNotRep (List.mem_toFinset.mpr (List.mem_map.mpr ⟨steps[j], List.getElem_mem hj, e.symm⟩))
              have hDj := hSchedProps.2 idx hidx steps[j].idx hSj.1 hidxNe
              have hDisjPair : ∀ a b : Fin n, a ∈ ({u, v} : Finset (Fin n)) → b ∈ ({steps[j].u, steps[j].v} : Finset (Fin n)) → a ≠ b := by
                intro a b ha hb
                rw [huvSet] at ha; rw [hSj.2.2.2.2.2.1] at hb
                rcases mem_insert.mp ha with rfl | ha2 <;> rcases mem_insert.mp hb with rfl | hb2
                · exact hDj.1
                · exact (mem_singleton.mp hb2) ▸ hDj.2.1
                · exact (mem_singleton.mp ha2) ▸ hDj.2.2.1
                · exact (mem_singleton.mp ha2) ▸ (mem_singleton.mp hb2) ▸ hDj.2.2.2.1
              have h1 := hDisjPair u steps[j].u (mem_insert_self _ _) (mem_insert_self _ _)
              have h2 := hDisjPair u steps[j].v (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
              have h3 := hDisjPair v steps[j].u (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
              have h4 := hDisjPair v steps[j].v (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
              have h5 : ¬ G.Adj steps[j].u u := fun h => h2 (mem_singleton.mp (hSj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨huB, h⟩))
              have h6 : ¬ G.Adj steps[j].u v := fun h => h4 (mem_singleton.mp (hSj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨hvB, h⟩))
              have h7 : ¬ G.Adj steps[j].p u := fun h => by
                have hmem : u ∈ ({prevDepAt y steps j, steps[j].u, steps[j].v} : Finset (Fin n)) :=
                  hSj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨huB, h⟩
                rcases mem_insert.mp hmem with huEq | hrest
                · cases j with
                  | zero =>
                    have huD : u ∈ sv.D := by simpa [prevDepAt] using huEq.symm ▸ hyD
                    have huNotD : u ∉ sv.D := by
                      have hm : u ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_self _ _
                      rcases mem_insert.mp hm with h1' | hm2
                      · rw [h1']; exact (mem_sdiff.mp (hSchedProps.1 idx hidx).1).2
                      · rw [mem_singleton.mp hm2]; exact (mem_sdiff.mp (hSchedProps.1 idx hidx).2.1).2
                    exact huNotD huD
                  | succ k =>
                    have hk : k < steps.length := by omega
                    have hprev : prevDepAt y steps (k + 1) = steps[k].u := dite_eq_left hk
                    have hSk := hVal.hSteps k hk
                    have hidxNeK : idx ≠ steps[k].idx := fun e => hidxNotRep (List.mem_toFinset.mpr (List.mem_map.mpr ⟨steps[k], List.getElem_mem hk, e.symm⟩))
                    have hDk := hSchedProps.2 idx hidx steps[k].idx hSk.1 hidxNeK
                    have huIn : steps[k].u ∈ ({it.u1, it.u2} : Finset (Fin n)) := by
                      rw [← hprev, ← huEq, ← huvSet]; exact mem_insert_self _ _
                    have hkIn : steps[k].u ∈ ({sv.exh.sched[steps[k].idx].u1, sv.exh.sched[steps[k].idx].u2} : Finset (Fin n)) := by
                      rw [← hSk.2.2.2.2.2.1]; exact mem_insert_self _ _
                    rcases mem_insert.mp huIn with ha | ha2 <;> rcases mem_insert.mp hkIn with hb | hb2
                    · exact hDk.1 (ha.symm.trans hb)
                    · exact hDk.2.1 (ha.symm.trans (mem_singleton.mp hb2))
                    · exact hDk.2.2.1 ((mem_singleton.mp ha2).symm.trans hb)
                    · exact hDk.2.2.2.1 ((mem_singleton.mp ha2).symm.trans (mem_singleton.mp hb2))
                · rcases mem_insert.mp hrest with rfl | hrest2
                  · exact h1 rfl
                  · exact h2 (mem_singleton.mp hrest2)
              exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
            -- `u` has unique neighbor `pNext'` in `H1`, and `pNext' ∈ H0 \ insert pNext (contIns steps)`!
            have huK : u ∈ K := hKeq ▸ huvSet ▸ mem_insert_self _ _
            have hvK : v ∈ K := hKeq ▸ huvSet ▸ mem_insert_of_mem (mem_singleton_self _)
            have huH1deg : degIn G (colorClassOn (V \ B1) c1 H) u = 1 :=
              hUniqueA u (mem_insert_of_mem huK) H hHA
            obtain ⟨pNext', hpNext'Mem⟩ : (nbrsIn G (colorClassOn (V \ B1) c1 H) u).Nonempty :=
              card_pos.mp (by unfold degIn at huH1deg; omega)
            have huNbrH1 : nbrsIn G (colorClassOn (V \ B1) c1 H) u = {pNext'} :=
              (eq_of_subset_of_card_le (singleton_subset_iff.mpr hpNext'Mem) (by rw [card_singleton]; unfold degIn at huH1deg; omega)).symm
            have hpNext'InH1 : pNext' ∈ (H0 ∪ deps y steps) \ insert pNext (contIns steps) :=
              hH1form ▸ ((mem_nbrsIn G).mp hpNext'Mem).1
            have hupNext' : G.Adj u pNext' := ((mem_nbrsIn G).mp hpNext'Mem).2
            have hpNext'NotDeps : pNext' ∉ deps y steps := fun hd' => by
              rcases mem_insert.mp hd' with rfl | hstU
              · exact hyuNot hupNext'.symm
              · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hstU)
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
                exact (huNotAdjStep j hj).2.2.2.2.1 hupNext'.symm
            have hpNext'H0 : pNext' ∈ H0 := (mem_union.mp (mem_sdiff.mp hpNext'InH1).1).resolve_right hpNext'NotDeps
            have hpNext'NotIns : pNext' ∉ insert pNext (contIns steps) := (mem_sdiff.mp hpNext'InH1).2
            have hpNeP' : pNext ≠ pNext' := fun e => hpNext'NotIns (e ▸ mem_insert_self _ _)
            -- `nbrsIn G H0 u = {pNext, pNext'}`!
            have huNbrH0 : nbrsIn G H0 u = {pNext, pNext'} := by
              ext z; simp only [mem_nbrsIn, mem_insert, mem_singleton]
              constructor
              · rintro ⟨hzH0, huz⟩
                by_cases hzp : z = pNext
                · exact Or.inl hzp
                · right
                  have hzNotCont : z ∉ contIns steps := fun h => by
                    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
                    exact (huNotAdjStep j hj).2.2.2.2.2.2 huz.symm
                  have hzH1 : z ∈ colorClassOn (V \ B1) c1 H := by
                    rw [hH1form]; exact mem_sdiff.mpr ⟨mem_union_left _ hzH0, by simp [hzp, hzNotCont]⟩
                  exact mem_singleton.mp (huNbrH1 ▸ (mem_nbrsIn G).mpr ⟨hzH1, huz⟩)
              · rintro (rfl | rfl)
                · exact ⟨hpNextH0, hpu.symm⟩
                · exact ⟨hpNext'H0, hupNext'⟩
            -- By `budgettwo` on `u ∈ sv.B`: `degIn G sv.B u = 1`, hence `nbrsIn G sv.B u = {v}`!
            have huNbrB : nbrsIn G sv.B u = {v} := by
              have hbud := budgettwo G sv hd huB
              have hH0u : degIn G H0 u = 2 := by unfold degIn; rw [huNbrH0, card_pair hpNeP']
              have hsumGe : degIn G H0 u - 1 ≤ ∑ H' ∈ sv.env.Hs, (degIn G (colorClassOn sv.U0 sv.env.c H') u - 1) :=
                single_le_sum (f := fun H' => degIn G (colorClassOn sv.U0 sv.env.c H') u - 1) (fun _ _ => Nat.zero_le _) hH
              have hvIn : ({v} : Finset (Fin n)) ⊆ nbrsIn G sv.B u :=
                singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hvB, huv⟩)
              exact (eq_of_subset_of_card_le hvIn (by rw [card_singleton]; change degIn G sv.B u ≤ 1; omega)).symm
            -- `nbrsIn G (sv.B.erase y) v = {u}`!
            have hvNbrBy : nbrsIn G (sv.B.erase y) v = {u} := by
              have huNeY : u ≠ y := fun e => (mem_sdiff.mp huO).2 (by rw [e]; exact mem_insert_self y _)
              have hsub : ({u} : Finset (Fin n)) ⊆ nbrsIn G (sv.B.erase y) v :=
                singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨mem_erase.mpr ⟨huNeY, huB⟩, huv.symm⟩)
              refine Subset.antisymm (fun z hz => ?_) hsub
              obtain ⟨hzBy, hvz⟩ := (mem_nbrsIn G).mp hz
              by_cases hzO : z ∈ O
              · have hzQ : z ∈ insert pNext K := hQclosed v (mem_insert_of_mem hvK) z (mem_insert_of_mem hzO) hvz
                rw [hKeq, ← huvSet] at hzQ
                rcases mem_insert.mp hzQ with rfl | hzUV
                · exact (hpNotO hzO).elim
                · rcases mem_insert.mp hzUV with hzEq | hzV
                  · exact mem_singleton.mpr hzEq
                  · exact (G.loopless.irrefl _ ((mem_singleton.mp hzV) ▸ hvz)).elim
              · -- `z ∈ sv.B \ O ⊆ deps y steps`, and `z ≠ y`, so `z = steps[j].u`, impossible!
                have hzDeps : z ∈ deps y steps := by
                  by_contra hnot; exact hzO (mem_sdiff.mpr ⟨mem_union_left _ (mem_of_mem_erase hzBy), hnot⟩)
                have hzU := (mem_insert.mp hzDeps).resolve_left (mem_erase.mp hzBy).1
                obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzU)
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
                exact ((huNotAdjStep j hj).2.2.2.2.2.1 hvz.symm).elim
            -- `nbrsIn G sv.B pNext = {w, u, v}`!
            have hwB : w ∈ sv.B := by
              unfold w lastDep
              cases hlast : steps.getLast? with
              | none => exact hyB
              | some st =>
                dsimp only
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_getLast? hlast)
                have hSj := hVal.hSteps j hj
                have huM : steps[j].u ∈ ({steps[j].u, steps[j].v} : Finset (Fin n)) := mem_insert_self _ _
                rw [hSj.2.2.2.2.2.1] at huM
                rcases mem_insert.mp huM with h' | h'
                · rw [h']; exact (mem_sdiff.mp (hSchedProps.1 steps[j].idx hSj.1).1).1
                · rw [mem_singleton.mp h']; exact (mem_sdiff.mp (hSchedProps.1 steps[j].idx hSj.1).2.1).1
            have hpNbrB : nbrsIn G sv.B pNext = {w, u, v} := by
              have hwp : G.Adj pNext w := ((mem_nbrsIn G).mp (hNbrCur.symm ▸ mem_singleton_self pNext)).2.symm
              have hsub : ({w, u, v} : Finset (Fin n)) ⊆ nbrsIn G sv.B pNext :=
                insert_subset ((mem_nbrsIn G).mpr ⟨hwB, hwp⟩)
                  (insert_subset ((mem_nbrsIn G).mpr ⟨huB, hpu⟩)
                    (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hvB, hpv⟩)))
              have hwu : w ≠ u := fun e => hwNotO (e ▸ huO)
              have hwv : w ≠ v := fun e => hwNotO (e ▸ hvO)
              have h3 : ({w, u, v} : Finset (Fin n)).card = 3 := by
                rw [card_insert_of_notMem (by simp [hwu, hwv]), card_pair huvNe]
              have hdeg3 := degB_le_three_of_nonMov G sv hd hH hpNextH0 hpNotMov0
              exact (eq_of_subset_of_card_le hsub (by rw [h3]; unfold degIn at hdeg3; omega)).symm
            -- Build the next step `stNew` and invoke `ih`!
            let stNew : ReqStep n := { idx := idx, p := pNext, u := u, v := v, c := cEnd }
            let steps' := steps ++ [stNew]
            have hCont' : contIns steps' = insert pNext (contIns steps) := by
              ext z; simp [steps', stNew, contIns]
            have hDeps' : deps y steps' = insert u (deps y steps) := by
              ext z
              simp only [deps, steps', stNew, List.map_append, List.map_cons, List.map_nil,
                List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                mem_insert, mem_union, mem_singleton]
              constructor
              · rintro (rfl | hz | rfl)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr hz)
                · exact Or.inl rfl
              · rintro (rfl | rfl | hz)
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl hz)
            have hLast' : lastDep y steps' = u := by simp [steps', stNew, lastDep]
            have hO' : (sv.B ∪ contIns steps') \ deps y steps' = B1.erase u := by
              rw [hCont', hDeps']
              have hpNotDeps' : pNext ∉ insert u (deps y steps) := fun h => by
                rcases mem_insert.mp h with rfl | hd'
                · exact hpNotO huO
                · rcases mem_insert.mp hd' with rfl | hstU
                  · exact Finset.disjoint_left.mp hDisjBH0 hyB hpNextH0
                  · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hstU)
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
                    have hSj := hVal.hSteps j hj
                    have hm : steps[j].u ∈ ({sv.exh.sched[steps[j].idx].u1, sv.exh.sched[steps[j].idx].u2} : Finset (Fin n)) :=
                      hSj.2.2.2.2.2.1 ▸ mem_insert_self _ _
                    rcases mem_insert.mp hm with h1 | h2
                    · exact Finset.disjoint_left.mp hDisjBH0 (h1 ▸ (mem_sdiff.mp (hSchedProps.1 steps[j].idx hSj.1).1).1) hpNextH0
                    · exact Finset.disjoint_left.mp hDisjBH0 ((mem_singleton.mp h2) ▸ (mem_sdiff.mp (hSchedProps.1 steps[j].idx hSj.1).2.1).1) hpNextH0
              ext z; simp only [B1, O, mem_sdiff, mem_union, mem_insert, mem_erase]
              by_cases hzu : z = u
              · subst z; simp
              · by_cases hzp : z = pNext
                · subst z; simp [hzu, (show pNext ∉ deps y steps from fun h => hpNotDeps' (mem_insert_of_mem h))]
                · simp [hzu, hzp]
            have hB' : insert (lastDep y steps') ((sv.B ∪ contIns steps') \ deps y steps') = B1 := by
              rw [hLast', hO', insert_erase (mem_insert_of_mem huO)]
            have hH' : (H0 ∪ deps y steps') \ insert (lastDep y steps') (contIns steps') =
                (H0 ∪ deps y steps) \ insert pNext (contIns steps) := by
              rw [hLast', hCont', hDeps']
              ext z; simp only [mem_sdiff, mem_union, mem_insert]
              by_cases hzu : z = u
              · subst z; simp [(show u ∉ H0 from fun h => Finset.disjoint_left.mp hDisjBH0 huB h),
                  (show u ∉ deps y steps from fun h => (mem_sdiff.mp huO).2 h)]
              · simp [hzu]
            have hSched' : applySteps sv.exh.sched steps' = sched'.set idx { u1 := pNext, u2 := v, c := cEnd } := by
              simp [steps', stNew, applySteps_append, applySteps, sched']
            have hPrevLast : prevDepAt y steps' steps.length = w := by
              dsimp only [steps', w, lastDep]
              cases hst : steps with
              | nil => rfl
              | cons hd0 tl0 =>
                have hlt : tl0.length < ((hd0 :: tl0) ++ [stNew]).length := by simp
                simp only [List.length_cons, prevDepAt, dite_eq_left hlt]
                rw [List.getElem_append_left (by simp)]
                have hgl : (hd0 :: tl0).getLast? = some ((hd0 :: tl0)[tl0.length]'(by simp)) := by
                  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp)]; simp
                simp [hgl]
            -- Prove `ValidReqSteps G sv H y steps'`!
            have hVal' : ValidReqSteps G sv H y steps' := by
              refine ⟨hH, hyD, hyH1, ?_, ?_, ?_, ?_⟩
              · rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
                refine ⟨hVal.hIdxNodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
                rw [List.mem_singleton.mp hb]; intro e; subst e
                exact hidxNotRep (List.mem_toFinset.mpr ha)
              · rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
                refine ⟨hVal.hPNodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
                rw [List.mem_singleton.mp hb]; intro e; subst e
                exact hpNextNotCont (List.mem_toFinset.mpr ha)
              · intro j hj
                have hlen' : steps'.length = steps.length + 1 := by simp [steps']
                by_cases hjlt : j < steps.length
                · rw [List.getElem_append_left hjlt]; exact hVal.hIdxLt j hjlt
                · have hjeq : j = steps.length := by omega
                  have hget : steps'[j] = stNew := by simp [steps', hjeq]
                  rw [hget]; exact hidx
              · intro j hj
                have hlen' : steps'.length = steps.length + 1 := by simp [steps']
                by_cases hjlt : j < steps.length
                · have hget : steps'[j] = steps[j] := List.getElem_append_left hjlt
                  have hprev : prevDepAt y steps' j = prevDepAt y steps j := by
                    cases j with
                    | zero => rfl
                    | succ k =>
                      simp only [prevDepAt, show k < steps'.length from by omega, show k < steps.length from by omega, ↓reduceDIte]
                      exact congrArg ReqStep.u (List.getElem_append_left (by omega))
                  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hVal.hSteps j hjlt
                  simp only [hget, hprev]
                  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, fun k hk hjk => ?_, fun hj1 => ?_⟩
                  · by_cases hklt : k < steps.length
                    · rw [List.getElem_append_left hklt]; exact h19 k hklt hjk
                    · have hkeq : k = steps.length := by omega
                      have hkget : steps'[k] = stNew := by simp [steps', hkeq]
                      rw [hkget]; have ha := huNotAdjStep j hjlt
                      exact ⟨ha.1.symm, ha.2.2.1.symm, ha.2.1.symm, ha.2.2.2.1.symm⟩
                  · by_cases hj1lt : j + 1 < steps.length
                    · rw [List.getElem_append_left hj1lt]; exact h20 hj1lt
                    · have hjeq : j + 1 = steps.length := by omega
                      have hjget : steps'[j + 1] = stNew := by simp [steps', hjeq]
                      rw [hjget]; exact hLastNbr j hjlt hjeq
                · have hjeq : j = steps.length := by omega
                  subst j
                  have hget : steps'[steps.length] = stNew := by simp [steps']
                  dsimp only
                  simp only [hget, hPrevLast]
                  exact ⟨hidx, mem_sdiff.mpr ⟨hpNextH0, hpNotMov0⟩, hicEq.symm, mem_sdiff.mpr ⟨hcEndX, hcEndC⟩,
                    hpUniqueX, huvSet, huvNe, hpu, hpv, huv, huc, hvc, hsu, hsv, huNbrB, hvNbrBy,
                    ((mem_nbrsIn G).mp (by rw [hNbrCur]; exact mem_singleton_self pNext)).2, hpNbrB,
                    fun k hk hjk => by omega, fun hj1 => by omega⟩
            -- Prove `O_next = B1.erase u` is bipartite, `deg ≤ 2`, `{pNext, v}` isolated in `O_next`, and call `ih`!
            have hB1erEq : B1.erase u = insert pNext (O.erase u) := by
              ext z; simp only [B1, mem_erase, mem_insert]
              by_cases hzp : z = pNext
              · subst z; simp [show pNext ≠ u from fun e => hpNotO (e ▸ huO)]
              · simp [hzp]
            have hpNbrOE : nbrsIn G (O.erase u) pNext = {v} := by
              ext z; simp only [mem_nbrsIn, mem_erase, mem_singleton]
              constructor
              · rintro ⟨⟨hzu, hzO⟩, hpz⟩
                have hzQ : z ∈ insert pNext K := hQclosed pNext (mem_insert_self pNext K) z (mem_insert_of_mem hzO) hpz
                rw [hKeq, ← huvSet] at hzQ
                rcases mem_insert.mp hzQ with rfl | hzUV
                · exact (hpNotO hzO).elim
                · rcases mem_insert.mp hzUV with rfl | hzV
                  · exact (hzu rfl).elim
                  · exact mem_singleton.mp hzV
              · rintro rfl; exact ⟨⟨huvNe.symm, hvO⟩, hpv⟩
            have hBipO' : IsBipartiteOn G (B1.erase u) := by
              rw [hB1erEq]
              exact isBipartiteOn_insert_le_one G (isBipartiteOn_subset G (erase_subset u O) hbipO)
                (by unfold degIn; rw [hpNbrOE]; simp)
            have hpIsoO' : nbrsIn G (B1.erase u) pNext = {v} := by
              rw [hB1erEq]; ext z; simp only [mem_nbrsIn, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | hzOE, hpz⟩
                · exact (G.loopless.irrefl _ hpz).elim
                · exact mem_singleton.mp (hpNbrOE ▸ (mem_nbrsIn G).mpr ⟨hzOE, hpz⟩)
              · rintro rfl; exact ⟨Or.inr (mem_erase.mpr ⟨huvNe.symm, hvO⟩), hpv⟩
            have hvIsoO' : nbrsIn G (B1.erase u) v = {pNext} := by
              ext z; simp only [mem_nbrsIn, mem_erase, mem_singleton]
              constructor
              · rintro ⟨⟨hzu, hzB1⟩, hvz⟩
                have hzQ : z ∈ insert pNext K := hQclosed v (mem_insert_of_mem hvK) z hzB1 hvz
                rw [hKeq, ← huvSet] at hzQ
                rcases mem_insert.mp hzQ with rfl | hzUV
                · rfl
                · rcases mem_insert.mp hzUV with rfl | hzV
                  · exact (hzu rfl).elim
                  · exact (G.loopless.irrefl _ ((mem_singleton.mp hzV) ▸ hvz)).elim
              · rintro hzEq; rw [hzEq]; exact ⟨⟨fun e => hpNotO (e ▸ huO), mem_insert_self pNext O⟩, hpv.symm⟩
            -- Degree of every `c' ∈ sv.X0 \ sv.M` into `B1.erase u` stays `≤ 3`!
            have hCdegO' : ∀ c' ∈ sv.X0 \ sv.M, degIn G (B1.erase u) c' ≤ 3 := by
              intro c' hc'
              by_cases hcc' : c' = cEnd
              · subst c'
                -- `pNext` entered and `u` left, BOTH adjacent to `cEnd`, so `degIn G (B1.erase u) cEnd = degIn G O cEnd ≤ 3`!
                have heq : nbrsIn G (B1.erase u) cEnd = insert pNext ((nbrsIn G O cEnd).erase u) := by
                  rw [hB1erEq]; ext z; simp only [mem_nbrsIn, mem_insert, mem_erase]
                  by_cases hzp : z = pNext
                  · subst z; simp [(hpUniqueX cEnd hcEndX).mpr rfl |>.symm]
                  · simp [hzp, and_assoc]
                have hpNotIn : pNext ∉ (nbrsIn G O cEnd).erase u := fun h => hpNotO ((mem_nbrsIn G).mp (mem_of_mem_erase h)).1
                have huIn : u ∈ nbrsIn G O cEnd := (mem_nbrsIn G).mpr ⟨huO, huc.symm⟩
                have h1 := hCdegO cEnd hc'
                unfold degIn at h1 ⊢
                rw [heq, card_insert_of_notMem hpNotIn, card_erase_of_mem huIn]
                have hpos : 1 ≤ (nbrsIn G O cEnd).card := card_pos.mpr ⟨u, huIn⟩
                omega
              · exact (degIn_mono G (erase_subset u B1) c').trans (hCdegOther c' hc' hcc')
            -- Remaining survivors `(B1.erase u) \ schedVerts (sched'.set idx {pNext, v, cEnd}) = sv.D.erase y`!
            have hVertsSet : schedVerts (sched'.set idx { u1 := pNext, u2 := v, c := cEnd }) =
                insert pNext ((schedVerts sched').erase u) := by
              have hlenS : idx < sched'.length := by rw [applySteps_length]; exact hidx
              have hDisjIdx : ∀ j (hj : j < sched'.length), j ≠ idx →
                  u ≠ sched'[j].u1 ∧ u ≠ sched'[j].u2 ∧ v ≠ sched'[j].u1 ∧ v ≠ sched'[j].u2 ∧
                  pNext ≠ sched'[j].u1 ∧ pNext ≠ sched'[j].u2 := by
                intro j hj hji
                have hj' : j < sv.exh.sched.length := by rwa [applySteps_length] at hj
                rcases (hRepO j hj').2 with ⟨hEq, h1O, h2O⟩ | ⟨h1O, h2O, _, _, _, _, _, _, _, _, hDj⟩
                · rw [hEq]
                  have hD := hSchedProps.2 idx hidx j hj' hji.symm
                  have h1 : u ≠ sv.exh.sched[j].u1 ∧ u ≠ sv.exh.sched[j].u2 := by
                    have hm : u ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_self _ _
                    rcases mem_insert.mp hm with rfl | h2; exact ⟨hD.1, hD.2.1⟩; exact (mem_singleton.mp h2) ▸ ⟨hD.2.2.1, hD.2.2.2.1⟩
                  have h2 : v ≠ sv.exh.sched[j].u1 ∧ v ≠ sv.exh.sched[j].u2 := by
                    have hm : v ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_of_mem (mem_singleton_self _)
                    rcases mem_insert.mp hm with rfl | h2'; exact ⟨hD.1, hD.2.1⟩; exact (mem_singleton.mp h2') ▸ ⟨hD.2.2.1, hD.2.2.2.1⟩
                  exact ⟨h1.1, h1.2, h2.1, h2.2, fun e => hpNotO (e ▸ h1O), fun e => hpNotO (e ▸ h2O)⟩
                · have hd := hDj idx hlenS hji.symm
                  rw [hUnrep] at hd
                  have h1 : u ≠ sched'[j].u1 ∧ u ≠ sched'[j].u2 := by
                    have hm : u ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_self _ _
                    rcases mem_insert.mp hm with rfl | h2; exact ⟨hd.1.symm, hd.2.2.1.symm⟩; exact (mem_singleton.mp h2) ▸ ⟨hd.2.1.symm, hd.2.2.2.symm⟩
                  have h2 : v ≠ sched'[j].u1 ∧ v ≠ sched'[j].u2 := by
                    have hm : v ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_of_mem (mem_singleton_self _)
                    rcases mem_insert.mp hm with rfl | h2'; exact ⟨hd.1.symm, hd.2.2.1.symm⟩; exact (mem_singleton.mp h2') ▸ ⟨hd.2.1.symm, hd.2.2.2.symm⟩
                  exact ⟨h1.1, h1.2, h2.1, h2.2, fun e => hpNotO (e ▸ h1O), fun e => hpNotO (e ▸ h2O)⟩
              ext z; simp only [mem_schedVerts, mem_insert, mem_erase]
              constructor
              · rintro ⟨jt, hjtM, hzj⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hjtM
                have hj' : j < sched'.length := by simpa using hj
                by_cases hji : j = idx
                · subst j; rw [List.getElem_set_self] at hzj
                  rcases hzj with hzEq | hzEq
                  · exact Or.inl hzEq
                  · right; rw [hzEq]; refine ⟨huvNe.symm, it, hUnrep ▸ List.getElem_mem hlenS, ?_⟩
                    have hm : v ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_of_mem (mem_singleton_self _)
                    simpa using hm
                · rw [List.getElem_set_ne (Ne.symm hji)] at hzj
                  right; refine ⟨?_, sched'[j], List.getElem_mem hj', hzj⟩
                  have hD := hDisjIdx j hj' hji
                  rcases hzj with rfl | rfl; exact hD.1.symm; exact hD.2.1.symm
              · rintro (hzEq | ⟨hzu, jt, hjtM, hzj⟩)
                · have hltS : idx < (sched'.set idx { u1 := pNext, u2 := v, c := cEnd }).length := by rw [List.length_set]; exact hlenS
                  have hgetS : (sched'.set idx { u1 := pNext, u2 := v, c := cEnd })[idx]'hltS = { u1 := pNext, u2 := v, c := cEnd } :=
                    List.getElem_set_self hltS
                  exact ⟨{ u1 := pNext, u2 := v, c := cEnd }, by simpa only [hgetS] using List.getElem_mem hltS, Or.inl hzEq⟩
                · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hjtM
                  by_cases hji : j = idx
                  · subst j; rw [hUnrep] at hzj
                    have hzv : z = v := by
                      have hm : z ∈ ({u, v} : Finset (Fin n)) := huvSet ▸ by simpa using hzj
                      exact (mem_insert.mp hm).resolve_left hzu |> mem_singleton.mp
                    have hltS : idx < (sched'.set idx { u1 := pNext, u2 := v, c := cEnd }).length := by rw [List.length_set]; exact hlenS
                    have hgetS : (sched'.set idx { u1 := pNext, u2 := v, c := cEnd })[idx]'hltS = { u1 := pNext, u2 := v, c := cEnd } :=
                      List.getElem_set_self hltS
                    exact ⟨{ u1 := pNext, u2 := v, c := cEnd }, by simpa only [hgetS] using List.getElem_mem hltS, Or.inr hzv⟩
                  · have hltS : j < (sched'.set idx { u1 := pNext, u2 := v, c := cEnd }).length := by rw [List.length_set]; exact hj
                    have hgetS : (sched'.set idx { u1 := pNext, u2 := v, c := cEnd })[j]'hltS = sched'[j]'hj :=
                      List.getElem_set_ne (Ne.symm hji) hltS
                    exact ⟨sched'[j], hgetS ▸ List.getElem_mem hltS, hzj⟩
            have hOfinEq' : (B1.erase u) \ schedVerts (sched'.set idx { u1 := pNext, u2 := v, c := cEnd }) = sv.D.erase y := by
              rw [hVertsSet, ← hOfinEq, hB1erEq]
              ext z; simp only [mem_sdiff, mem_insert, mem_erase]
              by_cases hzp : z = pNext
              · subst z; simp [hpNotO]
              · by_cases hzu : z = u
                · subst z; simp only [hzp, false_or, ne_eq, not_true_eq_false, false_and, false_iff, not_and]
                  intro _ hNot; exfalso; apply hNot; rw [mem_schedVerts]
                  refine ⟨it, hUnrep ▸ List.getElem_mem (by rw [applySteps_length]; exact hidx), ?_⟩
                  have hm : u ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_self _ _
                  simpa using hm
                · simp [hzp, hzu]
            -- Check `hRepO'` on `B1.erase u`!
            have hRepO' : ∀ i (hi : i < sv.exh.sched.length),
                let it0 := sv.exh.sched[i]
                let it0' := (sched'.set idx { u1 := pNext, u2 := v, c := cEnd })[i]'(by rw [List.length_set, applySteps_length]; exact hi)
                it0'.c = it0.c ∧
                ((it0' = it0 ∧ it0.u1 ∈ B1.erase u ∧ it0.u2 ∈ B1.erase u) ∨
                 (it0'.u1 ∈ B1.erase u ∧ it0'.u2 ∈ B1.erase u ∧ it0'.u1 ≠ it0'.u2 ∧ G.Adj it0'.u1 it0'.u2 ∧
                  nbrsIn G (B1.erase u) it0'.u1 = {it0'.u2} ∧ nbrsIn G (B1.erase u) it0'.u2 = {it0'.u1} ∧
                  it0'.u1 ∈ insert pNext (contIns steps) ∧
                  (∀ c' ∈ sv.X0, G.Adj it0'.u1 c' ↔ c' = it0.c) ∧ (∀ c' ∈ sv.X0, G.Adj it0'.u2 c' ↔ c' = it0.c) ∧
                  (nbrsIn G sv.B it0.u1 ⊆ {it0.u2} ∨ nbrsIn G sv.B it0.u2 ⊆ {it0.u1}) ∧
                  (∀ j (hj : j < (sched'.set idx { u1 := pNext, u2 := v, c := cEnd }).length), j ≠ i →
                    it0'.u1 ≠ (sched'.set idx { u1 := pNext, u2 := v, c := cEnd })[j].u1 ∧
                    it0'.u1 ≠ (sched'.set idx { u1 := pNext, u2 := v, c := cEnd })[j].u2 ∧
                    it0'.u2 ≠ (sched'.set idx { u1 := pNext, u2 := v, c := cEnd })[j].u1 ∧
                    it0'.u2 ≠ (sched'.set idx { u1 := pNext, u2 := v, c := cEnd })[j].u2))) := by
              intro i hi
              by_cases hiIdx : i = idx
              · subst i
                simp only [List.getElem_set_self]
                refine ⟨hicEq.symm, Or.inr ⟨mem_erase.mpr ⟨fun e => hpNotO (e ▸ huO), mem_insert_self _ _⟩,
                  mem_erase.mpr ⟨huvNe.symm, mem_insert_of_mem hvO⟩, fun e => hpNotO (e ▸ hvO), hpv,
                  hpIsoO', hvIsoO', mem_insert_self _ _, fun c' hc' => by rw [hicEq]; exact hpUniqueX c' hc',
                  fun c' hc' => by rw [hicEq]; exact hsv c' hc', ?_, fun j hj hji => ?_⟩⟩
                · have hm : u ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_self _ _
                  rcases mem_insert.mp hm with h1 | h2
                  · left; rw [← h1, huNbrB]
                    have hvEq : v = it.u2 := by
                      have hm2 : v ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_of_mem (mem_singleton_self _)
                      exact (mem_insert.mp hm2).resolve_left (h1 ▸ huvNe.symm) |> mem_singleton.mp
                    rw [hvEq]
                  · right; have h1 := mem_singleton.mp h2; rw [← h1, huNbrB]
                    have hvEq : v = it.u1 := by
                      have hm2 : v ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_of_mem (mem_singleton_self _)
                      rcases mem_insert.mp hm2 with h' | h''; exact h'; exact (huvNe (h1.trans (mem_singleton.mp h'').symm)).elim
                    rw [hvEq]
                · rw [List.getElem_set_ne (Ne.symm hji)]
                  have hj' : j < sv.exh.sched.length := by rw [List.length_set, applySteps_length] at hj; exact hj
                  have hjS : j < sched'.length := by rw [applySteps_length]; exact hj'
                  rcases (hRepO j hj').2 with ⟨hEq, h1O, h2O⟩ | ⟨h1O, h2O, _, _, _, _, _, _, _, _, hDj⟩
                  · rw [hEq]
                    have hD := hSchedProps.2 idx hidx j hj' hji.symm
                    have hvNe : v ≠ sv.exh.sched[j].u1 ∧ v ≠ sv.exh.sched[j].u2 := by
                      have hm : v ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_of_mem (mem_singleton_self _)
                      rcases mem_insert.mp hm with rfl | h2'; exact ⟨hD.1, hD.2.1⟩; exact (mem_singleton.mp h2') ▸ ⟨hD.2.2.1, hD.2.2.2.1⟩
                    exact ⟨fun e => hpNotO (e ▸ h1O), fun e => hpNotO (e ▸ h2O), hvNe.1, hvNe.2⟩
                  · have hd := hDj idx (by rw [applySteps_length]; exact hidx) hji.symm
                    rw [hUnrep] at hd
                    have hvNe : v ≠ (sched'[j]'hjS).u1 ∧ v ≠ (sched'[j]'hjS).u2 := by
                      have hm : v ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_of_mem (mem_singleton_self _)
                      rcases mem_insert.mp hm with rfl | h2'; exact ⟨hd.1.symm, hd.2.2.1.symm⟩; exact (mem_singleton.mp h2') ▸ ⟨hd.2.1.symm, hd.2.2.2.symm⟩
                    exact ⟨fun e => hpNotO (e ▸ h1O), fun e => hpNotO (e ▸ h2O), hvNe.1, hvNe.2⟩
              · simp only [List.getElem_set_ne (Ne.symm hiIdx)]
                have hiS : i < sched'.length := by rw [applySteps_length]; exact hi
                obtain ⟨hcEq, hCase⟩ := hRepO i hi
                refine ⟨hcEq, ?_⟩
                rcases hCase with ⟨hEq, h1O, h2O⟩ | ⟨h1O, h2O, hne', h12', hIso1, hIso2, h1Cont, hs1', hs2', hOld, hDisj⟩
                · left
                  have hD := hSchedProps.2 idx hidx i hi (Ne.symm hiIdx)
                  have hNeU : sv.exh.sched[i].u1 ≠ u ∧ sv.exh.sched[i].u2 ≠ u := by
                    have hm : u ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_self _ _
                    rcases mem_insert.mp hm with rfl | h2'; exact ⟨hD.1.symm, hD.2.1.symm⟩; exact (mem_singleton.mp h2') ▸ ⟨hD.2.2.1.symm, hD.2.2.2.1.symm⟩
                  exact ⟨hEq, mem_erase.mpr ⟨hNeU.1, mem_insert_of_mem h1O⟩, mem_erase.mpr ⟨hNeU.2, mem_insert_of_mem h2O⟩⟩
                · right
                  have hd := hDisj idx (by rw [applySteps_length]; exact hidx) (Ne.symm hiIdx)
                  rw [hUnrep] at hd
                  have hNeUV : (sched'[i]'hiS).u1 ≠ u ∧ (sched'[i]'hiS).u2 ≠ u ∧ (sched'[i]'hiS).u1 ≠ v ∧ (sched'[i]'hiS).u2 ≠ v := by
                    have hmu : u ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_self _ _
                    have hmv : v ∈ ({it.u1, it.u2} : Finset (Fin n)) := huvSet ▸ mem_insert_of_mem (mem_singleton_self _)
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · rcases mem_insert.mp hmu with rfl | h'; exact hd.1; exact (mem_singleton.mp h') ▸ hd.2.1
                    · rcases mem_insert.mp hmu with rfl | h'; exact hd.2.2.1; exact (mem_singleton.mp h') ▸ hd.2.2.2
                    · rcases mem_insert.mp hmv with rfl | h'; exact hd.1; exact (mem_singleton.mp h') ▸ hd.2.1
                    · rcases mem_insert.mp hmv with rfl | h'; exact hd.2.2.1; exact (mem_singleton.mp h') ▸ hd.2.2.2
                  -- Neither `sched'[i].u1` nor `sched'[i].u2` can be adjacent to `pNext`, since `Q = {pNext, u, v}` is closed in `B1`!
                  have hNotP : ¬ G.Adj pNext (sched'[i]'hiS).u1 ∧ ¬ G.Adj pNext (sched'[i]'hiS).u2 := by
                    refine ⟨fun h => ?_, fun h => ?_⟩
                    · have hQ := hQclosed pNext (mem_insert_self pNext K) (sched'[i]'hiS).u1 (mem_insert_of_mem h1O) h
                      rw [hKeq, ← huvSet] at hQ
                      rcases mem_insert.mp hQ with h' | h'
                      · exact hpNotO (h' ▸ h1O)
                      · rcases mem_insert.mp h' with h1 | h2; exact hNeUV.1 h1; exact hNeUV.2.2.1 (mem_singleton.mp h2)
                    · have hQ := hQclosed pNext (mem_insert_self pNext K) (sched'[i]'hiS).u2 (mem_insert_of_mem h2O) h
                      rw [hKeq, ← huvSet] at hQ
                      rcases mem_insert.mp hQ with h' | h'
                      · exact hpNotO (h' ▸ h2O)
                      · rcases mem_insert.mp h' with h1 | h2; exact hNeUV.2.1 h1; exact hNeUV.2.2.2 (mem_singleton.mp h2)
                  have hIsoKeep : ∀ a b, a ∈ O → b ∈ O → a ≠ u → b ≠ u → ¬ G.Adj pNext a →
                      nbrsIn G O a = {b} → nbrsIn G (B1.erase u) a = {b} := by
                    intro a b _ hb _ hbu hpa hIso
                    ext z; simp only [B1, mem_nbrsIn, mem_erase, mem_insert, mem_singleton]
                    constructor
                    · rintro ⟨⟨_, rfl | hzO⟩, haz⟩
                      · exact (hpa haz.symm).elim
                      · exact mem_singleton.mp (hIso ▸ (mem_nbrsIn G).mpr ⟨hzO, haz⟩)
                    · intro hz; rw [hz]
                      exact ⟨⟨hbu, Or.inr hb⟩, ((mem_nbrsIn G).mp (hIso.symm ▸ mem_singleton_self b)).2⟩
                  refine ⟨mem_erase.mpr ⟨hNeUV.1, mem_insert_of_mem h1O⟩, mem_erase.mpr ⟨hNeUV.2.1, mem_insert_of_mem h2O⟩,
                    hne', h12', hIsoKeep _ _ h1O h2O hNeUV.1 hNeUV.2.1 hNotP.1 hIso1,
                    hIsoKeep _ _ h2O h1O hNeUV.2.1 hNeUV.1 hNotP.2 hIso2, mem_insert_of_mem h1Cont, hs1', hs2', hOld,
                    fun j hj hji => ?_⟩
                  by_cases hjIdx : j = idx
                  · subst j; simp only [List.getElem_set_self]
                    exact ⟨fun e => hpNotO (e ▸ h1O), hNeUV.2.2.1, fun e => hpNotO (e ▸ h2O), hNeUV.2.2.2⟩
                  · rw [List.getElem_set_ne (Ne.symm hjIdx)]; exact hDisj j (by simpa using hj) hji
            have hpNext'Sort : (nbrsIn G (colorClassOn (V \ B1) c1 H) u).sort (· ≤ ·) = [pNext'] := by
              rw [huNbrH1]; simp
            rw [hpNext'Sort]; dsimp only
            refine ih steps' c1 pNext' (by simp [steps']; omega) hVal' ?_
            dsimp only
            rw [hB', hH', hLast', hO', hCont']
            exact ⟨notMem_erase u B1, st1, ht1 (sv.env.hHs hH) htCur hHleaf, hBipO',
              fun x hx => (degIn_mono G (erase_subset u B1) x).trans (hdegB1 x (mem_of_mem_erase hx)),
              hOther1, hH1form, hH1form ▸ hMovKeep1,
              mem_sdiff.mpr ⟨hpNext'H0, hpNext'NotIns⟩, hH1form ▸ huNbrH1,
              fun j hj hj1 => by
                have hjeq : j = steps.length := by simp [steps'] at hj1; omega
                have hget : steps'[j] = stNew := by simp [steps', hjeq]
                rw [hget]; exact ⟨huNbrH0, hpNeP'⟩,
              fun h => by simp [steps'] at h, hCdegO', by rw [hSched']; exact hOfinEq',
              fun i hi => by simp only [hSched']; exact hRepO' i hi⟩

/-! ### 3. Lemma 9.10 (`lem:collision`): Disjointness, Simultaneous Exit, and Degree-1 Shared Endpoint -/

set_option maxHeartbeats 1200000 in
/-- **Lemma 9.10 (`lem:collision`), Part 1**: For one helper `H`, two distinct roots `y1 ≠ y2`
have disjoint replaced schedule indices, disjoint continuing insertions, disjoint departures,
and no endpoint can be a continuing insertion of any request. -/
theorem collision_disjoint {V : Finset (Fin n)} {A : Finset (Fin r)}
    (sv : SavedTwo G V A s) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    {H : Fin r} {y1 y2 : Fin n}
    (r1 : ReqReport G sv H y1) (r2 : ReqReport G sv H y2) (hne : y1 ≠ y2) :
    Disjoint (repIdxs r1.steps) (repIdxs r2.steps) ∧
    Disjoint (contIns r1.steps) (contIns r2.steps) ∧
    Disjoint (deps y1 r1.steps) (deps y2 r2.steps) ∧
    r1.pEnd ∉ contIns r2.steps ∧ r2.pEnd ∉ contIns r1.steps := by
  have hSchedProps := sched_items_disjoint_and_notC G sv hd
  set H0 := colorClassOn sv.U0 sv.env.c H
  -- No endpoint equals any continuing insertion (endpoints hit `sv.C`, continuing insertions miss `sv.C`)!
  have hEndNotCont : ∀ {yA yB : Fin n} (rA : ReqReport G sv H yA) (rB : ReqReport G sv H yB),
      rA.pEnd ∉ contIns rB.steps := by
    intro yA yB rA rB hmem
    obtain ⟨st, hst, hpeq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
    have hSj := rB.hValid.hSteps j hj
    obtain ⟨c', hc'Mem⟩ : (nbrsIn G sv.C rA.pEnd).Nonempty := card_pos.mp (by have := rA.hpEndHitC; unfold degIn at this; omega)
    obtain ⟨hc'C, hpc'⟩ := (mem_nbrsIn G).mp hc'Mem
    have hEq := (hSj.2.2.2.2.1 c' (sv.exh.hCsub hc'C)).mp (hpeq ▸ hpc')
    exact (mem_sdiff.mp hSj.2.2.2.1).2 (hEq ▸ hc'C)
  -- Helper: if two steps `j1` in `r1` and `j2` in `r2` have the SAME `idx`, then `y1 = y2` (contradicting `hne`)!
  have hNoSameIdx : ∀ (m : ℕ) (j1 : ℕ) (hj1 : j1 < r1.steps.length) (j2 : ℕ) (hj2 : j2 < r2.steps.length),
      j1 + j2 ≤ m → r1.steps[j1].idx = r2.steps[j2].idx → False := by
    intro m
    induction m with
    | zero =>
      intro j1 hj1 j2 hj2 hsum hIdxEq
      have hj1z : j1 = 0 := by omega
      have hj2z : j2 = 0 := by omega
      subst j1; subst j2
      have hS1 := r1.hValid.hSteps 0 hj1
      have hS2 := r2.hValid.hSteps 0 hj2
      have hSchedEq : sv.exh.sched[r1.steps[0].idx]'(r1.hValid.hIdxLt 0 hj1) =
          sv.exh.sched[r2.steps[0].idx]'(r2.hValid.hIdxLt 0 hj2) := by congr 1
      -- Step 1: prove `r1.steps[0].p = r2.steps[0].p`!
      have hpEq : r1.steps[0].p = r2.steps[0].p := by
        by_contra hpNe
        have h1uIn2 : r1.steps[0].u ∈ ({r2.steps[0].u, r2.steps[0].v} : Finset (Fin n)) := by
          rw [hS2.2.2.2.2.2.1, ← hSchedEq, ← hS1.2.2.2.2.2.1]; exact mem_insert_self _ _
        have h2pAdj1u : G.Adj r1.steps[0].u r2.steps[0].p := by
          rcases mem_insert.mp h1uIn2 with h | h
          · exact h ▸ hS2.2.2.2.2.2.2.2.1.symm
          · exact (mem_singleton.mp h) ▸ hS2.2.2.2.2.2.2.2.2.1.symm
        have h2pH0 : r2.steps[0].p ∈ H0 := (mem_sdiff.mp hS2.2.1).1
        by_cases h1last : 0 + 1 < r1.steps.length
        · have hNbr := (hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h1last).1
          have hmem : r2.steps[0].p ∈ ({r1.steps[0].p, r1.steps[1].p} : Finset (Fin n)) :=
            hNbr ▸ (mem_nbrsIn G).mpr ⟨h2pH0, h2pAdj1u⟩
          have hpEqNext : r2.steps[0].p = r1.steps[1].p := (mem_insert.mp hmem).resolve_left (Ne.symm hpNe) |> mem_singleton.mp
          have hS1n := r1.hValid.hSteps 1 h1last
          have hcEq : r1.steps[1].c = r2.steps[0].c :=
            (hS2.2.2.2.2.1 r1.steps[1].c (mem_sdiff.mp hS1n.2.2.2.1).1).mp (hpEqNext ▸ (hS1n.2.2.2.2.1 r1.steps[1].c (mem_sdiff.mp hS1n.2.2.2.1).1).mpr rfl)
          have hIdxEq' : r1.steps[1].idx = r1.steps[0].idx := by
            by_contra hneI
            have hCne := (hSchedProps.2 r1.steps[1].idx hS1n.1 r1.steps[0].idx hS1.1 hneI).2.2.2.2
            exact hCne (hS1n.2.2.1.symm.trans (hcEq.trans (by rw [hS2.2.2.1, ← hSchedEq, ← hS1.2.2.1])))
          have hNodup := List.nodup_iff_injective_getElem.mp r1.hValid.hIdxNodup
          have hInj := hNodup (a₁ := ⟨1, by simpa using h1last⟩) (a₂ := ⟨0, by simpa using hj1⟩) (by simpa using hIdxEq')
          have := congrArg Fin.val hInj; dsimp only at this; omega
        · have hNbr := (r1.hLastNbrH 0 hj1 (by omega)).1
          have hmem : r2.steps[0].p ∈ ({r1.steps[0].p, r1.pEnd} : Finset (Fin n)) :=
            hNbr ▸ (mem_nbrsIn G).mpr ⟨h2pH0, h2pAdj1u⟩
          have hpEqEnd : r2.steps[0].p = r1.pEnd := (mem_insert.mp hmem).resolve_left (Ne.symm hpNe) |> mem_singleton.mp
          exact hEndNotCont r1 r2 (hpEqEnd ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨r2.steps[0], List.getElem_mem hj2, rfl⟩))
      -- Step 2: `nbrsIn G sv.B p = {y1, u1, v1} = {y2, u2, v2}` with `{u1, v1} = {u2, v2}` → `y1 = y2`!
      have hEqSet : ({y1, r1.steps[0].u, r1.steps[0].v} : Finset (Fin n)) = {y2, r2.steps[0].u, r2.steps[0].v} := by
        have h1 := hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 := hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        dsimp only [prevDepAt] at h1 h2; rw [← h1, hpEq, h2]
      have hy1Mem : y1 ∈ ({y2, r2.steps[0].u, r2.steps[0].v} : Finset (Fin n)) := hEqSet ▸ mem_insert_self _ _
      rcases mem_insert.mp hy1Mem with hyEq | hUV
      · exact hne hyEq
      · rw [hS2.2.2.2.2.2.1] at hUV
        rcases mem_insert.mp hUV with h1 | h2
        · exact (mem_sdiff.mp (hSchedProps.1 r2.steps[0].idx hS2.1).1).2 (h1 ▸ r1.hValid.hyD)
        · exact (mem_sdiff.mp (hSchedProps.1 r2.steps[0].idx hS2.1).2.1).2 ((mem_singleton.mp h2) ▸ r1.hValid.hyD)
    | succ m ih =>
      intro j1 hj1 j2 hj2 hsum hIdxEq
      have hS1 := r1.hValid.hSteps j1 hj1
      have hS2 := r2.hValid.hSteps j2 hj2
      have hSchedEq : sv.exh.sched[r1.steps[j1].idx]'(r1.hValid.hIdxLt j1 hj1) =
          sv.exh.sched[r2.steps[j2].idx]'(r2.hValid.hIdxLt j2 hj2) := by congr 1
      -- Step 1: prove `r1.steps[j1].p = r2.steps[j2].p`!
      have hpEq : r1.steps[j1].p = r2.steps[j2].p := by
        by_contra hpNe
        have h1uIn2 : r1.steps[j1].u ∈ ({r2.steps[j2].u, r2.steps[j2].v} : Finset (Fin n)) := by
          rw [hS2.2.2.2.2.2.1, ← hSchedEq, ← hS1.2.2.2.2.2.1]; exact mem_insert_self _ _
        have h2pAdj1u : G.Adj r1.steps[j1].u r2.steps[j2].p := by
          rcases mem_insert.mp h1uIn2 with h | h
          · exact h ▸ hS2.2.2.2.2.2.2.2.1.symm
          · exact (mem_singleton.mp h) ▸ hS2.2.2.2.2.2.2.2.2.1.symm
        have h2pH0 : r2.steps[j2].p ∈ H0 := (mem_sdiff.mp hS2.2.1).1
        by_cases h1last : j1 + 1 < r1.steps.length
        · have hNbr := (hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h1last).1
          have hmem : r2.steps[j2].p ∈ ({r1.steps[j1].p, r1.steps[j1 + 1].p} : Finset (Fin n)) :=
            hNbr ▸ (mem_nbrsIn G).mpr ⟨h2pH0, h2pAdj1u⟩
          have hpEqNext : r2.steps[j2].p = r1.steps[j1 + 1].p := (mem_insert.mp hmem).resolve_left (Ne.symm hpNe) |> mem_singleton.mp
          have hS1n := r1.hValid.hSteps (j1 + 1) h1last
          have hcEq : r1.steps[j1 + 1].c = r2.steps[j2].c :=
            (hS2.2.2.2.2.1 r1.steps[j1 + 1].c (mem_sdiff.mp hS1n.2.2.2.1).1).mp (hpEqNext ▸ (hS1n.2.2.2.2.1 r1.steps[j1 + 1].c (mem_sdiff.mp hS1n.2.2.2.1).1).mpr rfl)
          have hIdxEq' : r1.steps[j1 + 1].idx = r1.steps[j1].idx := by
            by_contra hneI
            have hCne := (hSchedProps.2 r1.steps[j1 + 1].idx hS1n.1 r1.steps[j1].idx hS1.1 hneI).2.2.2.2
            exact hCne (hS1n.2.2.1.symm.trans (hcEq.trans (by rw [hS2.2.2.1, ← hSchedEq, ← hS1.2.2.1])))
          have hNodup := List.nodup_iff_injective_getElem.mp r1.hValid.hIdxNodup
          have hInj := hNodup (a₁ := ⟨j1 + 1, by simpa using h1last⟩) (a₂ := ⟨j1, by simpa using hj1⟩) (by simpa using hIdxEq')
          have := congrArg Fin.val hInj; dsimp only at this; omega
        · have hNbr := (r1.hLastNbrH j1 hj1 (by omega)).1
          have hmem : r2.steps[j2].p ∈ ({r1.steps[j1].p, r1.pEnd} : Finset (Fin n)) :=
            hNbr ▸ (mem_nbrsIn G).mpr ⟨h2pH0, h2pAdj1u⟩
          have hpEqEnd : r2.steps[j2].p = r1.pEnd := (mem_insert.mp hmem).resolve_left (Ne.symm hpNe) |> mem_singleton.mp
          exact hEndNotCont r1 r2 (hpEqEnd ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨r2.steps[j2], List.getElem_mem hj2, rfl⟩))
      -- Step 2: `prevDepAt y1 r1.steps j1 = prevDepAt y2 r2.steps j2`!
      have hEqSet : ({prevDepAt y1 r1.steps j1, r1.steps[j1].u, r1.steps[j1].v} : Finset (Fin n)) =
          {prevDepAt y2 r2.steps j2, r2.steps[j2].u, r2.steps[j2].v} := by
        rw [← hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpEq, hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hPrevNotPair : prevDepAt y1 r1.steps j1 ∉ ({r2.steps[j2].u, r2.steps[j2].v} : Finset (Fin n)) := by
        rw [hS2.2.2.2.2.2.1, ← hSchedEq, ← hS1.2.2.2.2.2.1]
        cases j1 with
        | zero =>
          dsimp only [prevDepAt]; rw [hS1.2.2.2.2.2.1]; intro hm
          rcases mem_insert.mp hm with h1 | h2
          · exact (mem_sdiff.mp (hSchedProps.1 r1.steps[0].idx hS1.1).1).2 (h1 ▸ r1.hValid.hyD)
          · exact (mem_sdiff.mp (hSchedProps.1 r1.steps[0].idx hS1.1).2.1).2 ((mem_singleton.mp h2) ▸ r1.hValid.hyD)
        | succ k1 =>
          simp only [prevDepAt, show k1 < r1.steps.length from by omega, ↓reduceDIte]
          have hD := (r1.hValid.hSteps k1 (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k1 + 1) hj1 (by omega)
          simp only [mem_insert, mem_singleton]; push Not; exact ⟨hD.1, hD.2.1⟩
      have hPrevEq : prevDepAt y1 r1.steps j1 = prevDepAt y2 r2.steps j2 := by
        have hm : prevDepAt y1 r1.steps j1 ∈ ({prevDepAt y2 r2.steps j2, r2.steps[j2].u, r2.steps[j2].v} : Finset (Fin n)) :=
          hEqSet ▸ mem_insert_self _ _
        exact (mem_insert.mp hm).resolve_right hPrevNotPair
      -- Step 3: match `(j1, j2)`!
      cases j1 with
      | zero =>
        cases j2 with
        | zero => exact hne hPrevEq
        | succ k2 =>
          simp only [prevDepAt, show k2 < r2.steps.length from by omega, ↓reduceDIte] at hPrevEq
          have hSk2 := r2.hValid.hSteps k2 (by omega)
          have hm : y1 ∈ ({sv.exh.sched[r2.steps[k2].idx].u1, sv.exh.sched[r2.steps[k2].idx].u2} : Finset (Fin n)) :=
            hSk2.2.2.2.2.2.1 ▸ hPrevEq ▸ mem_insert_self _ _
          rcases mem_insert.mp hm with h1 | h2
          · exact (mem_sdiff.mp (hSchedProps.1 r2.steps[k2].idx hSk2.1).1).2 (h1 ▸ r1.hValid.hyD)
          · exact (mem_sdiff.mp (hSchedProps.1 r2.steps[k2].idx hSk2.1).2.1).2 ((mem_singleton.mp h2) ▸ r1.hValid.hyD)
      | succ k1 =>
        cases j2 with
        | zero =>
          simp only [prevDepAt, show k1 < r1.steps.length from by omega, ↓reduceDIte] at hPrevEq
          have hSk1 := r1.hValid.hSteps k1 (by omega)
          have hm : y2 ∈ ({sv.exh.sched[r1.steps[k1].idx].u1, sv.exh.sched[r1.steps[k1].idx].u2} : Finset (Fin n)) :=
            hSk1.2.2.2.2.2.1 ▸ hPrevEq.symm ▸ mem_insert_self _ _
          rcases mem_insert.mp hm with h1 | h2
          · exact (mem_sdiff.mp (hSchedProps.1 r1.steps[k1].idx hSk1.1).1).2 (h1 ▸ r2.hValid.hyD)
          · exact (mem_sdiff.mp (hSchedProps.1 r1.steps[k1].idx hSk1.1).2.1).2 ((mem_singleton.mp h2) ▸ r2.hValid.hyD)
        | succ k2 =>
          simp only [prevDepAt, show k1 < r1.steps.length from by omega, show k2 < r2.steps.length from by omega, ↓reduceDIte] at hPrevEq
          have hSk1 := r1.hValid.hSteps k1 (by omega)
          have hSk2 := r2.hValid.hSteps k2 (by omega)
          have hIdxK : r1.steps[k1].idx = r2.steps[k2].idx := by
            by_contra hneI
            have hD := hSchedProps.2 r1.steps[k1].idx hSk1.1 r2.steps[k2].idx hSk2.1 hneI
            have hm1 : r1.steps[k1].u ∈ ({sv.exh.sched[r1.steps[k1].idx].u1, sv.exh.sched[r1.steps[k1].idx].u2} : Finset (Fin n)) :=
              hSk1.2.2.2.2.2.1 ▸ mem_insert_self _ _
            have hm2 : r1.steps[k1].u ∈ ({sv.exh.sched[r2.steps[k2].idx].u1, sv.exh.sched[r2.steps[k2].idx].u2} : Finset (Fin n)) :=
              hSk2.2.2.2.2.2.1 ▸ hPrevEq ▸ mem_insert_self _ _
            rcases mem_insert.mp hm1 with ha | ha2 <;> rcases mem_insert.mp hm2 with hb | hb2
            · exact hD.1 (ha.symm.trans hb)
            · exact hD.2.1 (ha.symm.trans (mem_singleton.mp hb2))
            · exact hD.2.2.1 ((mem_singleton.mp ha2).symm.trans hb)
            · exact hD.2.2.2.1 ((mem_singleton.mp ha2).symm.trans (mem_singleton.mp hb2))
          exact ih k1 (by omega) k2 (by omega) (by omega) hIdxK
  -- Now deduce all 5 disjointness statements cleanly!
  have hDisjIdx : Disjoint (repIdxs r1.steps) (repIdxs r2.steps) :=
    Finset.disjoint_left.mpr fun idx h1 h2 => by
      obtain ⟨st1, hst1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      obtain ⟨j1, hj1, rfl⟩ := List.getElem_of_mem hst1
      obtain ⟨st2, hst2, hIdxEq⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
      obtain ⟨j2, hj2, rfl⟩ := List.getElem_of_mem hst2
      exact hNoSameIdx (j1 + j2) j1 hj1 j2 hj2 le_rfl hIdxEq.symm
  have hDisjCont : Disjoint (contIns r1.steps) (contIns r2.steps) :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      obtain ⟨st1, hst1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      obtain ⟨j1, hj1, rfl⟩ := List.getElem_of_mem hst1
      obtain ⟨st2, hst2, hpEq⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
      obtain ⟨j2, hj2, rfl⟩ := List.getElem_of_mem hst2
      have hS1 := r1.hValid.hSteps j1 hj1; have hS2 := r2.hValid.hSteps j2 hj2
      have hcEq : r1.steps[j1].c = r2.steps[j2].c :=
        (hS2.2.2.2.2.1 r1.steps[j1].c (mem_sdiff.mp hS1.2.2.2.1).1).mp (hpEq ▸ (hS1.2.2.2.2.1 r1.steps[j1].c (mem_sdiff.mp hS1.2.2.2.1).1).mpr rfl)
      have hIdxEq : r1.steps[j1].idx = r2.steps[j2].idx := by
        by_contra hneI
        exact (hSchedProps.2 r1.steps[j1].idx hS1.1 r2.steps[j2].idx hS2.1 hneI).2.2.2.2
          (hS1.2.2.1.symm.trans (hcEq.trans hS2.2.2.1))
      exact hNoSameIdx (j1 + j2) j1 hj1 j2 hj2 le_rfl hIdxEq
  have hDisjDeps : Disjoint (deps y1 r1.steps) (deps y2 r2.steps) :=
    Finset.disjoint_left.mpr fun d h1 h2 => by
      rcases mem_insert.mp h1 with hd1Eq | hd1 <;> rcases mem_insert.mp h2 with hyEq | hd2
      · exact hne (hd1Eq.symm.trans hyEq)
      · obtain ⟨st2, hst2, hdEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd2)
        obtain ⟨j2, hj2, rfl⟩ := List.getElem_of_mem hst2
        have hS2 := r2.hValid.hSteps j2 hj2
        have hm : r2.steps[j2].u ∈ ({sv.exh.sched[r2.steps[j2].idx].u1, sv.exh.sched[r2.steps[j2].idx].u2} : Finset (Fin n)) :=
          hS2.2.2.2.2.2.1 ▸ mem_insert_self _ _
        rw [hdEq, hd1Eq] at hm
        rcases mem_insert.mp hm with ha | hb
        · exact (mem_sdiff.mp (hSchedProps.1 r2.steps[j2].idx hS2.1).1).2 (ha ▸ r1.hValid.hyD)
        · exact (mem_sdiff.mp (hSchedProps.1 r2.steps[j2].idx hS2.1).2.1).2 ((mem_singleton.mp hb) ▸ r1.hValid.hyD)
      · obtain ⟨st1, hst1, hdEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd1)
        obtain ⟨j1, hj1, rfl⟩ := List.getElem_of_mem hst1
        have hS1 := r1.hValid.hSteps j1 hj1
        have hm : r1.steps[j1].u ∈ ({sv.exh.sched[r1.steps[j1].idx].u1, sv.exh.sched[r1.steps[j1].idx].u2} : Finset (Fin n)) :=
          hS1.2.2.2.2.2.1 ▸ mem_insert_self _ _
        rw [hdEq, hyEq] at hm
        rcases mem_insert.mp hm with ha | hb
        · exact (mem_sdiff.mp (hSchedProps.1 r1.steps[j1].idx hS1.1).1).2 (ha ▸ r2.hValid.hyD)
        · exact (mem_sdiff.mp (hSchedProps.1 r1.steps[j1].idx hS1.1).2.1).2 ((mem_singleton.mp hb) ▸ r2.hValid.hyD)
      · obtain ⟨st1, hst1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd1)
        obtain ⟨j1, hj1, rfl⟩ := List.getElem_of_mem hst1
        obtain ⟨st2, hst2, hdEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd2)
        obtain ⟨j2, hj2, rfl⟩ := List.getElem_of_mem hst2
        have hS1 := r1.hValid.hSteps j1 hj1; have hS2 := r2.hValid.hSteps j2 hj2
        have hIdxEq : r1.steps[j1].idx = r2.steps[j2].idx := by
          by_contra hneI
          have hD := hSchedProps.2 r1.steps[j1].idx hS1.1 r2.steps[j2].idx hS2.1 hneI
          have hm1 : r1.steps[j1].u ∈ ({sv.exh.sched[r1.steps[j1].idx].u1, sv.exh.sched[r1.steps[j1].idx].u2} : Finset (Fin n)) :=
            hS1.2.2.2.2.2.1 ▸ mem_insert_self _ _
          have hm2 : r2.steps[j2].u ∈ ({sv.exh.sched[r2.steps[j2].idx].u1, sv.exh.sched[r2.steps[j2].idx].u2} : Finset (Fin n)) :=
            hS2.2.2.2.2.2.1 ▸ mem_insert_self _ _
          rw [hdEq] at hm2
          rcases mem_insert.mp hm1 with ha | ha2 <;> rcases mem_insert.mp hm2 with hb | hb2
          · exact hD.1 (ha.symm.trans hb)
          · exact hD.2.1 (ha.symm.trans (mem_singleton.mp hb2))
          · exact hD.2.2.1 ((mem_singleton.mp ha2).symm.trans hb)
          · exact hD.2.2.2.1 ((mem_singleton.mp ha2).symm.trans (mem_singleton.mp hb2))
        exact hNoSameIdx (j1 + j2) j1 hj1 j2 hj2 le_rfl hIdxEq
  exact ⟨hDisjIdx, hDisjCont, hDisjDeps, hEndNotCont r1 r2, hEndNotCont r2 r1⟩

def treePathReq (t : Tree r) (S : Fin r) : ℕ → Fin r → Finset (Fin r)
  | 0, z => {z}
  | fuel + 1, z => if z = S then {S} else insert z (treePathReq t S fuel (t.parent z))

private lemma treePathReq_spec {A : Finset (Fin r)} {S : Fin r} {E : Fin r → Fin r → Prop}
    {t : Tree r} (ht : Valid A S E t) :
    ∀ (fuel : ℕ) (z : Fin r), z ∈ A → t.rank z ≤ fuel →
      z ∈ treePathReq t S fuel z ∧ S ∈ treePathReq t S fuel z ∧
      treePathReq t S fuel z ⊆ A ∧
      (∀ w ∈ (treePathReq t S fuel z).erase S,
        t.parent w ∈ treePathReq t S fuel z ∧ E w (t.parent w) ∧ t.rank (t.parent w) < t.rank w) ∧
      (∀ w ∈ treePathReq t S fuel z, t.rank w ≤ t.rank z) := by
  intro fuel
  induction fuel with
  | zero =>
    intro z hzA hrk
    have hzS : z = S := by
      by_contra hne
      have := root_rank_lt ht z (mem_erase.mpr ⟨hne, hzA⟩); omega
    subst z; simp [treePathReq, ht.1]
  | succ fuel ih =>
    intro z hzA hrk
    unfold treePathReq
    by_cases hzS : z = S
    · subst z; rw [ite_eq_left rfl]; simp [ht.1]
    · rw [ite_eq_right hzS]
      obtain ⟨hpA, hEz, hlt⟩ := ht.2 z (mem_erase.mpr ⟨hzS, hzA⟩)
      obtain ⟨hpIn, hSIn, hsub, hpar, hrk'⟩ := ih (t.parent z) hpA (by omega)
      refine ⟨mem_insert_self z _, mem_insert_of_mem hSIn, insert_subset hzA hsub, ?_, ?_⟩
      · intro w hw
        obtain ⟨hwS, hwIns⟩ := mem_erase.mp hw
        rcases mem_insert.mp hwIns with rfl | hwP
        · exact ⟨mem_insert_of_mem hpIn, hEz, hlt⟩
        · obtain ⟨h1, h2, h3⟩ := hpar w (mem_erase.mpr ⟨hwS, hwP⟩)
          exact ⟨mem_insert_of_mem h1, h2, h3⟩
      · intro w hw
        rcases mem_insert.mp hw with rfl | hwP; exact le_rfl; exact (hrk' w hwP).trans (by omega)

/-- Computable Lemma 9.10 Part 2 simultaneous nonadjacent-collision exit (`collision_nonadj_exit_fn`). -/
def collision_nonadj_exit_fn (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (H : Fin r) (y1 y2 : Fin n) (rd1 rd2 : ReqReportData n r) : PhaseExit n r :=
  let C12 := contIns rd1.steps ∪ contIns rd2.steps
  let D12 := deps y1 rd1.steps ∪ deps y2 rd2.steps
  let Bsmall := insert rd1.pEnd ((sd.B \ D12) ∪ C12)
  let cBig : Fin n → Fin r := fun x => if x ∈ D12 then H else sd.hs.c x
  let tX := sd.hs.treeOf sd.hs.X
  let Q := tX.parent H
  let U0 := sd.U0 V
  match CompUtil.findFinset (colorClassOn U0 sd.hs.c H)
      (fun z => ∀ y ∈ colorClassOn U0 sd.hs.c Q, ¬ G.Adj z y) with
  | none => .equal sd.hs.c
  | some mH =>
    let cMid :=
      if Q = sd.hs.S then cBig
      else
        let Ppath := treePathReq tX sd.hs.S (tX.rank Q) Q
        let Usub := (V \ Bsmall).filter (fun x => cBig x ∈ Ppath)
        let cSub := (shiftAlongTree_fn G Usub sd.hs.S tX Q cBig).1
        fun x => if x ∈ Usub then cSub x else cBig x
    let c2 := Function.update cMid mH Q
    .equal (mergeColor Bsmall A hB c2 (balanceTwo G Bsmall s))

set_option maxHeartbeats 2800000 in
theorem collision_nonadj_exit_fn_spec {V : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {sd : SavedTwoData n r} {H : Fin r} {y1 y2 : Fin n} {rd1 rd2 : ReqReportData n r}
    (sv : SavedTwo G V A s) (hval : sd.Valid G V A s) (hSync : SavedTwoSync G sv sd)
    (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (r1 : ReqReport G sv H y1) (r2 : ReqReport G sv H y2)
    (hR1 : ReqReportSync G r1 rd1) (hR2 : ReqReportSync G r2 rd2)
    (hne : y1 ≠ y2) (hnonadj : ¬ G.Adj y1 y2) (hSameEnd : r1.pEnd = r2.pEnd) :
    (collision_nonadj_exit_fn G s V A hB sd H y1 y2 rd1 rd2).Valid G V A s := by
  have hH : H ∈ sv.env.Hs := r1.hValid.hH
  have hHA : H ∈ A := mem_of_mem_erase (sv.env.hHs hH)
  have hHneS : H ≠ sv.env.S := (mem_erase.mp (sv.env.hHs hH)).1
  set H0 := colorClassOn sv.U0 sv.env.c H
  set p := r1.pEnd
  have hDisjBH0 : Disjoint sv.B H0 :=
    Finset.disjoint_left.mpr fun x hxB hxH => (mem_sdiff.mp (mem_filter.mp hxH).1).2 hxB
  have hSchedProps := sched_items_disjoint_and_notC G sv hd
  have hSt0 : TwoState G sv.B sv.X0 sv.M s :=
    twoState_of_phase G sv.env.st hd sv.env.hX (sv.env.hStruct.1 rfl)
  obtain ⟨hDisjIdx, hDisjCont, hDisjDeps, hpNotC2, _⟩ := collision_disjoint G sv hd r1 r2 hne
  set C12 := contIns r1.steps ∪ contIns r2.steps
  set D12 := deps y1 r1.steps ∪ deps y2 r2.steps
  have hpNotC12 : p ∉ C12 := fun h => by
    rcases mem_union.mp h with h1 | h2; exact r1.hpEndNotCont h1; exact hpNotC2 h2
  -- Subsets and sizes of `C12` and `D12`!
  have hContSub : ∀ {y' : Fin n} (r' : ReqReport G sv H y'), contIns r'.steps ⊆ H0 \ movable G sv.U0 sv.env.c A H := by
    intro y' r' x hx
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
    exact (r'.hValid.hSteps j hj).2.1
  have hC12sub : C12 ⊆ H0 \ movable G sv.U0 sv.env.c A H := union_subset (hContSub r1) (hContSub r2)
  have hC12H0 : C12 ⊆ H0 := Subset.trans hC12sub sdiff_subset
  have hDepsSub : ∀ {y' : Fin n} (r' : ReqReport G sv H y'), deps y' r'.steps ⊆ sv.B := by
    intro y' r' x hx
    rcases mem_insert.mp hx with rfl | hstU
    · exact sv.exh.hDsub r'.hValid.hyD
    · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hstU)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
      have hSj := r'.hValid.hSteps j hj
      have hm : r'.steps[j].u ∈ ({sv.exh.sched[r'.steps[j].idx].u1, sv.exh.sched[r'.steps[j].idx].u2} : Finset (Fin n)) :=
        hSj.2.2.2.2.2.1 ▸ mem_insert_self _ _
      rcases mem_insert.mp hm with h1 | h2
      · exact h1 ▸ (mem_sdiff.mp (hSchedProps.1 r'.steps[j].idx hSj.1).1).1
      · exact (mem_singleton.mp h2) ▸ (mem_sdiff.mp (hSchedProps.1 r'.steps[j].idx hSj.1).2.1).1
  have hD12B : D12 ⊆ sv.B := union_subset (hDepsSub r1) (hDepsSub r2)
  have hCardReq : ∀ {y' : Fin n} (r' : ReqReport G sv H y'),
      (contIns r'.steps).card = r'.steps.length ∧ (deps y' r'.steps).card = r'.steps.length + 1 := by
    intro y' r'
    refine ⟨by unfold contIns; rw [List.toFinset_card_of_nodup r'.hValid.hPNodup, List.length_map], ?_⟩
    have hyNotU : y' ∉ (r'.steps.map ReqStep.u).toFinset := fun h => by
      obtain ⟨st, hst, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
      have hSj := r'.hValid.hSteps j hj
      have hm : r'.steps[j].u ∈ ({sv.exh.sched[r'.steps[j].idx].u1, sv.exh.sched[r'.steps[j].idx].u2} : Finset (Fin n)) :=
        hSj.2.2.2.2.2.1 ▸ mem_insert_self _ _
      rw [heq] at hm
      rcases mem_insert.mp hm with h1 | h2
      · exact (mem_sdiff.mp (hSchedProps.1 r'.steps[j].idx hSj.1).1).2 (h1 ▸ r'.hValid.hyD)
      · exact (mem_sdiff.mp (hSchedProps.1 r'.steps[j].idx hSj.1).2.1).2 ((mem_singleton.mp h2) ▸ r'.hValid.hyD)
    have hUNodup : (r'.steps.map ReqStep.u).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      by_contra hneAB
      have ha : a.val < r'.steps.length := by simpa using a.isLt
      have hb : b.val < r'.steps.length := by simpa using b.isLt
      have hEq : r'.steps[a.val].u = r'.steps[b.val].u := by simpa using hab
      rcases lt_or_gt_of_ne (fun e => hneAB (Fin.ext e)) with hlt | hgt
      · exact (r'.hValid.hSteps a.val ha).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b.val hb hlt |>.1 hEq
      · exact (r'.hValid.hSteps b.val hb).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.val ha hgt |>.1 hEq.symm
    unfold deps; rw [card_insert_of_notMem hyNotU, List.toFinset_card_of_nodup hUNodup, List.length_map]
  set Bsmall0 := (sv.B \ D12) ∪ C12
  set Bsmall := insert p Bsmall0
  set Hbig := (H0 \ insert p C12) ∪ D12
  have hpH0 : p ∈ H0 := (mem_sdiff.mp r1.hpEndH0).1
  have hpNotMov : p ∉ movable G sv.U0 sv.env.c A H := (mem_sdiff.mp r1.hpEndH0).2
  have hpNotBsmall0 : p ∉ Bsmall0 := fun h => by
    rcases mem_union.mp h with h1 | h2
    · exact Finset.disjoint_left.mp hDisjBH0 (sdiff_subset h1) hpH0
    · exact hpNotC12 h2
  have hBsmallCard : Bsmall.card = 2 * s := by
    have hDisj1 : Disjoint (sv.B \ D12) C12 := Disjoint.mono sdiff_subset hC12H0 hDisjBH0
    rw [card_insert_of_notMem hpNotBsmall0, card_union_of_disjoint hDisj1, card_sdiff_of_subset hD12B,
      card_union_of_disjoint hDisjCont, card_union_of_disjoint hDisjDeps,
      (hCardReq r1).1, (hCardReq r2).1, (hCardReq r1).2, (hCardReq r2).2]
    have hBd : sv.B.card = 2 * s + 1 := sv.env.st.dcard
    have hD12le : (deps y1 r1.steps).card + (deps y2 r2.steps).card ≤ sv.B.card := by
      rw [← card_union_of_disjoint hDisjDeps]; exact card_le_card hD12B
    rw [(hCardReq r1).2, (hCardReq r2).2] at hD12le
    omega
  have hHbigCard : Hbig.card = s + 1 := by
    have hDisj1 : Disjoint (H0 \ insert p C12) D12 := Disjoint.mono sdiff_subset hD12B hDisjBH0.symm
    have hInsSub : insert p C12 ⊆ H0 := insert_subset hpH0 hC12H0
    rw [card_union_of_disjoint hDisj1, card_sdiff_of_subset hInsSub, card_insert_of_notMem hpNotC12,
      card_union_of_disjoint hDisjCont, card_union_of_disjoint hDisjDeps,
      (hCardReq r1).1, (hCardReq r2).1, (hCardReq r1).2, (hCardReq r2).2]
    have hH0card : H0.card = s := sv.env.st.full H (sv.env.hHs hH)
    have hInsLe : (insert p C12).card ≤ H0.card := card_le_card hInsSub
    rw [card_insert_of_notMem hpNotC12, card_union_of_disjoint hDisjCont, (hCardReq r1).1, (hCardReq r2).1] at hInsLe
    omega
  -- Check `Hbig` is independent in `G`!
  have hDepNbrH0 : ∀ {y' : Fin n} (r' : ReqReport G sv H y'), ∀ d ∈ deps y' r'.steps,
      nbrsIn G H0 d ⊆ insert r'.pEnd (contIns r'.steps) := by
    intro y' r' d hd' z hz
    rcases mem_insert.mp hd' with hdEq | hstU
    · rw [hdEq] at hz
      cases hst : r'.steps with
      | nil =>
        have h1 := r'.hFirstNbrH hst
        rw [h1] at hz; exact mem_insert.mpr (Or.inl (mem_singleton.mp hz))
      | cons st0 tl0 =>
        have hS0 := r'.hValid.hSteps 0 (by simp [hst])
        have hadj : G.Adj y' st0.p := by simpa [hst, prevDepAt] using hS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hp0H0 : st0.p ∈ H0 := by simpa [hst] using (mem_sdiff.mp hS0.2.1).1
        have hNbr : nbrsIn G H0 y' = {st0.p} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hp0H0, hadj⟩))
            (by rw [card_singleton]; have := r'.hValid.hyH1; unfold degIn at this; exact this.le)).symm
        rw [hNbr] at hz
        exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨st0, List.mem_cons_self, (mem_singleton.mp hz).symm⟩))
    · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hstU)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
      by_cases hj1 : j + 1 < r'.steps.length
      · have hNbr := (r'.hValid.hSteps j hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hj1 |>.1
        rw [hNbr] at hz
        rcases mem_insert.mp hz with rfl | h2
        · exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r'.steps[j], List.getElem_mem hj, rfl⟩))
        · exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r'.steps[j + 1], List.getElem_mem hj1, (mem_singleton.mp h2).symm⟩))
      · have hNbr := (r'.hLastNbrH j hj (by omega)).1
        rw [hNbr] at hz
        rcases mem_insert.mp hz with rfl | h2
        · exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r'.steps[j], List.getElem_mem hj, rfl⟩))
        · exact mem_insert.mpr (Or.inl (mem_singleton.mp h2))
  have hRetNotDeps : ∀ {yA yB : Fin n} (rA : ReqReport G sv H yA) (rB : ReqReport G sv H yB)
      (hSameOrDisj : rA.steps = rB.steps ∨ Disjoint (repIdxs rA.steps) (repIdxs rB.steps))
      (j : ℕ) (hj : j < rA.steps.length), rA.steps[j].v ∉ deps yB rB.steps := by
    intro yA yB rA rB hSD j hj hIn
    have hSj := rA.hValid.hSteps j hj
    have hvNotD : rA.steps[j].v ∉ sv.D := by
      have hm : rA.steps[j].v ∈ ({sv.exh.sched[rA.steps[j].idx].u1, sv.exh.sched[rA.steps[j].idx].u2} : Finset (Fin n)) :=
        hSj.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hm with h1 | h2
      · exact h1 ▸ (mem_sdiff.mp (hSchedProps.1 rA.steps[j].idx hSj.1).1).2
      · exact (mem_singleton.mp h2) ▸ (mem_sdiff.mp (hSchedProps.1 rA.steps[j].idx hSj.1).2.1).2
    rcases mem_insert.mp hIn with hEq | hU
    · exact hvNotD (hEq ▸ rB.hValid.hyD)
    · obtain ⟨stB, hstB, hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hU)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hstB
      have hSk := rB.hValid.hSteps k hk
      have hIdxEq : rA.steps[j].idx = rB.steps[k].idx := by
        by_contra hneI
        have hD := hSchedProps.2 rA.steps[j].idx hSj.1 rB.steps[k].idx hSk.1 hneI
        have hm1 : rA.steps[j].v ∈ ({sv.exh.sched[rA.steps[j].idx].u1, sv.exh.sched[rA.steps[j].idx].u2} : Finset (Fin n)) :=
          hSj.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
        have hm2 : rA.steps[j].v ∈ ({sv.exh.sched[rB.steps[k].idx].u1, sv.exh.sched[rB.steps[k].idx].u2} : Finset (Fin n)) :=
          hSk.2.2.2.2.2.1 ▸ hEq ▸ mem_insert_self _ _
        rcases mem_insert.mp hm1 with ha | ha2 <;> rcases mem_insert.mp hm2 with hb | hb2
        · exact hD.1 (ha.symm.trans hb)
        · exact hD.2.1 (ha.symm.trans (mem_singleton.mp hb2))
        · exact hD.2.2.1 ((mem_singleton.mp ha2).symm.trans hb)
        · exact hD.2.2.2.1 ((mem_singleton.mp ha2).symm.trans (mem_singleton.mp hb2))
      rcases hSD with hStEq | hDisjAB
      · have hEq' : rA.steps[k]'(hStEq ▸ hk) = rB.steps[k] := by congr 1
        have hjk : j = k := by
          have hNodup := List.nodup_iff_injective_getElem.mp rA.hValid.hIdxNodup
          have hInj := hNodup (a₁ := ⟨j, by simpa using hj⟩) (a₂ := ⟨k, by simpa [hStEq] using hk⟩)
            (by simpa [hEq'] using hIdxEq)
          exact congrArg Fin.val hInj
        subst k; rw [← hEq'] at hEq; exact hSj.2.2.2.2.2.2.1 hEq
      · exact Finset.disjoint_left.mp hDisjAB
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨rA.steps[j], List.getElem_mem hj, rfl⟩))
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨rB.steps[k], List.getElem_mem hk, hIdxEq.symm⟩))
  have hHbigInd : IsIndep G Hbig := by
    intro x hx y hy hxy
    rcases mem_union.mp hx with hxH | hxD <;> rcases mem_union.mp hy with hyH | hyD
    · exact sv.env.st.proper x (mem_filter.mp (sdiff_subset hxH)).1 y (mem_filter.mp (sdiff_subset hyH)).1 hxy
        ((mem_filter.mp (sdiff_subset hxH)).2.trans (mem_filter.mp (sdiff_subset hyH)).2.symm)
    · have hyMem : x ∈ insert p C12 := by
        rcases mem_union.mp hyD with hy1 | hy2
        · have h := hDepNbrH0 r1 y hy1 ((mem_nbrsIn G).mpr ⟨sdiff_subset hxH, hxy.symm⟩)
          rcases mem_insert.mp h with rfl | h2; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_union_left _ h2)
        · have h := hDepNbrH0 r2 y hy2 ((mem_nbrsIn G).mpr ⟨sdiff_subset hxH, hxy.symm⟩)
          rw [← hSameEnd] at h
          rcases mem_insert.mp h with rfl | h2; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_union_right _ h2)
      exact (mem_sdiff.mp hxH).2 hyMem
    · have hxMem : y ∈ insert p C12 := by
        rcases mem_union.mp hxD with hx1 | hx2
        · have h := hDepNbrH0 r1 x hx1 ((mem_nbrsIn G).mpr ⟨sdiff_subset hyH, hxy⟩)
          rcases mem_insert.mp h with rfl | h2; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_union_left _ h2)
        · have h := hDepNbrH0 r2 x hx2 ((mem_nbrsIn G).mpr ⟨sdiff_subset hyH, hxy⟩)
          rw [← hSameEnd] at h
          rcases mem_insert.mp h with rfl | h2; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_union_right _ h2)
      exact (mem_sdiff.mp hyH).2 hxMem
    · -- Both `x, y ∈ D12`: if either is a `st.u`, its ONLY `sv.B`-neighbor is `st.v ∉ D12`!
      have hStepNoD12 : ∀ {yA : Fin n} (rA : ReqReport G sv H yA)
          (hSD1 : rA.steps = r1.steps ∨ Disjoint (repIdxs rA.steps) (repIdxs r1.steps))
          (hSD2 : rA.steps = r2.steps ∨ Disjoint (repIdxs rA.steps) (repIdxs r2.steps)),
          ∀ u ∈ (rA.steps.map ReqStep.u).toFinset, ∀ z ∈ D12, ¬ G.Adj u z := by
        intro yA rA hSD1 hSD2 u hu z hz huz
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
        have hzv : z = rA.steps[j].v := mem_singleton.mp
          ((rA.hValid.hSteps j hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨hD12B hz, huz⟩)
        rcases mem_union.mp (hzv ▸ hz) with h1 | h2
        · exact hRetNotDeps rA r1 hSD1 j hj h1
        · exact hRetNotDeps rA r2 hSD2 j hj h2
      rcases mem_union.mp hxD with hx1 | hx2
      · rcases mem_insert.mp hx1 with hxEq | hxU
        · rcases mem_union.mp hyD with hy1 | hy2
          · rcases mem_insert.mp hy1 with hyEq | hyU
            · exact G.loopless.irrefl _ (hxEq ▸ hyEq ▸ hxy)
            · exact hStepNoD12 r1 (Or.inl rfl) (Or.inr hDisjIdx) y hyU x hxD hxy.symm
          · rcases mem_insert.mp hy2 with hyEq | hyU
            · exact hnonadj (hxEq ▸ hyEq ▸ hxy)
            · exact hStepNoD12 r2 (Or.inr hDisjIdx.symm) (Or.inl rfl) y hyU x hxD hxy.symm
        · exact hStepNoD12 r1 (Or.inl rfl) (Or.inr hDisjIdx) x hxU y hyD hxy
      · rcases mem_insert.mp hx2 with hxEq | hxU
        · rcases mem_union.mp hyD with hy1 | hy2
          · rcases mem_insert.mp hy1 with hyEq | hyU
            · exact hnonadj (hxEq ▸ hyEq ▸ hxy).symm
            · exact hStepNoD12 r1 (Or.inl rfl) (Or.inr hDisjIdx) y hyU x hxD hxy.symm
          · rcases mem_insert.mp hy2 with hyEq | hyU
            · exact G.loopless.irrefl _ (hxEq ▸ hyEq ▸ hxy)
            · exact hStepNoD12 r2 (Or.inr hDisjIdx.symm) (Or.inl rfl) y hyU x hxD hxy.symm
        · exact hStepNoD12 r2 (Or.inr hDisjIdx.symm) (Or.inl rfl) x hxU y hyD hxy
  -- Check `Bsmall0` is bipartite of max degree `≤ 2` (disjoint union of isolated edges `{st.p, st.v}` + induced subgraph of `sv.B`)!
  have hContIso : ∀ {yA : Fin n} (rA : ReqReport G sv H yA)
      (hSD1 : rA.steps = r1.steps ∨ Disjoint (repIdxs rA.steps) (repIdxs r1.steps))
      (hSD2 : rA.steps = r2.steps ∨ Disjoint (repIdxs rA.steps) (repIdxs r2.steps))
      (hDsubA : deps yA rA.steps ⊆ D12) (hCsubA : contIns rA.steps ⊆ C12)
      (j : ℕ) (hj : j < rA.steps.length),
      rA.steps[j].v ∈ Bsmall0 ∧
      nbrsIn G Bsmall0 rA.steps[j].p = {rA.steps[j].v} ∧
      nbrsIn G Bsmall0 rA.steps[j].v = {rA.steps[j].p} := by
    intro yA rA hSD1 hSD2 hDsubA hCsubA j hj
    have hSj := rA.hValid.hSteps j hj
    have hvB : rA.steps[j].v ∈ sv.B := by
      have hm : rA.steps[j].v ∈ ({sv.exh.sched[rA.steps[j].idx].u1, sv.exh.sched[rA.steps[j].idx].u2} : Finset (Fin n)) :=
        hSj.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hm with h1 | h2
      · exact h1 ▸ (mem_sdiff.mp (hSchedProps.1 rA.steps[j].idx hSj.1).1).1
      · exact (mem_singleton.mp h2) ▸ (mem_sdiff.mp (hSchedProps.1 rA.steps[j].idx hSj.1).2.1).1
    have hvNotD12 : rA.steps[j].v ∉ D12 := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact hRetNotDeps rA r1 hSD1 j hj h1
      · exact hRetNotDeps rA r2 hSD2 j hj h2
    have hvIn0 : rA.steps[j].v ∈ Bsmall0 := mem_union_left _ (mem_sdiff.mpr ⟨hvB, hvNotD12⟩)
    have hpIn0 : rA.steps[j].p ∈ Bsmall0 := mem_union_right _ (hCsubA (List.mem_toFinset.mpr (List.mem_map.mpr ⟨rA.steps[j], List.getElem_mem hj, rfl⟩)))
    have hPrevInD12 : prevDepAt yA rA.steps j ∈ D12 := hDsubA (by
      cases j with
      | zero => exact mem_insert_self yA _
      | succ k =>
        simp only [prevDepAt, show k < rA.steps.length from by omega, ↓reduceDIte]
        exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨rA.steps[k], List.getElem_mem (by omega), rfl⟩)))
    have huInD12 : rA.steps[j].u ∈ D12 := hDsubA (mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨rA.steps[j], List.getElem_mem hj, rfl⟩)))
    have hpIso : nbrsIn G Bsmall0 rA.steps[j].p = {rA.steps[j].v} := by
      ext z; simp only [mem_nbrsIn, mem_singleton]
      constructor
      · rintro ⟨hz0, hpz⟩
        rcases mem_union.mp hz0 with hzBD | hzC
        · have hzM : z ∈ ({prevDepAt yA rA.steps j, rA.steps[j].u, rA.steps[j].v} : Finset (Fin n)) :=
            hSj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨sdiff_subset hzBD, hpz⟩
          rcases mem_insert.mp hzM with rfl | h2
          · exact ((mem_sdiff.mp hzBD).2 hPrevInD12).elim
          · rcases mem_insert.mp h2 with rfl | h3
            · exact ((mem_sdiff.mp hzBD).2 huInD12).elim
            · exact mem_singleton.mp h3
        · exact (sv.env.st.proper rA.steps[j].p (mem_filter.mp (mem_sdiff.mp hSj.2.1).1).1
            z (mem_filter.mp (hC12H0 hzC)).1 hpz
            ((mem_filter.mp (mem_sdiff.mp hSj.2.1).1).2.trans (mem_filter.mp (hC12H0 hzC)).2.symm)).elim
      · rintro rfl; exact ⟨hvIn0, hSj.2.2.2.2.2.2.2.2.1⟩
    have hvIso : nbrsIn G Bsmall0 rA.steps[j].v = {rA.steps[j].p} := by
      ext z; simp only [mem_nbrsIn, mem_singleton]
      constructor
      · rintro ⟨hz0, hvz⟩
        rcases mem_union.mp hz0 with hzBD | hzC
        · have hzyA : z ≠ yA := fun e => (mem_sdiff.mp hzBD).2 (e ▸ hDsubA (mem_insert_self yA _))
          have hzu : z = rA.steps[j].u := mem_singleton.mp
            (hSj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨mem_erase.mpr ⟨hzyA, sdiff_subset hzBD⟩, hvz⟩)
          exact ((mem_sdiff.mp hzBD).2 (hzu ▸ huInD12)).elim
        · -- `z ∈ C12`: `z = stB.p` for some step `stB`, whose ONLY `sv.B \ D12`-neighbor is `stB.v`!
          have hZCheck : ∀ {yB : Fin n} (rB : ReqReport G sv H yB),
              (rA.steps = rB.steps ∨ Disjoint (repIdxs rA.steps) (repIdxs rB.steps)) →
              deps yB rB.steps ⊆ D12 → z ∈ contIns rB.steps → z = rA.steps[j].p := by
            intro yB rB hSD hDsubB hzB
            obtain ⟨stB, hstB, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzB)
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hstB
            have hSk := rB.hValid.hSteps k hk
            have hvInP : rA.steps[j].v ∈ ({prevDepAt yB rB.steps k, rB.steps[k].u, rB.steps[k].v} : Finset (Fin n)) :=
              hSk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨hvB, hvz.symm⟩
            have hPrevB : prevDepAt yB rB.steps k ∈ D12 := hDsubB (by
              cases k with
              | zero => exact mem_insert_self yB _
              | succ l =>
                simp only [prevDepAt, show l < rB.steps.length from by omega, ↓reduceDIte]
                exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨rB.steps[l], List.getElem_mem (by omega), rfl⟩)))
            have huB : rB.steps[k].u ∈ D12 := hDsubB (mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨rB.steps[k], List.getElem_mem hk, rfl⟩)))
            have hvEq : rA.steps[j].v = rB.steps[k].v := by
              rcases mem_insert.mp hvInP with h1 | h2
              · exact (hvNotD12 (h1 ▸ hPrevB)).elim
              · rcases mem_insert.mp h2 with h1 | h3
                · exact (hvNotD12 (h1 ▸ huB)).elim
                · exact mem_singleton.mp h3
            have hIdxEq : rA.steps[j].idx = rB.steps[k].idx := by
              by_contra hneI
              have hD := hSchedProps.2 rA.steps[j].idx hSj.1 rB.steps[k].idx hSk.1 hneI
              have hm1 : rA.steps[j].v ∈ ({sv.exh.sched[rA.steps[j].idx].u1, sv.exh.sched[rA.steps[j].idx].u2} : Finset (Fin n)) :=
                hSj.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
              have hm2 : rA.steps[j].v ∈ ({sv.exh.sched[rB.steps[k].idx].u1, sv.exh.sched[rB.steps[k].idx].u2} : Finset (Fin n)) :=
                hSk.2.2.2.2.2.1 ▸ hvEq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp hm1 with ha | ha2 <;> rcases mem_insert.mp hm2 with hb | hb2
              · exact hD.1 (ha.symm.trans hb)
              · exact hD.2.1 (ha.symm.trans (mem_singleton.mp hb2))
              · exact hD.2.2.1 ((mem_singleton.mp ha2).symm.trans hb)
              · exact hD.2.2.2.1 ((mem_singleton.mp ha2).symm.trans (mem_singleton.mp hb2))
            rcases hSD with hStEq | hDisjAB
            · have hEq' : rA.steps[k]'(hStEq ▸ hk) = rB.steps[k] := by congr 1
              have hjk : j = k := by
                have hNodup := List.nodup_iff_injective_getElem.mp rA.hValid.hIdxNodup
                have hInj := hNodup (a₁ := ⟨j, by simpa using hj⟩) (a₂ := ⟨k, by simpa [hStEq] using hk⟩)
                  (by simpa [hEq'] using hIdxEq)
                exact congrArg Fin.val hInj
              subst k; rw [← hEq']
            · exact (Finset.disjoint_left.mp hDisjAB
                (List.mem_toFinset.mpr (List.mem_map.mpr ⟨rA.steps[j], List.getElem_mem hj, rfl⟩))
                (List.mem_toFinset.mpr (List.mem_map.mpr ⟨rB.steps[k], List.getElem_mem hk, hIdxEq.symm⟩))).elim
          rcases mem_union.mp hzC with hz1 | hz2
          · exact hZCheck r1 hSD1 subset_union_left hz1
          · exact hZCheck r2 hSD2 subset_union_right hz2
      · rintro rfl; exact ⟨hpIn0, hSj.2.2.2.2.2.2.2.2.1.symm⟩
    exact ⟨hvIn0, hpIso, hvIso⟩
  -- Hence `Bsmall0` is bipartite of max degree `≤ 2`!
  have hBsmall0Bip : IsBipartiteOn G Bsmall0 := by
    obtain ⟨P, hPB, hPi, hQi⟩ := sv.env.hStruct.1 rfl
    set Ret := retParts r1.steps ∪ retParts r2.steps
    -- Put every `z ∈ Bsmall0 \ (C12 ∪ Ret)` according to `P`, every `v ∈ Ret` in `P1`, every `st.p ∈ C12` OUTSIDE `P1`!
    set P1 := ((P \ D12) \ Ret) ∪ Ret
    have hRetSub0 : Ret ⊆ Bsmall0 := union_subset
      (fun x hx => by
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
        exact (hContIso r1 (Or.inl rfl) (Or.inr hDisjIdx) subset_union_left subset_union_left j hj).1)
      (fun x hx => by
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
        exact (hContIso r2 (Or.inr hDisjIdx.symm) (Or.inl rfl) subset_union_right subset_union_right j hj).1)
    have hP1sub : P1 ⊆ Bsmall0 := union_subset
      (fun x hx => mem_union_left _ (mem_sdiff.mpr ⟨hPB (mem_sdiff.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp (mem_sdiff.mp hx).1).2⟩))
      hRetSub0
    have hRetOnlyC : ∀ v ∈ Ret, ∀ z ∈ Bsmall0, G.Adj v z → z ∈ C12 := by
      intro v hv z hz hvz
      rcases mem_union.mp hv with hv1 | hv2
      · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv1)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
        have hIso := (hContIso r1 (Or.inl rfl) (Or.inr hDisjIdx) subset_union_left subset_union_left j hj).2.2
        have hzp : z = r1.steps[j].p := mem_singleton.mp (hIso ▸ (mem_nbrsIn G).mpr ⟨hz, hvz⟩)
        exact hzp ▸ mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r1.steps[j], List.getElem_mem hj, rfl⟩))
      · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv2)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
        have hIso := (hContIso r2 (Or.inr hDisjIdx.symm) (Or.inl rfl) subset_union_right subset_union_right j hj).2.2
        have hzp : z = r2.steps[j].p := mem_singleton.mp (hIso ▸ (mem_nbrsIn G).mpr ⟨hz, hvz⟩)
        exact hzp ▸ mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r2.steps[j], List.getElem_mem hj, rfl⟩))
    have hCOnlyRet : ∀ q ∈ C12, ∀ z ∈ Bsmall0, G.Adj q z → z ∈ Ret := by
      intro q hq z hz hqz
      rcases mem_union.mp hq with hq1 | hq2
      · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq1)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
        have hIso := (hContIso r1 (Or.inl rfl) (Or.inr hDisjIdx) subset_union_left subset_union_left j hj).2.1
        have hzv : z = r1.steps[j].v := mem_singleton.mp (hIso ▸ (mem_nbrsIn G).mpr ⟨hz, hqz⟩)
        exact hzv ▸ mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r1.steps[j], List.getElem_mem hj, rfl⟩))
      · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq2)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
        have hIso := (hContIso r2 (Or.inr hDisjIdx.symm) (Or.inl rfl) subset_union_right subset_union_right j hj).2.1
        have hzv : z = r2.steps[j].v := mem_singleton.mp (hIso ▸ (mem_nbrsIn G).mpr ⟨hz, hqz⟩)
        exact hzv ▸ mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r2.steps[j], List.getElem_mem hj, rfl⟩))
    have hDisjP1C : Disjoint P1 C12 := Finset.disjoint_left.mpr fun x hxP hxC => by
      rcases mem_union.mp hxP with h1 | h2
      · exact Finset.disjoint_left.mp hDisjBH0 (hPB (mem_sdiff.mp (mem_sdiff.mp h1).1).1) (hC12H0 hxC)
      · exact Finset.disjoint_left.mp hDisjBH0 (by
          rcases mem_union.mp h2 with hr1 | hr2
          · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr1)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
            have hSj := r1.hValid.hSteps j hj
            have hm : r1.steps[j].v ∈ ({sv.exh.sched[r1.steps[j].idx].u1, sv.exh.sched[r1.steps[j].idx].u2} : Finset (Fin n)) :=
              hSj.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hm with h | h; exact h ▸ (mem_sdiff.mp (hSchedProps.1 _ hSj.1).1).1; exact (mem_singleton.mp h) ▸ (mem_sdiff.mp (hSchedProps.1 _ hSj.1).2.1).1
          · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr2)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
            have hSj := r2.hValid.hSteps j hj
            have hm : r2.steps[j].v ∈ ({sv.exh.sched[r2.steps[j].idx].u1, sv.exh.sched[r2.steps[j].idx].u2} : Finset (Fin n)) :=
              hSj.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hm with h | h; exact h ▸ (mem_sdiff.mp (hSchedProps.1 _ hSj.1).1).1; exact (mem_singleton.mp h) ▸ (mem_sdiff.mp (hSchedProps.1 _ hSj.1).2.1).1) (hC12H0 hxC)
    refine ⟨P1, hP1sub, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
    · rcases mem_union.mp hx with hxP | hxR
      · rcases mem_union.mp hy with hyP | hyR
        · exact hPi x (mem_sdiff.mp (mem_sdiff.mp hxP).1).1 y (mem_sdiff.mp (mem_sdiff.mp hyP).1).1 hxy
        · exact Finset.disjoint_left.mp hDisjP1C hx (hRetOnlyC y hyR x (hP1sub hx) hxy.symm)
      · exact Finset.disjoint_left.mp hDisjP1C hy (hRetOnlyC x hxR y (hP1sub hy) hxy)
    · obtain ⟨hx0, hxNotP⟩ := mem_sdiff.mp hx; obtain ⟨hy0, hyNotP⟩ := mem_sdiff.mp hy
      rcases mem_union.mp hx0 with hxB | hxC <;> rcases mem_union.mp hy0 with hyB | hyC
      · exact hQi x (mem_sdiff.mpr ⟨sdiff_subset hxB, fun h => hxNotP (by
            by_cases hxR : x ∈ Ret; exact mem_union_right _ hxR
            exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h, (mem_sdiff.mp hxB).2⟩, hxR⟩))⟩)
          y (mem_sdiff.mpr ⟨sdiff_subset hyB, fun h => hyNotP (by
            by_cases hyR : y ∈ Ret; exact mem_union_right _ hyR
            exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h, (mem_sdiff.mp hyB).2⟩, hyR⟩))⟩) hxy
      · exact hxNotP (mem_union_right _ (hCOnlyRet y hyC x hx0 hxy.symm))
      · exact hyNotP (mem_union_right _ (hCOnlyRet x hxC y hy0 hxy))
      · exact sv.env.st.proper x (mem_filter.mp (hC12H0 hxC)).1 y (mem_filter.mp (hC12H0 hyC)).1 hxy
          ((mem_filter.mp (hC12H0 hxC)).2.trans (mem_filter.mp (hC12H0 hyC)).2.symm)
  -- `degIn G Bsmall0 p ≤ 1` (since `p` sees BOTH `lastDep y1 r1.steps` and `lastDep y2 r2.steps`, distinct in `D12`!)
  have hLast1In : lastDep y1 r1.steps ∈ deps y1 r1.steps := by
    unfold lastDep deps; cases hl : r1.steps.getLast? with
    | none => exact mem_insert_self _ _
    | some st => exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨st, List.mem_of_getLast? hl, rfl⟩))
  have hLast2In : lastDep y2 r2.steps ∈ deps y2 r2.steps := by
    unfold lastDep deps; cases hl : r2.steps.getLast? with
    | none => exact mem_insert_self _ _
    | some st => exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨st, List.mem_of_getLast? hl, rfl⟩))
  have hpDeg0 : degIn G Bsmall0 p ≤ 1 := by
    have hLne : lastDep y1 r1.steps ≠ lastDep y2 r2.steps := fun e =>
      Finset.disjoint_left.mp hDisjDeps hLast1In (e ▸ hLast2In)
    have hSub : insert (lastDep y1 r1.steps) (insert (lastDep y2 r2.steps) (nbrsIn G Bsmall0 p)) ⊆ nbrsIn G sv.B p := by
      refine insert_subset ((mem_nbrsIn G).mpr ⟨hD12B (mem_union_left _ hLast1In), r1.hLastAdj.symm⟩)
        (insert_subset ((mem_nbrsIn G).mpr ⟨hD12B (mem_union_right _ hLast2In), (hSameEnd ▸ r2.hLastAdj).symm⟩) fun z hz => ?_)
      obtain ⟨hz0, hpz⟩ := (mem_nbrsIn G).mp hz
      rcases mem_union.mp hz0 with hzBD | hzC
      · exact (mem_nbrsIn G).mpr ⟨sdiff_subset hzBD, hpz⟩
      · exact (sv.env.st.proper p (mem_filter.mp hpH0).1 z (mem_filter.mp (hC12H0 hzC)).1 hpz
          ((mem_filter.mp hpH0).2.trans (mem_filter.mp (hC12H0 hzC)).2.symm)).elim
    have hL1not : lastDep y1 r1.steps ∉ nbrsIn G Bsmall0 p := fun h => by
      rcases mem_union.mp ((mem_nbrsIn G).mp h).1 with h1 | h2
      · exact (mem_sdiff.mp h1).2 (mem_union_left _ hLast1In)
      · exact Finset.disjoint_left.mp hDisjBH0 (hD12B (mem_union_left _ hLast1In)) (hC12H0 h2)
    have hL2not : lastDep y2 r2.steps ∉ nbrsIn G Bsmall0 p := fun h => by
      rcases mem_union.mp ((mem_nbrsIn G).mp h).1 with h1 | h2
      · exact (mem_sdiff.mp h1).2 (mem_union_right _ hLast2In)
      · exact Finset.disjoint_left.mp hDisjBH0 (hD12B (mem_union_right _ hLast2In)) (hC12H0 h2)
    have h1 := card_le_card hSub
    rw [card_insert_of_notMem (by simp [hLne, hL1not]), card_insert_of_notMem hL2not] at h1
    have h3 := degB_le_three_of_nonMov G sv hd hH hpH0 hpNotMov
    unfold degIn at h3 ⊢; omega
  have hBsmallBip : IsBipartiteOn G Bsmall := isBipartiteOn_insert_le_one G hBsmall0Bip hpDeg0
  -- Check `∀ x ∈ Bsmall, degIn G Bsmall x ≤ 2`!
  have hBsmallDeg : ∀ x ∈ Bsmall, degIn G Bsmall x ≤ 2 := by
    intro x hx
    rcases mem_insert.mp hx with hxp | hx0
    · rw [hxp]
      have hEq : degIn G Bsmall p = degIn G Bsmall0 p := by
        unfold degIn; congr 1; ext z; simp only [Bsmall, mem_nbrsIn, mem_insert]
        constructor; rintro ⟨rfl | h1, h2⟩; exact (G.loopless.irrefl _ h2).elim; exact ⟨h1, h2⟩
        rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      omega
    · rcases mem_union.mp hx0 with hxBD | hxC
      · by_cases hxR : x ∈ retParts r1.steps ∪ retParts r2.steps
        · have hdeg0 : degIn G Bsmall0 x ≤ 1 := by
            rcases mem_union.mp hxR with hr1 | hr2
            · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr1)
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
              have hIso := (hContIso r1 (Or.inl rfl) (Or.inr hDisjIdx) subset_union_left subset_union_left j hj).2.2
              unfold degIn; rw [hIso]; simp
            · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr2)
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
              have hIso := (hContIso r2 (Or.inr hDisjIdx.symm) (Or.inl rfl) subset_union_right subset_union_right j hj).2.2
              unfold degIn; rw [hIso]; simp
          have hsub : nbrsIn G Bsmall x ⊆ insert p (nbrsIn G Bsmall0 x) := fun z hz => by
            obtain ⟨hzB, hxz⟩ := (mem_nbrsIn G).mp hz
            rcases mem_insert.mp hzB with rfl | hz0; exact mem_insert_self _ _; exact mem_insert_of_mem ((mem_nbrsIn G).mpr ⟨hz0, hxz⟩)
          have h1 := (card_le_card hsub).trans (card_insert_le p _); unfold degIn at hdeg0 ⊢; omega
        · -- `x ∈ sv.B \ D12` and `x ∉ Ret`: `x` has NO neighbor in `C12`!
          have hxNoC : ∀ q ∈ C12, ¬ G.Adj x q := fun q hq hxq => by
            rcases mem_union.mp hq with hq1 | hq2
            · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq1)
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
              have hIso := (hContIso r1 (Or.inl rfl) (Or.inr hDisjIdx) subset_union_left subset_union_left j hj).2.1
              have hxv := mem_singleton.mp (hIso ▸ (mem_nbrsIn G).mpr ⟨hx0, hxq.symm⟩)
              exact hxR (hxv ▸ mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r1.steps[j], List.getElem_mem hj, rfl⟩)))
            · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq2)
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
              have hIso := (hContIso r2 (Or.inr hDisjIdx.symm) (Or.inl rfl) subset_union_right subset_union_right j hj).2.1
              have hxv := mem_singleton.mp (hIso ▸ (mem_nbrsIn G).mpr ⟨hx0, hxq.symm⟩)
              exact hxR (hxv ▸ mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r2.steps[j], List.getElem_mem hj, rfl⟩)))
          have hxNbr0Sub : nbrsIn G Bsmall0 x ⊆ nbrsIn G sv.B x := fun z hz => by
            obtain ⟨hz0, hxz⟩ := (mem_nbrsIn G).mp hz
            rcases mem_union.mp hz0 with hzBD | hzC
            · exact (mem_nbrsIn G).mpr ⟨sdiff_subset hzBD, hxz⟩
            · exact (hxNoC z hzC hxz).elim
          by_cases hxpAdj : G.Adj x p
          · -- Prove `degIn G Bsmall0 x ≤ 1` (else `deg_B(x) = 2`, `x` misses `D12`, `nbrsIn G H0 x = {p}`, violating `r1.hSideHitH1`!)
            have hdeg0 : degIn G Bsmall0 x ≤ 1 := by
              by_contra hge2; push Not at hge2
              have hxB2 : degIn G sv.B x = 2 := by
                have h1 := card_le_card hxNbr0Sub; have h2 := hSt0.hDdeg x (sdiff_subset hxBD)
                unfold degIn at hge2 h2 ⊢; omega
              have hEqNbr : nbrsIn G Bsmall0 x = nbrsIn G sv.B x :=
                eq_of_subset_of_card_le hxNbr0Sub (by unfold degIn at hge2 hxB2; omega)
              have hxMissD12 : ∀ d ∈ D12, ¬ G.Adj x d := fun d hd' hxd => by
                have hdIn : d ∈ nbrsIn G Bsmall0 x := hEqNbr.symm ▸ (mem_nbrsIn G).mpr ⟨hD12B hd', hxd⟩
                rcases mem_union.mp ((mem_nbrsIn G).mp hdIn).1 with h1 | h2
                · exact (mem_sdiff.mp h1).2 hd'
                · exact Finset.disjoint_left.mp hDisjBH0 (hD12B hd') (hC12H0 h2)
              have hxH0eq : nbrsIn G H0 x = {p} := by
                have hbud := budgettwo G sv hd (sdiff_subset hxBD)
                have hsumGe : degIn G H0 x - 1 ≤ ∑ H' ∈ sv.env.Hs, (degIn G (colorClassOn sv.U0 sv.env.c H') x - 1) :=
                  single_le_sum (f := fun H' => degIn G (colorClassOn sv.U0 sv.env.c H') x - 1) (fun _ _ => Nat.zero_le _) hH
                have hpIn : ({p} : Finset (Fin n)) ⊆ nbrsIn G H0 x :=
                  singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hpH0, hxpAdj⟩)
                exact (eq_of_subset_of_card_le hpIn (by rw [card_singleton]; change degIn G H0 x ≤ 1; omega)).symm
              have hxInO1 : x ∈ (sv.B ∪ contIns r1.steps) \ deps y1 r1.steps :=
                mem_sdiff.mpr ⟨mem_union_left _ (sdiff_subset hxBD), fun h => (mem_sdiff.mp hxBD).2 (mem_union_left _ h)⟩
              obtain ⟨h, hh, hxh⟩ := r1.hSideHitH1 x hxInO1
              obtain ⟨hhU, hhNot⟩ := mem_sdiff.mp hh
              rcases mem_union.mp hhU with hhH0 | hhD1
              · have hhp : h = p := mem_singleton.mp (hxH0eq ▸ (mem_nbrsIn G).mpr ⟨hhH0, hxh⟩)
                exact hhNot (hhp ▸ mem_insert_self _ _)
              · exact hxMissD12 h (mem_union_left _ hhD1) hxh
            have hsub : nbrsIn G Bsmall x ⊆ insert p (nbrsIn G Bsmall0 x) := fun z hz => by
              obtain ⟨hzB, hxz⟩ := (mem_nbrsIn G).mp hz
              rcases mem_insert.mp hzB with rfl | hz0; exact mem_insert_self _ _; exact mem_insert_of_mem ((mem_nbrsIn G).mpr ⟨hz0, hxz⟩)
            have h1 := (card_le_card hsub).trans (card_insert_le p _); unfold degIn at hdeg0 ⊢; omega
          · have hsub : nbrsIn G Bsmall x ⊆ nbrsIn G sv.B x := fun z hz => by
              obtain ⟨hzB, hxz⟩ := (mem_nbrsIn G).mp hz
              rcases mem_insert.mp hzB with rfl | hz0
              · exact (hxpAdj hxz).elim
              · exact hxNbr0Sub ((mem_nbrsIn G).mpr ⟨hz0, hxz⟩)
            exact (card_le_card hsub).trans (hSt0.hDdeg x (sdiff_subset hxBD))
      · -- `x ∈ C12`: `x` misses `p` (both in `H0`!) and has `degIn G Bsmall0 x = 1`!
        have hxpNot : ¬ G.Adj x p := fun h =>
          sv.env.st.proper x (mem_filter.mp (hC12H0 hxC)).1 p (mem_filter.mp hpH0).1 h
            ((mem_filter.mp (hC12H0 hxC)).2.trans (mem_filter.mp hpH0).2.symm)
        have hsub : nbrsIn G Bsmall x ⊆ nbrsIn G Bsmall0 x := fun z hz => by
          obtain ⟨hzB, hxz⟩ := (mem_nbrsIn G).mp hz
          rcases mem_insert.mp hzB with rfl | hz0; exact (hxpNot hxz).elim; exact (mem_nbrsIn G).mpr ⟨hz0, hxz⟩
        have hdeg0 : degIn G Bsmall0 x ≤ 1 := by
          rcases mem_union.mp hxC with hx1 | hx2
          · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx1)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
            have hIso := (hContIso r1 (Or.inl rfl) (Or.inr hDisjIdx) subset_union_left subset_union_left j hj).2.1
            unfold degIn; rw [hIso]; simp
          · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx2)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
            have hIso := (hContIso r2 (Or.inr hDisjIdx.symm) (Or.inl rfl) subset_union_right subset_union_right j hj).2.1
            unfold degIn; rw [hIso]; simp
        exact (card_le_card hsub).trans (by unfold degIn at hdeg0; omega)
  -- Finally export a witness `mH` from `Hbig` along `tX` (parent `Q := tX.parent H`) and balance `Bsmall`!
  have hBsmallSubV : Bsmall ⊆ V :=
    insert_subset (sdiff_subset (mem_filter.mp hpH0).1)
      (union_subset (Subset.trans sdiff_subset sv.env.st.sub) (fun x hx => sdiff_subset (mem_filter.mp (hC12H0 hx)).1))
  have hVBsmall : V \ Bsmall = (sv.U0 \ insert p C12) ∪ D12 := by
    ext z; simp only [Bsmall, Bsmall0, mem_sdiff, mem_union, mem_insert]
    constructor
    · rintro ⟨hzV, hzNot⟩; push Not at hzNot
      by_cases hzB : z ∈ sv.B
      · by_cases hzD : z ∈ D12
        · exact Or.inr hzD
        · exact (hzD (hzNot.2.1 hzB)).elim
      · exact Or.inl ⟨mem_sdiff.mpr ⟨hzV, hzB⟩, fun h => h.elim hzNot.1 hzNot.2.2⟩
    · rintro (⟨hzU, hzNot⟩ | hzD)
      · refine ⟨sdiff_subset hzU, fun h => ?_⟩
        rcases h with rfl | (⟨hzB, _⟩ | hzC)
        · exact hzNot (Or.inl rfl)
        · exact (mem_sdiff.mp hzU).2 hzB
        · exact hzNot (Or.inr hzC)
      · refine ⟨sv.env.st.sub (hD12B hzD), fun h => ?_⟩
        rcases h with rfl | (⟨_, hnotD⟩ | hzC)
        · exact Finset.disjoint_left.mp hDisjBH0 (hD12B hzD) hpH0
        · exact hnotD hzD
        · exact Finset.disjoint_left.mp hDisjBH0 (hD12B hzD) (hC12H0 hzC)
  let cBig : Fin n → Fin r := fun x => if x ∈ D12 then H else sv.env.c x
  have hcBigA : ∀ x ∈ V \ Bsmall, cBig x ∈ A := fun x hx => by
    rw [hVBsmall] at hx; rcases mem_union.mp hx with hxU | hxD
    · obtain ⟨hxU0, _⟩ := mem_sdiff.mp hxU
      simp only [cBig, ite_eq_right (fun h => (mem_sdiff.mp hxU0).2 (hD12B h))]; exact sv.env.st.colA x hxU0
    · simp only [cBig, ite_eq_left hxD]; exact hHA
  have hcBigClass : ∀ k ∈ A, colorClassOn (V \ Bsmall) cBig k =
      if k = H then Hbig else colorClassOn sv.U0 sv.env.c k := by
    intro k _
    by_cases hkH : k = H
    · subst k; rw [ite_eq_left rfl]
      ext x; simp only [colorClassOn, Hbig, H0, hVBsmall, cBig, mem_filter, mem_union, mem_sdiff]
      by_cases hxD : x ∈ D12
      · simp [hxD]
      · simp [hxD]; tauto
    · rw [ite_eq_right hkH]
      ext x; simp only [colorClassOn, hVBsmall, cBig, mem_filter, mem_union, mem_sdiff]
      by_cases hxD : x ∈ D12
      · simp [hxD, Ne.symm hkH, (show x ∉ sv.U0 from fun h => (mem_sdiff.mp h).2 (hD12B hxD))]
      · simp only [hxD, ite_false, or_false]
        constructor
        · rintro ⟨⟨hxU, _⟩, hcx⟩; exact ⟨hxU, hcx⟩
        · rintro ⟨hxU, hcx⟩
          refine ⟨⟨hxU, fun h => ?_⟩, hcx⟩
          rcases mem_insert.mp h with rfl | hxC
          · exact hkH (hcx.symm.trans (mem_filter.mp hpH0).2)
          · exact hkH (hcx.symm.trans (mem_filter.mp (hC12H0 hxC)).2)
  have hcBigProp : IsProperOn G (V \ Bsmall) r cBig := by
    intro x hx y hy hxy
    by_cases hcx : cBig x = H
    · intro hcy
      have hxH : x ∈ Hbig := by
        have h1 : x ∈ colorClassOn (V \ Bsmall) cBig H := mem_filter.mpr ⟨hx, hcx⟩
        rwa [hcBigClass H hHA, ite_eq_left rfl] at h1
      have hyH : y ∈ Hbig := by
        have h1 : y ∈ colorClassOn (V \ Bsmall) cBig H := mem_filter.mpr ⟨hy, hcy.symm.trans hcx⟩
        rwa [hcBigClass H hHA, ite_eq_left rfl] at h1
      exact hHbigInd x hxH y hyH hxy
    · intro hcy
      have hkx : cBig x ∈ A := hcBigA x hx
      have hx0 : x ∈ colorClassOn sv.U0 sv.env.c (cBig x) := by
        have h1 : x ∈ colorClassOn (V \ Bsmall) cBig (cBig x) := mem_filter.mpr ⟨hx, rfl⟩
        rwa [hcBigClass (cBig x) hkx, ite_eq_right hcx] at h1
      have hy0 : y ∈ colorClassOn sv.U0 sv.env.c (cBig x) := by
        have h1 : y ∈ colorClassOn (V \ Bsmall) cBig (cBig x) := mem_filter.mpr ⟨hy, hcy.symm⟩
        rwa [hcBigClass (cBig x) hkx, ite_eq_right hcx] at h1
      exact sv.env.st.proper x (mem_filter.mp hx0).1 y (mem_filter.mp hy0).1 hxy
        ((mem_filter.mp hx0).2.trans (mem_filter.mp hy0).2.symm)
  -- Export witness `mH` from `Hbig` to `Q := tX.parent H` along `tX := sd.hs.treeOf sd.hs.X`!
  have hEq := savedTwoSync_eq G hSync
  obtain ⟨hS, hc, hD, _, _, _, _, _, _, _, _⟩ := hSync
  set tX := sd.hs.treeOf sd.hs.X
  obtain ⟨htX, _⟩ := hval.1.2.2 sd.hs.X (mem_insert_self _ _)
  rw [← hS, ← hc, ← hD] at htX
  obtain ⟨hQA, hEHQ, hQlt⟩ := htX.2 H (sv.env.hHs hH)
  set Q := tX.parent H
  obtain ⟨mH0, hHQne, hmH00, hmMissQ0⟩ := (AccessTree.edge_iff G sv.U0 sv.env.c H Q).mp hEHQ
  unfold collision_nonadj_exit_fn
  dsimp only
  rw [← hR1.1, ← hR2.1, ← hR1.2.1, ← hEq.1, ← hc, ← hEq.2.1, ← hS]
  cases hfm : CompUtil.findFinset (colorClassOn sv.U0 sv.env.c H)
      (fun z => ∀ y ∈ colorClassOn sv.U0 sv.env.c Q, ¬ G.Adj z y) with
  | none =>
    exfalso; exact CompUtil.findFinset_none hfm mH0 hmH00 hmMissQ0
  | some mH =>
    dsimp only
    obtain ⟨hmH0, hmMissQ⟩ := CompUtil.findFinset_some hfm
    have hmMov : mH ∈ movable G sv.U0 sv.env.c A H := mem_filter.mpr ⟨hmH0, Q, hQA, hHQne.symm, hmMissQ⟩
    have hmHbig : mH ∈ Hbig := mem_union_left _ (mem_sdiff.mpr ⟨hmH0, fun h => by
      rcases mem_insert.mp h with rfl | hmC; exact hpNotMov hmMov; exact (mem_sdiff.mp (hC12sub hmC)).2 hmMov⟩)
    set cMid : Fin n → Fin r :=
      if Q = sv.env.S then cBig
      else
        let Ppath := treePathReq tX sv.env.S (tX.rank Q) Q
        let Usub := (V \ Bsmall).filter (fun x => cBig x ∈ Ppath)
        let cSub := (shiftAlongTree_fn G Usub sv.env.S tX Q cBig).1
        fun x => if x ∈ Usub then cSub x else cBig x
    have hMid : (∀ x ∈ V \ Bsmall, cMid x ∈ A) ∧ IsProperOn G (V \ Bsmall) r cMid ∧
        (colorClassOn (V \ Bsmall) cMid Q).card + 1 = s ∧
        colorClassOn (V \ Bsmall) cMid Q ⊆ colorClassOn sv.U0 sv.env.c Q ∧
        colorClassOn (V \ Bsmall) cMid H = Hbig ∧
        ∀ k ∈ (A.erase Q).erase H, (colorClassOn (V \ Bsmall) cMid k).card = s := by
      by_cases hQS : Q = sv.env.S
      · have hce : cMid = cBig := by simp only [cMid, ite_eq_left hQS]
        rw [hce, hQS]
        refine ⟨hcBigA, hcBigProp, by rw [hcBigClass sv.env.S sv.env.st.hSA, ite_eq_right hHneS.symm]; exact sv.env.st.short,
          by rw [hcBigClass sv.env.S sv.env.st.hSA, ite_eq_right hHneS.symm],
          by rw [hcBigClass H hHA, ite_eq_left rfl], fun k hk => ?_⟩
        rw [hcBigClass k (mem_of_mem_erase (mem_of_mem_erase hk)), ite_eq_right (mem_erase.mp hk).1]
        exact sv.env.st.full k (mem_of_mem_erase hk)
      · set Ppath := treePathReq tX sv.env.S (tX.rank Q) Q
        obtain ⟨hQP, hSP, hPsubA, hPpar, hPrk⟩ := treePathReq_spec htX (tX.rank Q) Q hQA le_rfl
        have hHnotP : H ∉ Ppath := fun hHP => by have := hPrk H hHP; omega
        have hPeq : ∀ k ∈ Ppath, colorClassOn (V \ Bsmall) cBig k = colorClassOn sv.U0 sv.env.c k := fun k hk =>
          by rw [hcBigClass k (hPsubA hk), ite_eq_right (show k ≠ H from fun e => hHnotP (e ▸ hk))]
        set Usub := (V \ Bsmall).filter (fun x => cBig x ∈ Ppath)
        have hClassSub : ∀ k ∈ Ppath, colorClassOn Usub cBig k = colorClassOn (V \ Bsmall) cBig k := fun k hk => by
          ext x; simp only [colorClassOn, Usub, mem_filter]
          exact ⟨fun ⟨⟨hx, _⟩, hcx⟩ => ⟨hx, hcx⟩, fun ⟨hx, hcx⟩ => ⟨⟨hx, hcx ▸ hk⟩, hcx⟩⟩
        have htPsub : Valid Ppath sv.env.S (AccessTree.edge G Usub cBig) tX := by
          refine ⟨hSP, fun w hw => ?_⟩
          obtain ⟨hp, hE0, hlt⟩ := hPpar w hw
          refine ⟨hp, ?_, hlt⟩
          obtain ⟨u, hne', hu, hmiss⟩ := (AccessTree.edge_iff G sv.U0 sv.env.c w (tX.parent w)).mp hE0
          exact (AccessTree.edge_iff G Usub cBig w (tX.parent w)).mpr
            ⟨u, hne', (hClassSub w (mem_of_mem_erase hw)).symm ▸ (hPeq w (mem_of_mem_erase hw)).symm ▸ hu,
             fun z hz => hmiss z (hPeq (tX.parent w) hp ▸ hClassSub (tX.parent w) hp ▸ hz)⟩
        obtain ⟨_, _, hcSubA, hcSubP, hcSubShort, hcSubFull, ⟨_, _, hcSubQeq, _⟩, _⟩ :=
          shiftAlongTree_fn_spec (s := s) G (fun x hx => (mem_filter.mp hx).2)
            (fun x hx y hy => hcBigProp x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
            (by rw [hClassSub sv.env.S hSP, hPeq sv.env.S hSP]; exact sv.env.st.short)
            (fun k hk => by rw [hClassSub k (mem_of_mem_erase hk), hPeq k (mem_of_mem_erase hk)]; exact sv.env.st.full k (mem_erase.mpr ⟨(mem_erase.mp hk).1, hPsubA (mem_of_mem_erase hk)⟩))
            htPsub (mem_erase.mpr ⟨hQS, hQP⟩)
        set cSub := (shiftAlongTree_fn G Usub sv.env.S tX Q cBig).1
        have hce : cMid = fun x => if x ∈ Usub then cSub x else cBig x := by
          simp only [cMid, ite_eq_right hQS]; rfl
        rw [hce]
        let cMid' : Fin n → Fin r := fun x => if x ∈ Usub then cSub x else cBig x
        have hcMidClass : ∀ k ∈ A, colorClassOn (V \ Bsmall) cMid' k =
            if k ∈ Ppath then colorClassOn Usub cSub k else colorClassOn (V \ Bsmall) cBig k := fun k _ => by
          ext x; by_cases hkP : k ∈ Ppath
          · rw [ite_eq_left hkP]; simp only [colorClassOn, mem_filter, cMid']
            by_cases hxS : x ∈ Usub
            · simp [hxS, (mem_filter.mp hxS).1]
            · rw [ite_eq_right hxS]; exact iff_of_false (fun ⟨hx1, hcx⟩ => hxS (mem_filter.mpr ⟨hx1, hcx ▸ hkP⟩)) (fun ⟨h, _⟩ => hxS h)
          · rw [ite_eq_right hkP]; simp only [colorClassOn, mem_filter, cMid']
            by_cases hxS : x ∈ Usub
            · rw [ite_eq_left hxS]
              exact iff_of_false (fun ⟨_, hcx⟩ => hkP (hcx ▸ hcSubA x hxS)) (fun ⟨_, hcx⟩ => hkP (hcx ▸ (mem_filter.mp hxS).2))
            · rw [ite_eq_right hxS]
        refine ⟨fun x hx => by
            by_cases hxS : x ∈ Usub
            · simp only [ite_eq_left hxS]; exact hPsubA (hcSubA x hxS)
            · simp only [ite_eq_right hxS]; exact hcBigA x hx,
          fun x hx y hy hxy => by
            by_cases hxS : x ∈ Usub <;> by_cases hyS : y ∈ Usub
            · simp only [ite_eq_left hxS, ite_eq_left hyS]; exact hcSubP x hxS y hyS hxy
            · simp only [ite_eq_left hxS, ite_eq_right hyS]; exact fun e => hyS (mem_filter.mpr ⟨hy, e ▸ hcSubA x hxS⟩)
            · simp only [ite_eq_right hxS, ite_eq_left hyS]; exact fun e => hxS (mem_filter.mpr ⟨hx, e.symm ▸ hcSubA y hyS⟩)
            · simp only [ite_eq_right hxS, ite_eq_right hyS]; exact hcBigProp x hx y hy hxy,
          by rw [hcMidClass Q hQA, ite_eq_left hQP]; exact hcSubShort,
          by rw [hcMidClass Q hQA, ite_eq_left hQP, hcSubQeq, hClassSub Q hQP, hPeq Q hQP]; exact erase_subset _ _,
          by rw [hcMidClass H hHA, ite_eq_right hHnotP, hcBigClass H hHA, ite_eq_left rfl],
          fun k hk => by
            have hkA : k ∈ A := mem_of_mem_erase (mem_of_mem_erase hk)
            rw [hcMidClass k hkA]
            by_cases hkP : k ∈ Ppath
            · rw [ite_eq_left hkP]; exact hcSubFull k (mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hk)).1, hkP⟩)
            · rw [ite_eq_right hkP, hcBigClass k hkA, ite_eq_right (mem_erase.mp hk).1]
              exact sv.env.st.full k (mem_erase.mpr ⟨fun e => hkP (e ▸ hSP), hkA⟩)⟩
    obtain ⟨hcMidA, hcMidProp, hcMidShort, hcMidQsub, hcMidHeq, hcMidFull⟩ := hMid
    have hmU : mH ∈ V \ Bsmall := (mem_filter.mp (hcMidHeq.symm ▸ hmHbig)).1
    set c2 : Fin n → Fin r := Function.update cMid mH Q
    have hc2A : ∀ x ∈ V \ Bsmall, c2 x ∈ A := fun x hx => by
      by_cases hxm : x = mH
      · subst x; simp [c2, hQA]
      · simp [c2, hxm, hcMidA x hx]
    have hc2Prop : IsProperOn G (V \ Bsmall) r c2 := fun x hx y hy hxy => by
      by_cases hxm : x = mH <;> by_cases hym : y = mH
      · exact (G.ne_of_adj hxy (hxm.trans hym.symm)).elim
      · subst x; simp only [c2, Function.update_self, Function.update_of_ne hym]
        intro e; exact hmMissQ y (hcMidQsub (mem_filter.mpr ⟨hy, e.symm⟩)) hxy
      · subst y; simp only [c2, Function.update_self, Function.update_of_ne hxm]
        intro e; exact hmMissQ x (hcMidQsub (mem_filter.mpr ⟨hx, e⟩)) hxy.symm
      · simp only [c2, Function.update_of_ne hxm, Function.update_of_ne hym]; exact hcMidProp x hx y hy hxy
    have hc2Card : ∀ k ∈ A, (colorClassOn (V \ Bsmall) c2 k).card = s := by
      intro k hk
      by_cases hkQ : k = Q
      · subst k
        have heq : colorClassOn (V \ Bsmall) c2 Q = insert mH (colorClassOn (V \ Bsmall) cMid Q) := by
          ext x; simp only [colorClassOn, mem_filter, mem_insert, c2]
          by_cases hxm : x = mH
          · subst x; simp [hmU]
          · simp [hxm]
        have hmNotQ : mH ∉ colorClassOn (V \ Bsmall) cMid Q := fun h =>
          hHQne ((mem_filter.mp (hcMidHeq.symm ▸ hmHbig)).2.symm.trans (mem_filter.mp h).2)
        rw [heq, card_insert_of_notMem hmNotQ]; exact hcMidShort
      · by_cases hkH : k = H
        · subst k
          have heq : colorClassOn (V \ Bsmall) c2 H = Hbig.erase mH := by
            rw [← hcMidHeq]; ext x; simp only [colorClassOn, mem_filter, mem_erase, c2]
            by_cases hxm : x = mH
            · subst x; simp [hHQne.symm]
            · simp [hxm]
          rw [heq, card_erase_of_mem hmHbig, hHbigCard]; omega
        · have heq : colorClassOn (V \ Bsmall) c2 k = colorClassOn (V \ Bsmall) cMid k := by
            ext x; simp only [colorClassOn, mem_filter, c2]
            by_cases hxm : x = mH
            · subst x; simp [Ne.symm hkQ, (show cMid mH ≠ k from (mem_filter.mp (hcMidHeq.symm ▸ hmHbig)).2.symm ▸ Ne.symm hkH)]
            · simp [hxm]
          rw [heq]; exact hcMidFull k (mem_erase.mpr ⟨hkH, mem_erase.mpr ⟨hkQ, hk⟩⟩)
    have hg : IsEqualOn G Bsmall 2 (balanceTwo G Bsmall s) := balanceTwo_spec G hBsmallCard hBsmallBip hBsmallDeg
    have hgCard : ∀ j : Fin 2, (colorClassOn Bsmall (balanceTwo G Bsmall s) j).card = s :=
      equal_class_card G (by omega) hBsmallCard hg
    set f := mergeColor Bsmall A hB c2 (balanceTwo G Bsmall s)
    obtain ⟨hfProp, hfAcc, hfInacc⟩ := mergeColor_spec G hBsmallSubV hc2A hc2Prop hg.1
    change IsEqualOn G V r f
    exact ⟨hfProp, fun k1 k2 => by
      have hc' : ∀ k : Fin r, (colorClassOn V f k).card = s := fun k => by
        by_cases hkA : k ∈ A
        · rw [hfAcc k hkA]; exact hc2Card k hkA
        · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB hkA; rw [hfInacc j]; exact hgCard j
      rw [hc' k1, hc' k2]⟩

/-- Outcome of computable `collision_deg1_twoC_fn`. -/
inductive CollisionOut (n r : ℕ) : Type where
  | exit (ex : PhaseExit n r)
  | improve (sd' : SavedTwoData n r)
  | ok

/-- Computable Lemma 9.10 Part 3 degree-1 collision check (`collision_deg1_twoC_fn`). -/
def collision_deg1_twoC_fn (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (H : Fin r) (y : Fin n) (rdY rdT : ReqReportData n r) : CollisionOut n r :=
  if 2 ≤ degIn G sd.C rdY.pEnd then .ok
  else
    match rdT.steps.getLast? with
    | none => .ok
    | some stLast =>
      let Oy := (sd.B ∪ contIns rdY.steps) \ deps y rdY.steps
      let B1y := insert rdY.pEnd Oy
      let bal : Unit → (Fin n → Fin 2) × Option FixedSchedule.CallTree :=
        fun _ => (balanceTwo G (B1y.erase stLast.u) s, none)
      match soloExchange G V B1y A hB sd.hs.S H (sd.hs.treeOf H) rdY.c1 stLast.u stLast.p bal with
      | some (ex, _) => .exit ex
      | none =>
        let B2 := insert stLast.p (B1y.erase stLast.u)
        let c2 := Function.update rdY.c1 stLast.u H
        let sched2 := (applySteps sd.exh.sched rdY.steps).set stLast.idx { u1 := stLast.p, u2 := stLast.v, c := stLast.c }
        match testBipartiteReplay_fn G (s := s) V B2 A hB sd H c2 sched2 with
        | .exit ex => .exit ex
        | .improve sd' => .improve sd'
        | .none => .ok

set_option maxHeartbeats 2800000 in
theorem collision_deg1_twoC_fn_spec {V : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {sd : SavedTwoData n r} {H : Fin r} {y t : Fin n} {rdY rdT : ReqReportData n r}
    (sv : SavedTwo G V A s) (hval : sd.Valid G V A s) (hSync : SavedTwoSync G sv sd)
    (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (rY : ReqReport G sv H y) (rT : ReqReport G sv H t)
    (hRY : ReqReportSync G rY rdY) (hRT : ReqReportSync G rT rdT)
    (hyY : y ∈ sv.Y) (hytNe : y ≠ t) (hytAdj : G.Adj y t)
    (hyDeg1 : degIn G sv.B y = 1) (htDeg1 : degIn G sv.B t = 1)
    (hSameEnd : rY.pEnd = rT.pEnd) :
    match collision_deg1_twoC_fn G s V A hB sd H y rdY rdT with
    | .exit ex => ex.Valid G V A s
    | .improve sd' =>
      sd'.Valid G V A s ∧
      replayIndex n sd.m (sd.Y G).card < replayIndex n sd'.m (sd'.Y G).card
    | .ok => 2 ≤ degIn G sv.C rY.pEnd := by
  have hEq := savedTwoSync_eq G hSync
  have ⟨hS, hc, hD, _, hHs, _, _, _, _, _, hSched⟩ := hSync
  unfold collision_deg1_twoC_fn
  rw [← hEq.2.2.2.2.2.1, ← hRY.2.1]
  by_cases h2C : 2 ≤ degIn G sv.C rY.pEnd
  · rw [ite_eq_left h2C]; exact h2C
  · rw [ite_eq_right h2C]
    -- Suppose `degIn G sv.C p < 2`: then `rY.isOdd = true` (by `rY.hBipStop`)!
    have hH : H ∈ sv.env.Hs := rY.hValid.hH
    have hHA : H ∈ A := mem_of_mem_erase (sv.env.hHs hH)
    set H0 := colorClassOn sv.U0 sv.env.c H
    set p := rY.pEnd
    have hOddY : rY.isOdd = true := by
      cases h : rY.isOdd with
      | true => rfl
      | false => exact (h2C (rY.hBipStop h hyY)).elim
    obtain ⟨hpNotOy, st1y, hbipOy, hdegB1y, hAllCy, hOther1y, hH1yForm, hMovKeepy,
      hKySub, hKyNon, _, hKyClosed, _, hQyDeg, hQyClosed, hcEndC, _, _, hOyFin, _⟩ := rY.hOddData hOddY
    set Oy := (sv.B ∪ contIns rY.steps) \ deps y rY.steps
    set B1y := insert p Oy
    have hDisjBH0 : Disjoint sv.B H0 :=
      Finset.disjoint_left.mpr fun x hxB hxH => (mem_sdiff.mp (mem_filter.mp hxH).1).2 hxB
    have hSchedProps := sched_items_disjoint_and_notC G sv hd
    obtain ⟨hDisjIdx, hDisjCont, hDisjDeps, hpNotCT, _⟩ := collision_disjoint G sv hd rY rT hytNe
    -- `{y, t}` is an isolated edge in `sv.B`, so `t` is ISOLATED in `Oy`!
    have htInOy : t ∈ Oy := mem_sdiff.mpr ⟨mem_union_left _ (sv.exh.hDsub rT.hValid.hyD), fun h =>
      Finset.disjoint_left.mp hDisjDeps h (mem_insert_self t _)⟩
    have hyNbrB : nbrsIn G sv.B y = {t} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨sv.exh.hDsub rT.hValid.hyD, hytAdj⟩))
        (by rw [card_singleton]; unfold degIn at hyDeg1; exact hyDeg1.le)).symm
    have htNbrB : nbrsIn G sv.B t = {y} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨sv.exh.hDsub rY.hValid.hyD, hytAdj.symm⟩))
        (by rw [card_singleton]; unfold degIn at htDeg1; exact htDeg1.le)).symm
    have htIsoOy : ∀ z ∈ Oy, ¬ G.Adj t z := fun z hz htz => by
      obtain ⟨hzU, hzNotD⟩ := mem_sdiff.mp hz
      rcases mem_union.mp hzU with hzB | hzC
      · have hzEq : z = y := mem_singleton.mp (htNbrB ▸ (mem_nbrsIn G).mpr ⟨hzB, htz⟩)
        exact hzNotD (by rw [hzEq]; exact mem_insert_self y _)
      · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzC)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
        have hSj := rY.hValid.hSteps j hj
        have htM : t ∈ ({prevDepAt y rY.steps j, rY.steps[j].u, rY.steps[j].v} : Finset (Fin n)) :=
          hSj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨sv.exh.hDsub rT.hValid.hyD, htz.symm⟩
        rcases mem_insert.mp htM with h1 | h2
        · have hPrevIn : prevDepAt y rY.steps j ∈ deps y rY.steps := by
            cases j with
            | zero => exact mem_insert_self _ _
            | succ k =>
              simp only [prevDepAt, show k < rY.steps.length from by omega, ↓reduceDIte]
              exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨rY.steps[k], List.getElem_mem (by omega), rfl⟩))
          exact Finset.disjoint_left.mp hDisjDeps (h1 ▸ hPrevIn) (mem_insert_self t _)
        · rw [hSj.2.2.2.2.2.1] at h2
          rcases mem_insert.mp h2 with ha | hb
          · exact (mem_sdiff.mp (hSchedProps.1 _ hSj.1).1).2 (ha ▸ rT.hValid.hyD)
          · exact (mem_sdiff.mp (hSchedProps.1 _ hSj.1).2.1).2 ((mem_singleton.mp hb) ▸ rT.hValid.hyD)
    -- Therefore `rT.steps ≠ []` (if `rT.steps = []`, `G.Adj t p`, so `p` sees `t` + 2 neighbors in `K ⊆ Oy.erase t`, deg `≥ 3`!)
    have hTnonempty : rT.steps ≠ [] := by
      intro hEmpty
      have htp : G.Adj t p := by have h := rT.hLastAdj; rw [← hSameEnd, lastDep, hEmpty] at h; simpa using h
      have htNotK : t ∉ rY.K := fun htK => by
        have h2 := (hQyDeg t (mem_insert_of_mem htK)).2
        have hsub : nbrsIn G B1y t ⊆ {p} := fun z hz => by
          obtain ⟨hzB, htz⟩ := (mem_nbrsIn G).mp hz
          rcases mem_insert.mp hzB with rfl | hzO; exact mem_singleton_self p; exact (htIsoOy z hzO htz).elim
        have := card_le_card hsub; unfold degIn at h2; simp at this; omega
      have hSubP : insert t (nbrsIn G rY.K p) ⊆ nbrsIn G B1y p :=
        insert_subset ((mem_nbrsIn G).mpr ⟨mem_insert_of_mem htInOy, htp.symm⟩) fun z hz =>
          (mem_nbrsIn G).mpr ⟨mem_insert_of_mem (hKySub ((mem_nbrsIn G).mp hz).1), ((mem_nbrsIn G).mp hz).2⟩
      have htNotNK : t ∉ nbrsIn G rY.K p := fun h => htNotK ((mem_nbrsIn G).mp h).1
      have hKp2 : (nbrsIn G rY.K p).card = 2 := by
        have h2 := (hQyDeg p (mem_insert_self p rY.K)).1
        have heq : nbrsIn G (insert p rY.K) p = nbrsIn G rY.K p := by
          ext z; simp only [mem_nbrsIn, mem_insert]
          constructor; rintro ⟨rfl | h1, h2'⟩; exact (G.loopless.irrefl _ h2').elim; exact ⟨h1, h2'⟩
          rintro ⟨h1, h2'⟩; exact ⟨Or.inr h1, h2'⟩
        unfold degIn at h2; rwa [← heq]
      have h3 := card_le_card hSubP; rw [card_insert_of_notMem htNotNK, hKp2] at h3
      have hle2 := hdegB1y p (mem_insert_self p Oy); unfold degIn at hle2; omega
    -- Let `stLast = rT.steps[k]` (`k = rT.steps.length - 1`) with `u = stLast.u, v = stLast.v, g = stLast.p, idx = stLast.idx`!
    have hTpos : 0 < rT.steps.length := List.length_pos_iff.mpr hTnonempty
    set k := rT.steps.length - 1
    have hkLt : k < rT.steps.length := by omega
    set stLast := rT.steps[k]
    set u := stLast.u
    set v := stLast.v
    set g := stLast.p
    set idx := stLast.idx
    have hSL := rT.hValid.hSteps k hkLt
    have hLastU : lastDep t rT.steps = u := by
      unfold lastDep; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hkLt]
    have hup : G.Adj u p := hLastU ▸ hSameEnd ▸ rT.hLastAdj
    have huNbrH0 : nbrsIn G H0 u = {g, p} ∧ g ≠ p := by
      have h := rT.hLastNbrH k hkLt (by omega); rwa [← hSameEnd] at h
    have huB : u ∈ sv.B := by
      have hm : u ∈ ({sv.exh.sched[idx].u1, sv.exh.sched[idx].u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_self _ _
      rcases mem_insert.mp hm with h1 | h2; exact h1 ▸ (mem_sdiff.mp (hSchedProps.1 idx hSL.1).1).1
      exact (mem_singleton.mp h2) ▸ (mem_sdiff.mp (hSchedProps.1 idx hSL.1).2.1).1
    have hvB : v ∈ sv.B := by
      have hm : v ∈ ({sv.exh.sched[idx].u1, sv.exh.sched[idx].u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hm with h1 | h2; exact h1 ▸ (mem_sdiff.mp (hSchedProps.1 idx hSL.1).1).1
      exact (mem_singleton.mp h2) ▸ (mem_sdiff.mp (hSchedProps.1 idx hSL.1).2.1).1
    -- `{u, v}` is an ISOLATED EDGE in `sv.B`, untouched in `rY`, and `rY.K = {u, v}`!
    have hidxNotY : idx ∉ repIdxs rY.steps := fun h =>
      Finset.disjoint_left.mp hDisjIdx h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨stLast, List.getElem_mem hkLt, rfl⟩))
    have huInOy : u ∈ Oy := mem_sdiff.mpr ⟨mem_union_left _ huB, fun h =>
      Finset.disjoint_left.mp hDisjDeps h (mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨stLast, List.getElem_mem hkLt, rfl⟩)))⟩
    have hvInOy : v ∈ Oy := mem_sdiff.mpr ⟨mem_union_left _ hvB, fun h => by
      rcases mem_insert.mp h with rfl | hU
      · exact (mem_sdiff.mp (hSchedProps.1 idx hSL.1).1).2 (by
          have hm : v ∈ ({sv.exh.sched[idx].u1, sv.exh.sched[idx].u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hm with h1 | h2; exact h1 ▸ rY.hValid.hyD
          exact ((mem_sdiff.mp (hSchedProps.1 idx hSL.1).2.1).2 ((mem_singleton.mp h2) ▸ rY.hValid.hyD)).elim)
      · obtain ⟨stY, hstY, hvEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hU)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hstY
        have hSj := rY.hValid.hSteps j hj
        have hneI : idx ≠ rY.steps[j].idx := fun e => hidxNotY (e ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨rY.steps[j], List.getElem_mem hj, rfl⟩))
        have hD := hSchedProps.2 idx hSL.1 rY.steps[j].idx hSj.1 hneI
        have hm1 : v ∈ ({(sv.exh.sched[idx]'hSL.1).u1, (sv.exh.sched[idx]'hSL.1).u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
        have hm2 : v ∈ ({(sv.exh.sched[rY.steps[j].idx]'hSj.1).u1, (sv.exh.sched[rY.steps[j].idx]'hSj.1).u2} : Finset (Fin n)) := hvEq ▸ (hSj.2.2.2.2.2.1 ▸ mem_insert_self _ _)
        rcases mem_insert.mp hm1 with ha | ha2 <;> rcases mem_insert.mp hm2 with hb | hb2
        · exact hD.1 (ha.symm.trans hb)
        · exact hD.2.1 (ha.symm.trans (mem_singleton.mp hb2))
        · exact hD.2.2.1 ((mem_singleton.mp ha2).symm.trans hb)
        · exact hD.2.2.2.1 ((mem_singleton.mp ha2).symm.trans (mem_singleton.mp hb2))⟩
    have hvNbrB : nbrsIn G sv.B v = {u} := by
      have hvtNot : ¬ G.Adj t v := fun h => by
        have hvy : v = y := mem_singleton.mp (htNbrB ▸ (mem_nbrsIn G).mpr ⟨hvB, h⟩)
        exact (mem_sdiff.mp hvInOy).2 (by rw [hvy]; exact mem_insert_self y _)
      ext z; simp only [mem_nbrsIn, mem_singleton]
      constructor
      · rintro ⟨hzB, hvz⟩
        have hzt : z ≠ t := fun e => hvtNot (e ▸ hvz).symm
        exact mem_singleton.mp (hSL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨mem_erase.mpr ⟨hzt, hzB⟩, hvz⟩)
      · rintro rfl; exact ⟨huB, hSL.2.2.2.2.2.2.2.2.2.1.symm⟩
    have huvNoYCont : ∀ z ∈ contIns rY.steps, ¬ G.Adj u z ∧ ¬ G.Adj v z := fun z hz => by
      obtain ⟨stY, hstY, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hstY
      have hSj := rY.hValid.hSteps j hj
      have hneI : idx ≠ rY.steps[j].idx := fun e => hidxNotY (e ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨rY.steps[j], List.getElem_mem hj, rfl⟩))
      have hD := hSchedProps.2 idx hSL.1 rY.steps[j].idx hSj.1 hneI
      have hPrevNotUV : prevDepAt y rY.steps j ∉ ({u, v} : Finset (Fin n)) := fun h => by
        have hPrevIn : prevDepAt y rY.steps j ∈ deps y rY.steps := by
          cases j with
          | zero => exact mem_insert_self _ _
          | succ l =>
            simp only [prevDepAt, show l < rY.steps.length from by omega, ↓reduceDIte]
            exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨rY.steps[l], List.getElem_mem (by omega), rfl⟩))
        rcases mem_insert.mp h with h1 | h2
        · exact (mem_sdiff.mp huInOy).2 (h1 ▸ hPrevIn)
        · exact (mem_sdiff.mp hvInOy).2 ((mem_singleton.mp h2) ▸ hPrevIn)
      have hNotPair : ∀ a ∈ ({u, v} : Finset (Fin n)), a ∉ ({rY.steps[j].u, rY.steps[j].v} : Finset (Fin n)) := by
        intro a ha hb
        rw [hSL.2.2.2.2.2.1] at ha; rw [hSj.2.2.2.2.2.1] at hb
        rcases mem_insert.mp ha with h1 | h2 <;> rcases mem_insert.mp hb with h3 | h4
        · exact hD.1 (h1.symm.trans h3)
        · exact hD.2.1 (h1.symm.trans (mem_singleton.mp h4))
        · exact hD.2.2.1 ((mem_singleton.mp h2).symm.trans h3)
        · exact hD.2.2.2.1 ((mem_singleton.mp h2).symm.trans (mem_singleton.mp h4))
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hm : u ∈ ({prevDepAt y rY.steps j, rY.steps[j].u, rY.steps[j].v} : Finset (Fin n)) :=
          hSj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨huB, h.symm⟩
        rcases mem_insert.mp hm with h1 | h2
        · exact hPrevNotUV (h1 ▸ mem_insert_self _ _)
        · exact hNotPair u (mem_insert_self _ _) h2
      · have hm : v ∈ ({prevDepAt y rY.steps j, rY.steps[j].u, rY.steps[j].v} : Finset (Fin n)) :=
          hSj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨hvB, h.symm⟩
        rcases mem_insert.mp hm with h1 | h2
        · exact hPrevNotUV (h1 ▸ mem_insert_of_mem (mem_singleton_self _))
        · exact hNotPair v (mem_insert_of_mem (mem_singleton_self _)) h2
    have huIsoOy : nbrsIn G Oy u = {v} := by
      ext z; simp only [mem_nbrsIn, mem_singleton]
      constructor
      · rintro ⟨hzO, huz⟩
        rcases mem_union.mp (mem_sdiff.mp hzO).1 with hzB | hzC
        · exact mem_singleton.mp (hSL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨hzB, huz⟩)
        · exact ((huvNoYCont z hzC).1 huz).elim
      · rintro rfl; exact ⟨hvInOy, hSL.2.2.2.2.2.2.2.2.2.1⟩
    have hvIsoOy : nbrsIn G Oy v = {u} := by
      ext z; simp only [mem_nbrsIn, mem_singleton]
      constructor
      · rintro ⟨hzO, hvz⟩
        rcases mem_union.mp (mem_sdiff.mp hzO).1 with hzB | hzC
        · exact mem_singleton.mp (hvNbrB ▸ (mem_nbrsIn G).mpr ⟨hzB, hvz⟩)
        · exact ((huvNoYCont z hzC).2 hvz).elim
      · rintro rfl; exact ⟨huInOy, hSL.2.2.2.2.2.2.2.2.2.1.symm⟩
    -- Since `p` sees `u ∈ Oy` and `{u, v}` is an isolated edge in `Oy`, `rY.K = {u, v}` and `G.Adj p v`!
    have huNeP : u ≠ p := fun e => hpNotOy (show rY.pEnd ∈ Oy from (show u = rY.pEnd from e) ▸ huInOy)
    have hvNeP : v ≠ p := fun e => hpNotOy (show rY.pEnd ∈ Oy from (show v = rY.pEnd from e) ▸ hvInOy)
    have huInQy : u ∈ insert p rY.K := hQyClosed p (mem_insert_self p rY.K) u (mem_insert_of_mem huInOy) hup.symm
    have huInKy : u ∈ rY.K := (mem_insert.mp huInQy).resolve_left huNeP
    have hvInQy : v ∈ insert p rY.K := hQyClosed u (mem_insert_of_mem huInKy) v (mem_insert_of_mem hvInOy) hSL.2.2.2.2.2.2.2.2.2.1
    have hvInKy : v ∈ rY.K := (mem_insert.mp hvInQy).resolve_left hvNeP
    have hpv : G.Adj p v := by
      have hv2 := (hQyDeg v (mem_insert_of_mem hvInKy)).2
      by_contra hno
      have hsub : nbrsIn G B1y v ⊆ {u} := fun z hz => by
        obtain ⟨hzB, hvz⟩ := (mem_nbrsIn G).mp hz
        rcases mem_insert.mp hzB with rfl | hzO; exact (hno hvz.symm).elim; exact hvIsoOy ▸ (mem_nbrsIn G).mpr ⟨hzO, hvz⟩
      have := card_le_card hsub; unfold degIn at hv2; simp at this; omega
    -- Now `B1y.erase u = insert p (Oy.erase u)` is BIPARTITE with `{p, v}` as an ISOLATED EDGE!
    have hB1yErEq : B1y.erase u = insert p (Oy.erase u) := by
      ext z; simp only [B1y, mem_erase, mem_insert]
      by_cases hzp : z = p
      · subst z; simp [huNeP.symm]
      · simp [hzp]
    have hpIsoEr : nbrsIn G (B1y.erase u) p = {v} := by
      have hp2 := (hQyDeg p (mem_insert_self p rY.K)).2
      have hpair : ({u, v} : Finset (Fin n)) ⊆ nbrsIn G B1y p :=
        insert_subset ((mem_nbrsIn G).mpr ⟨mem_insert_of_mem huInOy, hup.symm⟩)
          (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨mem_insert_of_mem hvInOy, hpv⟩))
      have hpNbrB1y : nbrsIn G B1y p = {u, v} :=
        (eq_of_subset_of_card_le hpair (by rw [card_pair hSL.2.2.2.2.2.2.1]; unfold degIn at hp2; omega)).symm
      ext z; simp only [mem_nbrsIn, mem_erase, mem_singleton]
      constructor
      · rintro ⟨⟨hzu, hzB⟩, hpz⟩
        have hm : z ∈ ({u, v} : Finset (Fin n)) := hpNbrB1y ▸ (mem_nbrsIn G).mpr ⟨hzB, hpz⟩
        exact (mem_insert.mp hm).resolve_left hzu |> mem_singleton.mp
      · rintro rfl; exact ⟨⟨hSL.2.2.2.2.2.2.1.symm, mem_insert_of_mem hvInOy⟩, hpv⟩
    have hvIsoEr : nbrsIn G (B1y.erase u) v = {p} := by
      ext z; simp only [mem_nbrsIn, mem_erase, mem_singleton]
      constructor
      · rintro ⟨⟨hzu, hzB⟩, hvz⟩
        rcases mem_insert.mp hzB with rfl | hzO
        · rfl
        · exact (hzu (mem_singleton.mp (hvIsoOy ▸ (mem_nbrsIn G).mpr ⟨hzO, hvz⟩))).elim
      · rintro rfl; exact ⟨⟨huNeP.symm, mem_insert_self p Oy⟩, hpv.symm⟩
    have hB1yErBip : IsBipartiteOn G (B1y.erase u) := by
      rw [hB1yErEq]
      have hdeg1 : degIn G (Oy.erase u) p ≤ 1 := by
        have hsub : nbrsIn G (Oy.erase u) p ⊆ nbrsIn G (B1y.erase u) p := fun z hz =>
          (mem_nbrsIn G).mpr ⟨hB1yErEq.symm ▸ mem_insert_of_mem ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩
        have := card_le_card hsub; rw [hpIsoEr] at this; simpa [degIn] using this
      exact isBipartiteOn_insert_le_one G (isBipartiteOn_subset G (erase_subset u Oy) hbipOy) hdeg1
    -- Exchange `u` with `g` in `(c1y, B1y)` via `soloExchange`!
    have hgH0 : g ∈ H0 := (mem_sdiff.mp hSL.2.1).1
    have hgNotContY : g ∉ contIns rY.steps := fun h =>
      Finset.disjoint_left.mp hDisjCont h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨stLast, List.getElem_mem hkLt, rfl⟩))
    have hgpNe : g ≠ rY.pEnd := huNbrH0.2
    have hgInH1y : g ∈ colorClassOn (V \ B1y) rY.c1 H := by
      rw [hH1yForm]; exact mem_sdiff.mpr ⟨mem_union_left _ hgH0, by simp [hgpNe, hgNotContY]⟩
    have huSoloH1y : nbrsIn G (colorClassOn (V \ B1y) rY.c1 H) u = {g} := by
      ext z; simp only [mem_nbrsIn, mem_singleton]
      constructor
      · rintro ⟨hzH, huz⟩
        rw [hH1yForm] at hzH; obtain ⟨hzU, hzNot⟩ := mem_sdiff.mp hzH
        rcases mem_union.mp hzU with hzH0 | hzDy
        · have hm : z ∈ ({g, p} : Finset (Fin n)) := huNbrH0.1 ▸ (mem_nbrsIn G).mpr ⟨hzH0, huz⟩
          rcases mem_insert.mp hm with rfl | h2
          · rfl
          · exact (hzNot ((mem_singleton.mp h2) ▸ mem_insert_self _ _)).elim
        · have hzv : z = v := mem_singleton.mp (hSL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨(by
            rcases mem_insert.mp hzDy with rfl | hU
            · exact sv.exh.hDsub rY.hValid.hyD
            · obtain ⟨stY, hstY, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hU)
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hstY
              have hSj := rY.hValid.hSteps j hj
              have hm : rY.steps[j].u ∈ ({sv.exh.sched[rY.steps[j].idx].u1, sv.exh.sched[rY.steps[j].idx].u2} : Finset (Fin n)) := hSj.2.2.2.2.2.1 ▸ mem_insert_self _ _
              rcases mem_insert.mp hm with h1 | h2; exact h1 ▸ (mem_sdiff.mp (hSchedProps.1 _ hSj.1).1).1
              exact (mem_singleton.mp h2) ▸ (mem_sdiff.mp (hSchedProps.1 _ hSj.1).2.1).1), huz⟩)
          exact ((mem_sdiff.mp hvInOy).2 (hzv ▸ hzDy)).elim
      · rintro rfl; exact ⟨hgInH1y, hSL.2.2.2.2.2.2.2.1.symm⟩
    -- Obtain valid access tree `tH` for `(c1y, B1y)` (valid since `hOther1y` and `hMovKeepy`!)
    set tH := sd.hs.treeOf H
    obtain ⟨htH0, hHleaf⟩ := hval.1.2.2 H (mem_insert_of_mem (hHs ▸ hH))
    rw [← hS, ← hc, ← hD] at htH0
    rw [← hS] at hHleaf
    have htH1y : Valid A sv.env.S (AccessTree.edge G (V \ B1y) rY.c1) tH := by
      refine ⟨htH0.1, fun w hw => ?_⟩
      obtain ⟨hpA, hE0, hlt⟩ := htH0.2 w hw
      refine ⟨hpA, ?_, hlt⟩
      obtain ⟨z, hne', hz0, hmiss0⟩ := (AccessTree.edge_iff G sv.U0 sv.env.c w (tH.parent w)).mp hE0
      have hpNeH : tH.parent w ≠ H := fun e => by
        have hm : tH.parent w ∈ internal A sv.env.S tH := mem_image.mpr ⟨w, hw, rfl⟩
        rw [e] at hm; exact hHleaf hm
      have hpEq := hOther1y (tH.parent w) (mem_erase.mpr ⟨hpNeH, hpA⟩)
      apply (AccessTree.edge_iff G (V \ B1y) rY.c1 w (tH.parent w)).mpr
      refine ⟨z, hne', ?_, fun q hq => hmiss0 q (hpEq ▸ hq)⟩
      by_cases hwH : w = H
      · subst w; exact hMovKeepy (mem_filter.mpr ⟨hz0, tH.parent H, hpA, hne'.symm, hmiss0⟩)
      · rw [hOther1y w (mem_erase.mpr ⟨hwH, mem_of_mem_erase hw⟩)]; exact hz0
    have hB1yErCard : (B1y.erase u).card = 2 * s := by
      rw [card_erase_of_mem (mem_insert_of_mem huInOy), st1y.dcard]; omega
    have hbalEr : IsEqualOn G (B1y.erase u) 2 (balanceTwo G (B1y.erase u) s) :=
      balanceTwo_spec G hB1yErCard hB1yErBip
        (fun x hx => (degIn_mono G (erase_subset u B1y) x).trans (hdegB1y x (mem_of_mem_erase hx)))
    let bal : Unit → (Fin n → Fin 2) × Option FixedSchedule.CallTree :=
      fun _ => (balanceTwo G (B1y.erase u) s, none)
    have hExSpec := soloExchange_spec G (hB := hB) (bal := bal) st1y hd
      (Or.inr ⟨sv.env.hHs hH, htH1y, hHleaf⟩) (mem_insert_of_mem huInOy) hgInH1y huSoloH1y
      ⟨hbalEr, oracleTreeOk_none 2 B1y.card s⟩
    have hGetLastT : rdT.steps.getLast? = some stLast := by
      rw [← hRT.1, List.getLast?_eq_getElem?, List.getElem?_eq_getElem hkLt]
    rw [hGetLastT]; dsimp only
    rw [← hEq.1, ← hRY.1, ← hRY.2.2.2.2.1, ← hS, ← hSched]
    cases hres : soloExchange G V B1y A hB sv.env.S H tH rY.c1 u g bal with
    | some p' =>
      dsimp only; exact (hExSpec.1 p'.1 p'.2 hres).1
    | none =>
      dsimp only
      obtain ⟨_, _, st2, hOther2', hH2eq', _, _⟩ := hExSpec.2 hres
      set B2 := insert g (B1y.erase u)
      set c2 := Function.update rY.c1 u H
      have hOther2 : ∀ k' ∈ A.erase H, colorClassOn (V \ B2) c2 k' = colorClassOn sv.U0 sv.env.c k' :=
        fun k' hk' => (hOther2' k' hk').trans (hOther1y k' hk')
      have hMovKeep2 : movable G sv.U0 sv.env.c A H ⊆ colorClassOn (V \ B2) c2 H := by
        intro m hm
        have hmNotG : m ≠ g := fun e => by
          have hm' : g ∈ movable G sv.U0 sv.env.c A H := e ▸ hm
          exact (mem_sdiff.mp hSL.2.1).2 hm'
        rw [hH2eq']; exact mem_insert_of_mem (mem_erase.mpr ⟨hmNotG, hMovKeepy hm⟩)
      -- Prove `B2 = insert g (B1y.erase u)` is BIPARTITE via `bipartite_attach_isolated_edge`!
      have hgNotEr : g ∉ B1y.erase u := fun h =>
        (mem_sdiff.mp (mem_filter.mp hgInH1y).1).2 (mem_of_mem_erase h)
      have hgpNot : ¬ G.Adj g p := fun h =>
        sv.env.st.proper g (mem_filter.mp hgH0).1 p (mem_filter.mp (mem_sdiff.mp rY.hpEndH0).1).1 h
          ((mem_filter.mp hgH0).2.trans (mem_filter.mp (mem_sdiff.mp rY.hpEndH0).1).2.symm)
      have hgRestDeg1 : degIn G ((B1y.erase u) \ {p, v}) g ≤ 1 := by
        have hsub : nbrsIn G ((B1y.erase u) \ {p, v}) g ⊆ {prevDepAt t rT.steps k} := fun z hz => by
          obtain ⟨hzR, hgz⟩ := (mem_nbrsIn G).mp hz
          obtain ⟨hzEr, hzNotPV⟩ := mem_sdiff.mp hzR
          have hzO : z ∈ Oy := (mem_insert.mp (mem_of_mem_erase hzEr)).resolve_left fun h => hzNotPV (h ▸ mem_insert_self _ _)
          rcases mem_union.mp (mem_sdiff.mp hzO).1 with hzB | hzC
          · have hm : z ∈ ({prevDepAt t rT.steps k, u, v} : Finset (Fin n)) :=
              hSL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨hzB, hgz⟩
            rcases mem_insert.mp hm with rfl | h2
            · exact mem_singleton_self _
            · rcases mem_insert.mp h2 with rfl | h3
              · exact ((mem_erase.mp hzEr).1 rfl).elim
              · exact (hzNotPV ((mem_singleton.mp h3) ▸ mem_insert_of_mem (mem_singleton_self _))).elim
          · have hzH0 : z ∈ H0 := by
              obtain ⟨stY, hstY, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzC)
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hstY
              exact (mem_sdiff.mp (rY.hValid.hSteps j hj).2.1).1
            exact (sv.env.st.proper g (mem_filter.mp hgH0).1 z (mem_filter.mp hzH0).1 hgz
              ((mem_filter.mp hgH0).2.trans (mem_filter.mp hzH0).2.symm)).elim
        have := card_le_card hsub; simpa [degIn] using this
      have hB2bip : IsBipartiteOn G B2 :=
        bipartite_attach_isolated_edge G hB1yErBip
          (mem_erase.mpr ⟨huNeP.symm, mem_insert_self p Oy⟩)
          (mem_erase.mpr ⟨hSL.2.2.2.2.2.2.1.symm, mem_insert_of_mem hvInOy⟩)
          hvNeP.symm hpIsoEr hvIsoEr hgNotEr hgpNot hgRestDeg1
      -- Now apply `testBipartiteReplay_gen` to `(c2, B2)` with `sched2 := (applySteps sv.exh.sched rY.steps).set idx {g, v, stLast.c}`!
      set schedY := applySteps sv.exh.sched rY.steps
      set sched2 := schedY.set idx { u1 := g, u2 := v, c := stLast.c }
      have hlen2 : sched2.length = sv.exh.sched.length := by simp [sched2, schedY, applySteps_length]
      have hUnrepY : schedY[idx]'(by rw [applySteps_length]; exact hSL.1) = sv.exh.sched[idx] :=
        applySteps_getElem_of_notMem sv.exh.sched rY.steps idx hSL.1 hidxNotY
      have hpNotSched2 : p ∉ schedVerts sched2 := fun h => by
        obtain ⟨it2, hit2, hpeq⟩ := mem_schedVerts.mp h
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hit2
        have hj' : j < sv.exh.sched.length := by simpa [hlen2] using hj
        by_cases hji : j = idx
        · subst j; rw [List.getElem_set_self] at hpeq
          rcases hpeq with h1 | h2; exact huNbrH0.2 h1.symm; exact hvNeP h2.symm
        · rw [List.getElem_set_ne (Ne.symm hji)] at hpeq
          by_cases hjRep : j ∈ repIdxs rY.steps
          · obtain ⟨stY, hstY, hjEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hjRep)
            obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hstY
            have hEql := applySteps_getElem_of_mem sv.exh.sched rY.steps rY.hValid.hIdxNodup l hl (rY.hValid.hSteps l hl).1
            have hGet : schedY[j]'(by rw [applySteps_length]; exact hj') = { u1 := rY.steps[l].p, u2 := rY.steps[l].v, c := rY.steps[l].c } := by
              simp only [← hjEq]; exact hEql
            rw [hGet] at hpeq
            rcases hpeq with h1 | h2
            · exact rY.hpEndNotCont (by rw [show rY.pEnd = rY.steps[l].p from h1]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨rY.steps[l], List.getElem_mem hl, rfl⟩))
            · have hvB' : rY.steps[l].v ∈ sv.B := by
                have hSl := rY.hValid.hSteps l hl
                have hm : rY.steps[l].v ∈ ({sv.exh.sched[rY.steps[l].idx].u1, sv.exh.sched[rY.steps[l].idx].u2} : Finset (Fin n)) :=
                  hSl.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases mem_insert.mp hm with h' | h'; exact h' ▸ (mem_sdiff.mp (hSchedProps.1 _ hSl.1).1).1
                exact (mem_singleton.mp h') ▸ (mem_sdiff.mp (hSchedProps.1 _ hSl.1).2.1).1
              exact Finset.disjoint_left.mp hDisjBH0 (by rw [show rY.pEnd = rY.steps[l].v from h2]; exact hvB') (mem_sdiff.mp rY.hpEndH0).1
          · rw [applySteps_getElem_of_notMem sv.exh.sched rY.steps j hj' hjRep] at hpeq
            rcases hpeq with h1 | h2
            · exact Finset.disjoint_left.mp hDisjBH0 (by rw [show rY.pEnd = sv.exh.sched[j].u1 from h1]; exact (mem_sdiff.mp (hSchedProps.1 j hj').1).1) (mem_sdiff.mp rY.hpEndH0).1
            · exact Finset.disjoint_left.mp hDisjBH0 (by rw [show rY.pEnd = sv.exh.sched[j].u2 from h2]; exact (mem_sdiff.mp (hSchedProps.1 j hj').2.1).1) (mem_sdiff.mp rY.hpEndH0).1
      -- Verify `hRep2` for `testBipartiteReplay_gen`!
      have hRep2 : ∀ (i : ℕ) (hi : i < sv.exh.sched.length),
          let it := sv.exh.sched[i]
          let it' := sched2[i]'(by omega)
          it'.c = it.c ∧
          ((it' = it ∧ it.u1 ∈ B2 ∧ it.u2 ∈ B2) ∨
           (it'.u1 ∈ B2 ∧ it'.u2 ∈ B2 ∧ it'.u1 ≠ it'.u2 ∧ G.Adj it'.u1 it'.u2 ∧
            (∃ S : Finset (Fin n), S ⊆ B2 ∧ Disjoint S sv.B ∧ Disjoint S (schedVerts sched2) ∧
              (nbrsIn G B2 it'.u1 ⊆ insert it'.u2 S ∨ nbrsIn G B2 it'.u2 ⊆ insert it'.u1 S)) ∧
            (∀ c' ∈ sv.X0, G.Adj it'.u1 c' ↔ c' = it.c) ∧ (∀ c' ∈ sv.X0, G.Adj it'.u2 c' ↔ c' = it.c) ∧
            (nbrsIn G sv.B it.u1 ⊆ {it.u2} ∨ nbrsIn G sv.B it.u2 ⊆ {it.u1}) ∧
            (∀ j (hj : j < sched2.length), j ≠ i →
              it'.u1 ≠ sched2[j].u1 ∧ it'.u1 ≠ sched2[j].u2 ∧ it'.u2 ≠ sched2[j].u1 ∧ it'.u2 ≠ sched2[j].u2))) := by
        intro i hi
        by_cases hiIdx : i = idx
        · subst i
          simp only [sched2, List.getElem_set_self]
          have hgNeV : g ≠ v := fun e => Finset.disjoint_left.mp hDisjBH0 hvB (by rw [← e]; exact hgH0)
          refine ⟨hSL.2.2.1, Or.inr ⟨mem_insert_self g _,
            mem_insert_of_mem (mem_erase.mpr ⟨hSL.2.2.2.2.2.2.1.symm, mem_insert_of_mem hvInOy⟩),
            hgNeV, hSL.2.2.2.2.2.2.2.2.1,
            ⟨{p}, singleton_subset_iff.mpr (mem_insert_of_mem (mem_erase.mpr ⟨huNeP.symm, mem_insert_self p Oy⟩)),
              Finset.disjoint_singleton_left.mpr (fun h => Finset.disjoint_left.mp hDisjBH0 h (mem_sdiff.mp rY.hpEndH0).1),
              Finset.disjoint_singleton_left.mpr hpNotSched2, Or.inr fun z hz => ?_⟩,
            fun c' hc' => by rw [← hSL.2.2.1]; exact hSL.2.2.2.2.1 c' hc',
            fun c' hc' => by rw [← hSL.2.2.1]; exact hSL.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c' hc', ?_, fun j hj hji => ?_⟩⟩
          · obtain ⟨hzB2, hvz⟩ := (mem_nbrsIn G).mp hz
            rcases mem_insert.mp hzB2 with rfl | hzEr
            · exact mem_insert_self g _
            · exact mem_insert_of_mem (hvIsoEr ▸ (mem_nbrsIn G).mpr ⟨hzEr, hvz⟩)
          · have hm : u ∈ ({sv.exh.sched[idx].u1, sv.exh.sched[idx].u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_self _ _
            have hmv : v ∈ ({sv.exh.sched[idx].u1, sv.exh.sched[idx].u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hm with h1 | h2
            · left
              have hvEq : v = sv.exh.sched[idx].u2 := (mem_insert.mp hmv).resolve_left (h1 ▸ hSL.2.2.2.2.2.2.1.symm) |> mem_singleton.mp
              rw [← h1, ← hvEq, hSL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            · right; have h1 := mem_singleton.mp h2
              have hvEq : v = sv.exh.sched[idx].u1 := by
                rcases mem_insert.mp hmv with h' | h''; exact h'; exact (hSL.2.2.2.2.2.2.1 (h1.trans (mem_singleton.mp h'').symm)).elim
              rw [← h1, ← hvEq, hSL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          · rw [List.getElem_set_ne (Ne.symm hji)]
            have hj' : j < sv.exh.sched.length := by rw [← hlen2]; exact hj
            by_cases hjRep : j ∈ repIdxs rY.steps
            · obtain ⟨stY, hstY, hjEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hjRep)
              obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hstY
              have hSl := rY.hValid.hSteps l hl
              have hEql := applySteps_getElem_of_mem sv.exh.sched rY.steps rY.hValid.hIdxNodup l hl hSl.1
              have hGet : schedY[j]'(by rw [applySteps_length]; exact hj') = { u1 := rY.steps[l].p, u2 := rY.steps[l].v, c := rY.steps[l].c } := by
                simp only [← hjEq]; exact hEql
              rw [hGet]
              have hD := hSchedProps.2 idx hSL.1 rY.steps[l].idx hSl.1 (by omega)
              have hgv' : g ≠ rY.steps[l].v := fun e => by
                have hm : rY.steps[l].v ∈ ({sv.exh.sched[rY.steps[l].idx].u1, sv.exh.sched[rY.steps[l].idx].u2} : Finset (Fin n)) :=
                  hSl.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases mem_insert.mp hm with h' | h'
                · have h1B : rY.steps[l].v ∈ sv.B := by rw [h']; exact (mem_sdiff.mp (hSchedProps.1 _ hSl.1).1).1
                  exact Finset.disjoint_left.mp hDisjBH0 h1B (e ▸ hgH0)
                · have h2B : rY.steps[l].v ∈ sv.B := by rw [mem_singleton.mp h']; exact (mem_sdiff.mp (hSchedProps.1 _ hSl.1).2.1).1
                  exact Finset.disjoint_left.mp hDisjBH0 h2B (e ▸ hgH0)
              have hvv' : v ≠ rY.steps[l].v := fun e => by
                have hm1 : v ∈ ({sv.exh.sched[idx].u1, sv.exh.sched[idx].u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
                have hm2 : rY.steps[l].v ∈ ({sv.exh.sched[rY.steps[l].idx].u1, sv.exh.sched[rY.steps[l].idx].u2} : Finset (Fin n)) := hSl.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
                rw [← e] at hm2
                rcases mem_insert.mp hm1 with ha | ha2 <;> rcases mem_insert.mp hm2 with hb | hb2
                · exact hD.1 (ha.symm.trans hb)
                · exact hD.2.1 (ha.symm.trans (mem_singleton.mp hb2))
                · exact hD.2.2.1 ((mem_singleton.mp ha2).symm.trans hb)
                · exact hD.2.2.2.1 ((mem_singleton.mp ha2).symm.trans (mem_singleton.mp hb2))
              exact ⟨fun e => hgNotContY (by rw [e]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨rY.steps[l], List.getElem_mem hl, rfl⟩)),
                hgv', fun e => Finset.disjoint_left.mp hDisjBH0 hvB (by rw [e]; exact (mem_sdiff.mp hSl.2.1).1), hvv'⟩
            · rw [applySteps_getElem_of_notMem sv.exh.sched rY.steps j hj' hjRep]
              have hD := hSchedProps.2 idx hSL.1 j hj' (Ne.symm hji)
              have hvNe : v ≠ sv.exh.sched[j].u1 ∧ v ≠ sv.exh.sched[j].u2 := by
                have hm : v ∈ ({sv.exh.sched[idx].u1, sv.exh.sched[idx].u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases mem_insert.mp hm with hv1 | h2'
                · rw [hv1]; exact ⟨hD.1, hD.2.1⟩
                · rw [mem_singleton.mp h2']; exact ⟨hD.2.2.1, hD.2.2.2.1⟩
              exact ⟨fun e => Finset.disjoint_left.mp hDisjBH0 (e ▸ (mem_sdiff.mp (hSchedProps.1 j hj').1).1) hgH0,
                fun e => Finset.disjoint_left.mp hDisjBH0 (e ▸ (mem_sdiff.mp (hSchedProps.1 j hj').2.1).1) hgH0,
                hvNe.1, hvNe.2⟩
        · -- `i ≠ idx`!
          simp only [sched2, List.getElem_set_ne (Ne.symm hiIdx)]
          have hRepY := (rY.hOddData hOddY).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hiY : i < schedY.length := by rw [applySteps_length]; exact hi
          obtain ⟨hcEq, hCase⟩ := hRepY i hi hiY
          refine ⟨hcEq, ?_⟩
          by_cases hiRep : i ∈ repIdxs rY.steps
          · -- Replaced in `rY`: `schedY[i].u1 = rY.steps[l].p ∈ H0`, so it misses BOTH `g ∈ H0` AND `p ∈ H0`!
            obtain ⟨stY, hstY, hiEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hiRep)
            obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hstY
            have hSl := rY.hValid.hSteps l hl
            have hEql := applySteps_getElem_of_mem sv.exh.sched rY.steps rY.hValid.hIdxNodup l hl hSl.1
            set itY := schedY[i]'hiY
            have hGet : itY = { u1 := rY.steps[l].p, u2 := rY.steps[l].v, c := rY.steps[l].c } := by
              change schedY[i]'hiY = _; simp only [← hiEq]; exact hEql
            have h1InH0 : itY.u1 ∈ H0 := by rw [hGet]; exact (mem_sdiff.mp hSl.2.1).1
            have hNotG1 : ¬ G.Adj g itY.u1 := fun h =>
              sv.env.st.proper g (mem_filter.mp hgH0).1 _ (mem_filter.mp h1InH0).1 h
                ((mem_filter.mp hgH0).2.trans (mem_filter.mp h1InH0).2.symm)
            have hNotP1 : ¬ G.Adj p itY.u1 := fun h =>
              sv.env.st.proper p (mem_filter.mp (mem_sdiff.mp rY.hpEndH0).1).1 _ (mem_filter.mp h1InH0).1 h
                ((mem_filter.mp (mem_sdiff.mp rY.hpEndH0).1).2.trans (mem_filter.mp h1InH0).2.symm)
            have h1NeG : itY.u1 ≠ g := fun e => hgNotContY (by
              rw [hGet] at e; rw [← e]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨rY.steps[l], List.getElem_mem hl, rfl⟩))
            rcases hCase with ⟨hEq, _, _⟩ | ⟨h1O, h2O, hne', h12', hIso1, _, _, hs1, hs2, hOld, hDisj⟩
            · exfalso
              have h1B : sv.exh.sched[i].u1 ∈ sv.B := (mem_sdiff.mp (hSchedProps.1 i hi).1).1
              exact Finset.disjoint_left.mp hDisjBH0 h1B (by rw [← hEq]; exact h1InH0)
            · have hd := hDisj idx (by rw [applySteps_length]; exact hSL.1) (Ne.symm hiIdx)
              rw [hUnrepY] at hd
              have hNeUV : itY.u1 ≠ u ∧ itY.u2 ≠ u ∧ itY.u1 ≠ v ∧ itY.u2 ≠ v := by
                have hmu : u ∈ ({(sv.exh.sched[idx]'hSL.1).u1, (sv.exh.sched[idx]'hSL.1).u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_self _ _
                have hmv : v ∈ ({(sv.exh.sched[idx]'hSL.1).u1, (sv.exh.sched[idx]'hSL.1).u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
                refine ⟨?_, ?_, ?_, ?_⟩
                · rcases mem_insert.mp hmu with h1 | h'; rw [h1]; exact hd.1; rw [mem_singleton.mp h']; exact hd.2.1
                · rcases mem_insert.mp hmu with h1 | h'; rw [h1]; exact hd.2.2.1; rw [mem_singleton.mp h']; exact hd.2.2.2
                · rcases mem_insert.mp hmv with h1 | h'; rw [h1]; exact hd.1; rw [mem_singleton.mp h']; exact hd.2.1
                · rcases mem_insert.mp hmv with h1 | h'; rw [h1]; exact hd.2.2.1; rw [mem_singleton.mp h']; exact hd.2.2.2
              have h2NeG : itY.u2 ≠ g := fun e => by
                rw [hGet] at e; dsimp only at e
                have hvB' : rY.steps[l].v ∈ sv.B := by
                  have hm : rY.steps[l].v ∈ ({sv.exh.sched[rY.steps[l].idx].u1, sv.exh.sched[rY.steps[l].idx].u2} : Finset (Fin n)) :=
                    hSl.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
                  rcases mem_insert.mp hm with h' | h'
                  · rw [h']; exact (mem_sdiff.mp (hSchedProps.1 _ hSl.1).1).1
                  · rw [mem_singleton.mp h']; exact (mem_sdiff.mp (hSchedProps.1 _ hSl.1).2.1).1
                exact Finset.disjoint_left.mp hDisjBH0 hvB' (show rY.steps[l].v ∈ H0 from e.symm ▸ hgH0)
              refine Or.inr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hNeUV.1, mem_insert_of_mem h1O⟩),
                mem_insert_of_mem (mem_erase.mpr ⟨hNeUV.2.1, mem_insert_of_mem h2O⟩), hne', h12',
                ⟨∅, empty_subset _, disjoint_empty_left _, disjoint_empty_left _, Or.inl fun z hz => ?_⟩,
                hs1, hs2, hOld, fun j hj hji => ?_⟩
              · obtain ⟨hzB2, h1z⟩ := (mem_nbrsIn G).mp hz
                rcases mem_insert.mp hzB2 with rfl | hzEr
                · exact (hNotG1 h1z.symm).elim
                · rcases mem_insert.mp (mem_of_mem_erase hzEr) with rfl | hzO
                  · exact (hNotP1 h1z.symm).elim
                  · have hmem : z ∈ ({itY.u2} : Finset (Fin n)) := hIso1 ▸ (mem_nbrsIn G).mpr ⟨hzO, h1z⟩
                    simpa [insert_empty_eq] using hmem
              · by_cases hjIdx : j = idx
                · subst j; simp only [List.getElem_set_self]
                  exact ⟨h1NeG, hNeUV.2.2.1, h2NeG, hNeUV.2.2.2⟩
                · simp only [List.getElem_set_ne (Ne.symm hjIdx)]
                  exact hDisj j (by rw [applySteps_length, ← hlen2]; exact hj) hji
          · -- Unreplaced in `rY`: `schedY[i] = sv.exh.sched[i]`!
            have hEq : schedY[i]'hiY = sv.exh.sched[i] :=
              applySteps_getElem_of_notMem sv.exh.sched rY.steps i hi hiRep
            have hD := hSchedProps.2 idx hSL.1 i hi (Ne.symm hiIdx)
            have hNeU : sv.exh.sched[i].u1 ≠ u ∧ sv.exh.sched[i].u2 ≠ u := by
              have hm : u ∈ ({(sv.exh.sched[idx]'hSL.1).u1, (sv.exh.sched[idx]'hSL.1).u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_self _ _
              rcases mem_insert.mp hm with h1 | h2'
              · rw [h1]; exact ⟨hD.1.symm, hD.2.1.symm⟩
              · rw [mem_singleton.mp h2']; exact ⟨hD.2.2.1.symm, hD.2.2.2.1.symm⟩
            have h12O : sv.exh.sched[i].u1 ∈ Oy ∧ sv.exh.sched[i].u2 ∈ Oy := by
              rcases hCase with ⟨_, h1, h2⟩ | ⟨h1, h2, _⟩
              · exact ⟨h1, h2⟩
              · exact ⟨hEq ▸ h1, hEq ▸ h2⟩
            exact Or.inl ⟨hEq, mem_insert_of_mem (mem_erase.mpr ⟨hNeU.1, mem_insert_of_mem h12O.1⟩),
              mem_insert_of_mem (mem_erase.mpr ⟨hNeU.2, mem_insert_of_mem h12O.2⟩)⟩
      have htbr2 := testBipartiteReplay_gen_fn_spec G (hB := hB) sv hval hSync hd hH st2 hB2bip hOther2 hMovKeep2 sched2 hlen2 hRep2
      cases htbrRes : testBipartiteReplay_fn G (s := s) V B2 A hB sd H c2 sched2 with
      | exit ex => rw [htbrRes] at htbr2; exact htbr2
      | improve sd' => rw [htbrRes] at htbr2; exact htbr2
      | none =>
        rw [htbrRes] at htbr2; dsimp only at htbr2 ⊢
        obtain ⟨_, hYcardLe⟩ := htbr2
        exfalso
        have hVerts2 : schedVerts sched2 = insert g ((schedVerts schedY).erase u) := by
          have hlenY : idx < schedY.length := by rw [applySteps_length]; exact hSL.1
          have hDisjIdx : ∀ j (hj : j < schedY.length), j ≠ idx →
              u ≠ schedY[j].u1 ∧ u ≠ schedY[j].u2 ∧ g ≠ schedY[j].u1 ∧ g ≠ schedY[j].u2 := by
            intro j hj hji
            have hj' : j < sv.exh.sched.length := by rwa [applySteps_length] at hj
            have hRep2j := hRep2 j hj'
            simp only [sched2, List.getElem_set_ne (Ne.symm hji)] at hRep2j
            have hRep2idx := hRep2 idx hSL.1
            simp only [sched2, List.getElem_set_self] at hRep2idx
            rcases hRep2idx.2 with ⟨hEq, _, _⟩ | ⟨_, _, _, _, _, _, _, _, hDj⟩
            · exfalso
              have hgu1 : g = (sv.exh.sched[idx]'hSL.1).u1 := congrArg TwoItem.u1 hEq
              exact Finset.disjoint_left.mp hDisjBH0 (hgu1.symm ▸ (mem_sdiff.mp (hSchedProps.1 idx hSL.1).1).1) hgH0
            · have hdj := hDj j (by rw [hlen2, ← applySteps_length]; exact hj) hji
              simp only [List.getElem_set_ne (Ne.symm hji)] at hdj
              have hNeU : u ≠ schedY[j].u1 ∧ u ≠ schedY[j].u2 := by
                rcases hRep2j.2 with ⟨hEq, h1B, h2B⟩ | ⟨h1B, h2B, _⟩
                · rw [hEq]
                  have hD := hSchedProps.2 idx hSL.1 j hj' hji.symm
                  have hm : u ∈ ({(sv.exh.sched[idx]'hSL.1).u1, (sv.exh.sched[idx]'hSL.1).u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_self _ _
                  rcases mem_insert.mp hm with h1 | h'
                  · rw [h1]; exact ⟨hD.1, hD.2.1⟩
                  · rw [mem_singleton.mp h']; exact ⟨hD.2.2.1, hD.2.2.2.1⟩
                · have h1ne : schedY[j].u1 ≠ u := by
                    rcases mem_insert.mp h1B with h' | h'; exact h' ▸ fun e => Finset.disjoint_left.mp hDisjBH0 huB (by rw [← e]; exact hgH0)
                    exact (mem_erase.mp h').1
                  have h2ne : schedY[j].u2 ≠ u := by
                    rcases mem_insert.mp h2B with h' | h'; exact h' ▸ fun e => Finset.disjoint_left.mp hDisjBH0 huB (by rw [← e]; exact hgH0)
                    exact (mem_erase.mp h').1
                  exact ⟨h1ne.symm, h2ne.symm⟩
              exact ⟨hNeU.1, hNeU.2, hdj.1, hdj.2.1⟩
          ext z; simp only [mem_schedVerts, mem_insert, mem_erase]
          constructor
          · rintro ⟨jt, hjtM, hzj⟩
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hjtM
            have hj' : j < schedY.length := by simpa [sched2] using hj
            by_cases hji : j = idx
            · subst j; simp only [sched2, List.getElem_set_self] at hzj
              rcases hzj with rfl | rfl
              · exact Or.inl rfl
              · right; refine ⟨hSL.2.2.2.2.2.2.1.symm, sv.exh.sched[idx], hUnrepY ▸ List.getElem_mem hlenY, ?_⟩
                have hm : v ∈ ({sv.exh.sched[idx].u1, sv.exh.sched[idx].u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
                simpa using hm
            · simp only [sched2, List.getElem_set_ne (Ne.symm hji)] at hzj
              right; refine ⟨?_, schedY[j], List.getElem_mem hj', hzj⟩
              have hD := hDisjIdx j hj' hji
              rcases hzj with rfl | rfl; exact hD.1.symm; exact hD.2.1.symm
          · rintro (rfl | ⟨hzu, jt, hjtM, hzj⟩)
            · have hlt2 : idx < sched2.length := by rw [hlen2]; exact hSL.1
              have hget2 : sched2[idx]'hlt2 = { u1 := g, u2 := v, c := stLast.c } := List.getElem_set_self hlt2
              exact ⟨{ u1 := g, u2 := v, c := stLast.c }, hget2 ▸ List.getElem_mem hlt2, Or.inl rfl⟩
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hjtM
              by_cases hji : j = idx
              · subst j; rw [hUnrepY] at hzj
                have hzv : z = v := by
                  have hm : z ∈ ({u, v} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ by simpa using hzj
                  exact (mem_insert.mp hm).resolve_left hzu |> mem_singleton.mp
                have hlt2 : idx < sched2.length := by rw [hlen2]; exact hSL.1
                have hget2 : sched2[idx]'hlt2 = { u1 := g, u2 := v, c := stLast.c } := List.getElem_set_self hlt2
                exact ⟨{ u1 := g, u2 := v, c := stLast.c }, hget2 ▸ List.getElem_mem hlt2, Or.inr hzv⟩
              · have hlt2 : j < sched2.length := by rw [hlen2, ← applySteps_length]; exact hj
                have hget2 : sched2[j]'hlt2 = schedY[j]'hj := List.getElem_set_ne (Ne.symm hji) hlt2
                exact ⟨schedY[j], hget2 ▸ List.getElem_mem hlt2, hzj⟩
        have hD2eq : B2 \ schedVerts sched2 = insert p (sv.D.erase y) := by
          rw [hVerts2, ← hOyFin]
          have hpNotSY : p ∉ schedVerts schedY := fun h => hpNotSched2 (by
            rw [hVerts2]; exact mem_insert_of_mem (mem_erase.mpr ⟨huNeP.symm, h⟩))
          have huInSY : u ∈ schedVerts schedY := by
            rw [mem_schedVerts]
            refine ⟨sv.exh.sched[idx]'hSL.1, hUnrepY ▸ List.getElem_mem (by rw [applySteps_length]; exact hSL.1), ?_⟩
            have hm : u ∈ ({(sv.exh.sched[idx]'hSL.1).u1, (sv.exh.sched[idx]'hSL.1).u2} : Finset (Fin n)) := hSL.2.2.2.2.2.1 ▸ mem_insert_self _ _
            simpa using hm
          ext z; simp only [B2, B1y, mem_sdiff, mem_insert, mem_erase]
          by_cases hzg : z = g
          · subst z; simp [huNbrH0.2, (show g ∉ Oy from fun h => hgNotEr (mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp hDisjBH0 huB (by rw [← e]; exact hgH0), mem_insert_of_mem h⟩))]
          · by_cases hzp : z = p
            · subst z; simp [hzg, hpNotSY, huNeP.symm]
            · by_cases hzu : z = u
              · subst z; simp [hzg, hzp, huInSY]
              · simp [hzg, hzp, hzu]
        have hpNotD : p ∉ sv.D := fun h => Finset.disjoint_left.mp hDisjBH0 (sv.exh.hDsub h) (mem_sdiff.mp rY.hpEndH0).1
        have hFilt : (insert p (sv.D.erase y)).filter (fun z => 2 ≤ degIn G sv.C z) = sv.Y.erase y := by
          ext z; simp only [SavedTwo.Y, mem_filter, mem_insert, mem_erase]
          by_cases hzp : z = p
          · subst z; simp [hpNotD, h2C]
          · simp [hzp, and_assoc]
        rw [hD2eq, hFilt, card_erase_of_mem hyY] at hYcardLe
        have hpos : 1 ≤ sv.Y.card := card_pos.mpr ⟨y, hyY⟩
        omega

end KKMS.FixedReplayReq


