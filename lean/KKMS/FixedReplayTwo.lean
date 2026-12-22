module

public import KKMS.FixedReplayReq

@[expose] public section

/-! Section 9.10 (`sec:aggregate`) & Lemma 9.11 (`lem:pay`):
Aggregate counting for `b = 2` (`h ≥ 3` via `FixedCounting.many_helpers`,
`h = 2` via `FixedCounting.two_helpers` + pinning + isolated-edge surviving-vertex trial)
and the complete `solveReplayTwo` solver (`calls = 0`)! -/

namespace KKMS.FixedReplayTwo

open SimpleGraph Finset FixedPhase LeafRouting AccessTree FixedOneInacc FixedBalance
  FixedChains FixedChainLoop FixedLocalEngine FixedLocalTest FixedHelpers FixedCounting
  FixedReplayCore FixedReplayPin FixedReplayReq

variable {n r s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-! ### 1. Initial `SavedTwo` from a `HelperEnv` (`b = 2`) -/

/-- Computable initializer of `SavedTwoData` from `hs : HelperState n r` (`b = 2`). -/
def initSavedTwo_fn (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (hs : HelperState n r) : PhaseExit n r ⊕ SavedTwoData n r :=
  match exhaustTwoFrom_fn G V hs.D A hB hs.S hs.X (hs.treeOf hs.X) hs.c s G hs.D
      (colorClassOn (V \ hs.D) hs.c hs.X) [] [] with
  | .inl ex => .inl ex
  | .inr exh => .inr ⟨hs, exh⟩

theorem initSavedTwo_fn_spec {V : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {hs : HelperState n r} (hval : hs.Valid G V A 2 s) (hd : ∀ x ∈ V, degIn G V x ≤ r) :
    match initSavedTwo_fn G s V A hB hs with
    | .inl ex => ex.Valid G V A s
    | .inr sd => sd.Valid G V A s := by
  have ⟨⟨⟨env, hS, hc, hD, hX, _, _⟩⟩, _, hAll⟩ := hval
  obtain ⟨htX, hXleaf⟩ := hAll hs.X (mem_insert_self _ _)
  have hst : PhaseState G V A hs.S 2 s hs.c hs.D := by rw [← hS, ← hc, ← hD]; exact env.st
  have hXmem : hs.X ∈ A.erase hs.S := by rw [← hS, ← hX]; exact env.hX
  have hbip : IsBipartiteOn G hs.D := by rw [← hD]; exact env.hStruct.1 rfl
  have hexh := exhaustTwoFrom_fn_spec G (hB := hB) hst hXmem htX hXleaf hbip hd
    (TwoChain.nil (M := movable G (V \ hs.D) hs.c A hs.X) (G0 := G) (D0 := hs.D)
      (C0 := colorClassOn (V \ hs.D) hs.c hs.X)) (recs0 := []) ⟨rfl, rfl, rfl⟩ rfl rfl
  unfold initSavedTwo_fn
  cases hres : exhaustTwoFrom_fn G V hs.D A hB hs.S hs.X (hs.treeOf hs.X) hs.c s G hs.D
      (colorClassOn (V \ hs.D) hs.c hs.X) [] [] with
  | inl ex => rw [hres] at hexh; exact hexh
  | inr exh => rw [hres] at hexh; exact ⟨hval, hexh.1⟩

/-! ### 2. Basic graph & request-report helpers -/

omit [DecidableRel G.Adj] in
lemma bipartite_no_triangle {B S : Finset (Fin n)}
    (hbip : IsBipartiteOn G B) (hSB : S ⊆ B)
    (hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) : S.card ≤ 2 := by
  obtain ⟨P, _, hPi, hPci⟩ := hbip
  set S0 := S ∩ P
  set S1 := S \ P
  have hS0 : S0.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
    by_contra hne
    exact hPi x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 (hclique x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 hne)
  have hS1 : S1.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
    by_contra hne
    exact hPci x (mem_sdiff.mpr ⟨hSB (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)
      y (mem_sdiff.mpr ⟨hSB (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩)
      (hclique x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hne)
  have hU : S = S0 ∪ S1 := by
    ext x; simp only [S0, S1, mem_union, mem_inter, mem_sdiff]
    by_cases hxP : x ∈ P <;> simp [hxP]
  rw [hU]
  exact (card_union_le S0 S1).trans (by omega)

lemma usableClass_pairwiseDisjoint {V : Finset (Fin n)} {A : Finset (Fin r)}
    (sv : SavedTwo G V A s) :
    Set.PairwiseDisjoint (sv.env.Hs : Set (Fin r))
      (fun H => usableClass sv.U0 sv.env.c sv.env.omitW H) := by
  intro H1 _ H2 _ hne
  refine Finset.disjoint_left.mpr fun x hx1 hx2 => hne ?_
  have h1 := usableClass_subset sv.U0 sv.env.c sv.env.omitW H1 hx1
  have h2 := usableClass_subset sv.U0 sv.env.c sv.env.omitW H2 hx2
  exact (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2

lemma degB_le_two_of_saved {V : Finset (Fin n)} {A : Finset (Fin r)}
    (sv : SavedTwo G V A s) (hd : ∀ x ∈ V, degIn G V x ≤ r) {x : Fin n} (hx : x ∈ sv.B) :
    degIn G sv.B x ≤ 2 :=
  (twoState_of_phase G sv.env.st hd sv.env.hX (sv.env.hStruct.1 rfl)).hDdeg x hx

/-! ### 3. Untouched even-order path component at an isolated-root odd stop -/

/-- For an isolated root `y ∈ sv.D` (`deg_B(y) = 0`) whose request `rY` stops at an odd cycle
`Q = insert pEnd K`, the path `K` is an UNTOUCHED even-order path component of original `sv.B`:
every vertex of `K` has `deg_X = 1`; the endpoints (neighbors of `pEnd`) have `deg_B = 1`,
`deg_H = 2`, and `deg_{H'} = 1` for every `H' ≠ H`; and the internal vertices have `deg_B = 2`. -/
theorem oddStop_path_props {V : Finset (Fin n)} {A : Finset (Fin r)}
    (sv : SavedTwo G V A s) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    {H : Fin r} {y : Fin n} (rY : ReqReport G sv H y)
    (hyIso : degIn G sv.B y = 0) (hOdd : rY.isOdd = true) :
    let K := rY.K
    let p := rY.pEnd
    K ⊆ sv.B ∧
    (∀ x ∈ K, ∀ z ∈ sv.B, G.Adj x z → z ∈ K) ∧
    (∀ x ∈ K, ∀ z ∈ K, ReachIn G K x z) ∧
    (∀ x ∈ K, degIn G sv.X0 x = 1) ∧
    (∀ x ∈ K, G.Adj p x →
      degIn G sv.B x = 1 ∧
      degIn G (colorClassOn sv.U0 sv.env.c H) x = 2 ∧
      ∀ H' ∈ sv.env.Hs.erase H, degIn G (colorClassOn sv.U0 sv.env.c H') x = 1) ∧
    (∀ x ∈ K, ¬ G.Adj p x → degIn G sv.B x = 2) ∧
    (∃ e ∈ K, G.Adj p e) := by
  have hH : H ∈ sv.env.Hs := rY.hValid.hH
  have hHA : H ∈ A := mem_of_mem_erase (sv.env.hHs hH)
  have hXA : sv.env.X ∈ A := mem_of_mem_erase sv.env.hX
  have hXneH : sv.env.X ≠ H := fun e => sv.env.hXnotHs (e ▸ hH)
  set H0 := colorClassOn sv.U0 sv.env.c H
  set O := (sv.B ∪ contIns rY.steps) \ deps y rY.steps
  set p := rY.pEnd
  set B1 := insert p O
  set K := rY.K
  obtain ⟨hpNotO, st1, _, _, hAllC, hOther1, hH1Form, _, hKsubO, hKnon, _, hKclosedO, hKconn,
    hQdeg, hQclosed, _, _, _, _, hRep⟩ := rY.hOddData hOdd
  have hpH0 : p ∈ H0 := (mem_sdiff.mp rY.hpEndH0).1
  have hDisjBH0 : Disjoint sv.B H0 :=
    Finset.disjoint_left.mpr fun x hxB hxH => (mem_sdiff.mp (mem_filter.mp hxH).1).2 hxB
  have hSchedProps := sched_items_disjoint_and_notC G sv hd
  -- Step 1: No `p_j ∈ contIns rY.steps` lies in `K` (since `p_j ∈ H0` misses `p` and has `deg_O(p_j) ≤ 1`)!
  have hKnoCont : ∀ x ∈ K, x ∉ contIns rY.steps := by
    intro x hxK hxC
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hxC)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
    have hSj := rY.hValid.hSteps j hj
    have hpjH0 : rY.steps[j].p ∈ H0 := (mem_sdiff.mp hSj.2.1).1
    have hNotPPj : ¬ G.Adj p rY.steps[j].p := fun h =>
      sv.env.st.proper p (mem_filter.mp hpH0).1 _ (mem_filter.mp hpjH0).1 h
        ((mem_filter.mp hpH0).2.trans (mem_filter.mp hpjH0).2.symm)
    have hEqj := applySteps_getElem_of_mem sv.exh.sched rY.steps rY.hValid.hIdxNodup j hj hSj.1
    have hRepj := hRep rY.steps[j].idx hSj.1 (by rw [applySteps_length]; exact hSj.1)
    rw [hEqj] at hRepj
    have hpjDegO1 : degIn G O rY.steps[j].p ≤ 1 := by
      rcases hRepj.2 with ⟨hEq, _, _⟩ | ⟨_, _, _, _, hIso1, _⟩
      · exfalso
        have hu1eq : rY.steps[j].p = sv.exh.sched[rY.steps[j].idx].u1 := congrArg (fun it => it.u1) hEq
        exact Finset.disjoint_left.mp hDisjBH0
          (by rw [hu1eq]; exact (mem_sdiff.mp (hSchedProps.1 _ hSj.1).1).1) hpjH0
      · have h1 := card_le_card (hIso1.subset)
        simpa [degIn] using h1
    have hpjDegB1 : degIn G B1 rY.steps[j].p = degIn G O rY.steps[j].p := by
      unfold degIn; congr 1; ext z; simp only [B1, mem_nbrsIn, mem_insert]
      constructor
      · rintro ⟨rfl | hzO, hadj⟩
        · exact (hNotPPj hadj.symm).elim
        · exact ⟨hzO, hadj⟩
      · rintro ⟨hzO, hadj⟩; exact ⟨Or.inr hzO, hadj⟩
    have h2 : degIn G B1 rY.steps[j].p = 2 := (hQdeg rY.steps[j].p (mem_insert_of_mem hxK)).2
    omega
  -- Step 2: `K ⊆ sv.B \ deps y rY.steps`, hence `K ⊆ sv.B`!
  have hKsubB : K ⊆ sv.B := fun x hxK => by
    obtain ⟨hxU, _⟩ := mem_sdiff.mp (hKsubO hxK)
    exact (mem_union.mp hxU).resolve_right (hKnoCont x hxK)
  -- Step 3: No `v_j` of any step lies in `K` (since `p_j ∈ O` is adjacent to `v_j` and `p_j ∉ K`)!
  have hKnoV : ∀ (j : ℕ) (hj : j < rY.steps.length), rY.steps[j].v ∉ K := by
    intro j hj hvK
    have hSj := rY.hValid.hSteps j hj
    have hpjInC : rY.steps[j].p ∈ contIns rY.steps :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨rY.steps[j], List.getElem_mem hj, rfl⟩)
    have hpjNotDeps : rY.steps[j].p ∉ deps y rY.steps := fun h => by
      have hpjH0 : rY.steps[j].p ∈ H0 := (mem_sdiff.mp hSj.2.1).1
      rcases mem_insert.mp h with h1 | h2
      · exact Finset.disjoint_left.mp hDisjBH0 (sv.exh.hDsub rY.hValid.hyD) (h1 ▸ hpjH0)
      · obtain ⟨st', hst', hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
        obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hst'
        have hSl := rY.hValid.hSteps l hl
        have hm : rY.steps[l].u ∈ ({sv.exh.sched[rY.steps[l].idx].u1, sv.exh.sched[rY.steps[l].idx].u2} : Finset (Fin n)) :=
          hSl.2.2.2.2.2.1 ▸ mem_insert_self _ _
        rcases mem_insert.mp hm with hu1 | hu2
        · exact Finset.disjoint_left.mp hDisjBH0 (hu1 ▸ (mem_sdiff.mp (hSchedProps.1 _ hSl.1).1).1) (hEq ▸ hpjH0)
        · exact Finset.disjoint_left.mp hDisjBH0 ((mem_singleton.mp hu2) ▸ (mem_sdiff.mp (hSchedProps.1 _ hSl.1).2.1).1) (hEq ▸ hpjH0)
    have hpjO : rY.steps[j].p ∈ O := mem_sdiff.mpr ⟨mem_union_right _ hpjInC, hpjNotDeps⟩
    exact hKnoCont rY.steps[j].p (hKclosedO _ hvK _ hpjO hSj.2.2.2.2.2.2.2.2.1.symm) hpjInC
  -- Step 4: No vertex of `K` is adjacent to any vertex of `deps y rY.steps`, so `K` is closed in `sv.B`!
  have hKnoDepsAdj : ∀ x ∈ K, ∀ d ∈ deps y rY.steps, ¬ G.Adj x d := by
    intro x hxK d hdM hxd
    rcases mem_insert.mp hdM with hdy | huM
    · rw [hdy] at hxd
      have h0 := hyIso
      have hpos : 1 ≤ degIn G sv.B y := card_pos.mpr ⟨x, (mem_nbrsIn G).mpr ⟨hKsubB hxK, hxd.symm⟩⟩
      omega
    · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp huM)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
      have hSj := rY.hValid.hSteps j hj
      have hxv : x = rY.steps[j].v :=
        mem_singleton.mp (hSj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨hKsubB hxK, hxd.symm⟩)
      exact hKnoV j hj (hxv ▸ hxK)
  have hKclosedB : ∀ x ∈ K, ∀ z ∈ sv.B, G.Adj x z → z ∈ K := by
    intro x hxK z hzB hxz
    have hzNotDeps : z ∉ deps y rY.steps := fun h => hKnoDepsAdj x hxK z h hxz
    exact hKclosedO x hxK z (mem_sdiff.mpr ⟨mem_union_left _ hzB, hzNotDeps⟩) hxz
  -- Step 5: Saturation on `K ⊆ B1` gives `deg_c1(k, x) = 1` for EVERY `k ∈ A`!
  have hSatA : ∀ x ∈ K, ∀ k ∈ A, degIn G (colorClassOn (V \ B1) rY.c1 k) x = 1 := by
    intro x hxK k hk
    have hxB1 : x ∈ B1 := mem_insert_of_mem (hKsubO hxK)
    have hHitAll : ∀ j ∈ A, 1 ≤ degIn G (colorClassOn (V \ B1) rY.c1 j) x :=
      fun j hj => hAllC x hxB1 j hj
    have hdisj : Set.PairwiseDisjoint (↑A) (fun j => nbrsIn G (colorClassOn (V \ B1) rY.c1 j) x) := by
      intro j1 _ j2 _ hne
      exact Finset.disjoint_left.mpr fun z hz1 hz2 =>
        hne ((mem_filter.mp ((mem_nbrsIn G).mp hz1).1).2.symm.trans (mem_filter.mp ((mem_nbrsIn G).mp hz2).1).2)
    have hsubU : A.biUnion (fun j => nbrsIn G (colorClassOn (V \ B1) rY.c1 j) x) ⊆ nbrsIn G (V \ B1) x := by
      intro z hz; obtain ⟨j, _, hzj⟩ := mem_biUnion.mp hz
      exact (mem_nbrsIn G).mpr ⟨(mem_filter.mp ((mem_nbrsIn G).mp hzj).1).1, ((mem_nbrsIn G).mp hzj).2⟩
    have hsumLe : ∑ j ∈ A, degIn G (colorClassOn (V \ B1) rY.c1 j) x ≤ degIn G (V \ B1) x := by
      have h1 := card_le_card hsubU; rwa [card_biUnion hdisj] at h1
    have hsp : degIn G (V \ B1) x + degIn G B1 x = degIn G V x := degIn_sdiff G st1.sub x
    have hB1two : degIn G B1 x = 2 := (hQdeg x (mem_insert_of_mem hxK)).2
    have hleR := hd x (st1.sub hxB1)
    have hAb : A.card + 2 = r := st1.hAb
    have hsumGe : A.card ≤ ∑ j ∈ A, degIn G (colorClassOn (V \ B1) rY.c1 j) x := by
      calc A.card = ∑ _j ∈ A, 1 := by simp
        _ ≤ _ := sum_le_sum hHitAll
    have hRestGe : (A.erase k).card ≤ ∑ j ∈ A.erase k, degIn G (colorClassOn (V \ B1) rY.c1 j) x := by
      calc (A.erase k).card = ∑ _j ∈ A.erase k, 1 := by simp
        _ ≤ _ := sum_le_sum fun j hj => hHitAll j (mem_of_mem_erase hj)
    have hSplit := add_sum_erase A (fun j => degIn G (colorClassOn (V \ B1) rY.c1 j) x) hk
    have hErCard := card_erase_of_mem hk
    have hApos : 1 ≤ A.card := card_pos.mpr ⟨k, hk⟩
    have hge1 := hHitAll k hk
    omega
  -- Step 6: `deg_X0(x) = 1` for every `x ∈ K`!
  have hDegX1 : ∀ x ∈ K, degIn G sv.X0 x = 1 := by
    intro x hxK
    have hXeq := hOther1 sv.env.X (mem_erase.mpr ⟨hXneH, hXA⟩)
    change degIn G (colorClassOn sv.U0 sv.env.c sv.env.X) x = 1
    rw [← hXeq]; exact hSatA x hxK sv.env.X hXA
  -- Step 7: `deg_B(x) = deg_K(x)` for every `x ∈ K`, giving `1` if `G.Adj p x` and `2` if `¬ G.Adj p x`!
  have hDegBK : ∀ x ∈ K, degIn G sv.B x = degIn G K x := by
    intro x hxK; unfold degIn; congr 1; ext z; simp only [mem_nbrsIn]
    exact ⟨fun ⟨hzB, hxz⟩ => ⟨hKclosedB x hxK z hzB hxz, hxz⟩, fun ⟨hzK, hxz⟩ => ⟨hKsubB hzK, hxz⟩⟩
  have hDegBifAdj : ∀ x ∈ K, G.Adj p x → degIn G sv.B x = 1 := by
    intro x hxK hpx
    rw [hDegBK x hxK]
    have h2 := (hQdeg x (mem_insert_of_mem hxK)).1
    have hIns : nbrsIn G (insert p K) x = insert p (nbrsIn G K x) := by
      ext z; simp only [mem_nbrsIn, mem_insert]
      constructor
      · rintro ⟨rfl | hzK, hxz⟩; exact Or.inl rfl; exact Or.inr ⟨hzK, hxz⟩
      · rintro (rfl | ⟨hzK, hxz⟩); exact ⟨Or.inl rfl, hpx.symm⟩; exact ⟨Or.inr hzK, hxz⟩
    have hpNotK : p ∉ nbrsIn G K x := fun h => hpNotO (hKsubO ((mem_nbrsIn G).mp h).1)
    unfold degIn at h2 ⊢; rw [hIns, card_insert_of_notMem hpNotK] at h2; omega
  have hDegBifNotAdj : ∀ x ∈ K, ¬ G.Adj p x → degIn G sv.B x = 2 := by
    intro x hxK hpx
    rw [hDegBK x hxK]
    have h2 := (hQdeg x (mem_insert_of_mem hxK)).1
    have hEq : nbrsIn G (insert p K) x = nbrsIn G K x := by
      ext z; simp only [mem_nbrsIn, mem_insert]
      constructor
      · rintro ⟨rfl | hzK, hxz⟩; exact (hpx hxz.symm).elim; exact ⟨hzK, hxz⟩
      · rintro ⟨hzK, hxz⟩; exact ⟨Or.inr hzK, hxz⟩
    unfold degIn at h2 ⊢; rwa [hEq] at h2
  -- Step 8: For `x ∈ K` with `G.Adj p x`, `deg_H0(x) = 2` and `deg_{H'}(x) = 1` for `H' ∈ Hs.erase H`!
  have hEndH : ∀ x ∈ K, G.Adj p x →
      degIn G sv.B x = 1 ∧
      degIn G H0 x = 2 ∧
      ∀ H' ∈ sv.env.Hs.erase H, degIn G (colorClassOn sv.U0 sv.env.c H') x = 1 := by
    intro x hxK hpx
    have hB1x := hDegBifAdj x hxK hpx
    have hX1x := hDegX1 x hxK
    have hBud := budgettwo G sv hd (hKsubB hxK)
    -- `x` hits `colorClassOn (V \ B1) rY.c1 H`, which is `(H0 ∪ deps) \ insert p (contIns)`!
    have hHitH1 := hAllC x (mem_insert_of_mem (hKsubO hxK)) H hHA
    obtain ⟨h1, hh1Mem⟩ : (nbrsIn G (colorClassOn (V \ B1) rY.c1 H) x).Nonempty := card_pos.mp hHitH1
    obtain ⟨hh1In, hxh1⟩ := (mem_nbrsIn G).mp hh1Mem
    rw [hH1Form] at hh1In
    obtain ⟨hh1U, hh1Not⟩ := mem_sdiff.mp hh1In
    have hh1H0 : h1 ∈ H0 := (mem_union.mp hh1U).resolve_right (fun hd' => hKnoDepsAdj x hxK h1 hd' hxh1)
    have hh1NeP : h1 ≠ p := fun e => hh1Not (e ▸ mem_insert_self p _)
    have h2H0 : 2 ≤ degIn G H0 x := by
      have hpair : ({p, h1} : Finset (Fin n)) ⊆ nbrsIn G H0 x :=
        insert_subset ((mem_nbrsIn G).mpr ⟨hpH0, hpx.symm⟩)
          (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hh1H0, hxh1⟩))
      have h1 := card_le_card hpair; rw [card_pair hh1NeP.symm] at h1; exact h1
    have hHitAllHs : ∀ H' ∈ sv.env.Hs, 1 ≤ degIn G (colorClassOn sv.U0 sv.env.c H') x := fun H' hH' => by
      obtain ⟨w, hw, hxw⟩ := sv.env.st.contacts x (hKsubB hxK) H' (mem_of_mem_erase (sv.env.hHs hH'))
      exact card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hw, hxw⟩⟩
    have hSumSplit := add_sum_erase sv.env.Hs
      (fun H' => degIn G (colorClassOn sv.U0 sv.env.c H') x - 1) hH
    have h2H0' : 2 ≤ degIn G (colorClassOn sv.U0 sv.env.c H) x := h2H0
    have hH2eq : degIn G H0 x = 2 := by change degIn G (colorClassOn sv.U0 sv.env.c H) x = 2; omega
    refine ⟨hB1x, hH2eq, fun H' hH' => ?_⟩
    have hTermLe : degIn G (colorClassOn sv.U0 sv.env.c H') x - 1 ≤
        ∑ H'' ∈ sv.env.Hs.erase H, (degIn G (colorClassOn sv.U0 sv.env.c H'') x - 1) :=
      single_le_sum (f := fun H'' => degIn G (colorClassOn sv.U0 sv.env.c H'') x - 1) (fun _ _ => Nat.zero_le _) hH'
    have hGe1 := hHitAllHs H' (mem_of_mem_erase hH')
    omega
  -- Step 9: `p` has an adjacent vertex `e ∈ K` (since `deg_{insert p K}(p) = 2`)!
  have hExEnd : ∃ e ∈ K, G.Adj p e := by
    have h2 : (nbrsIn G (insert p K) p).card = 2 := (hQdeg p (mem_insert_self p K)).1
    obtain ⟨e, heMem⟩ : (nbrsIn G (insert p K) p).Nonempty := card_pos.mp (by omega)
    obtain ⟨heQ, hpe⟩ := (mem_nbrsIn G).mp heMem
    exact ⟨e, (mem_insert.mp heQ).resolve_left (G.ne_of_adj hpe).symm, hpe⟩
  exact ⟨hKsubB, hKclosedB, hKconn, hDegX1, hEndH, hDegBifNotAdj, hExEnd⟩

/-! ### 4. Isolated-edge `tu` extra surviving-vertex trial at an odd stop (`h = 2`) -/

/-- Computable isolated-edge `tu` surviving-vertex trial (`isolated_edge_tu_trial_fn`). -/
def isolated_edge_tu_trial_fn (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (H : Fin r) (y t : Fin n) (rdY rdY' : ReqReportData n r) : CollisionOut n r :=
  let Oy := (sd.B ∪ contIns rdY.steps) \ deps y rdY.steps
  let B1y := insert rdY.pEnd Oy
  let bal : Unit → (Fin n → Fin 2) × Option FixedSchedule.CallTree :=
    fun _ => (balanceTwo G (B1y.erase t) s, none)
  match soloExchange G V B1y A hB sd.hs.S H (sd.hs.treeOf H) rdY.c1 t rdY'.pEnd bal with
  | some (ex, _) => .exit ex
  | none =>
    let B2 := insert rdY'.pEnd (B1y.erase t)
    let c2 := Function.update rdY.c1 t H
    let schedY := applySteps sd.exh.sched rdY.steps
    match testBipartiteReplay_fn G (s := s) V B2 A hB sd H c2 schedY with
    | .exit ex => .exit ex
    | .improve sd' => .improve sd'
    | .none => .ok

set_option maxHeartbeats 2800000 in
theorem isolated_edge_tu_trial_fn_spec {V : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {sd : SavedTwoData n r} {H : Fin r} {y y' t u : Fin n} {rdY rdY' : ReqReportData n r}
    (sv : SavedTwo G V A s) (hval : sd.Valid G V A s) (hSync : SavedTwoSync G sv sd)
    (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (rY : ReqReport G sv H y) (rY' : ReqReport G sv H y')
    (hRY : ReqReportSync G rY rdY) (hRY' : ReqReportSync G rY' rdY')
    (hyY : y ∈ sv.Y) (hyIso : degIn G sv.B y = 0) (hOddY : rY.isOdd = true)
    (hy'Iso : degIn G sv.B y' = 0) (hOddY' : rY'.isOdd = true)
    (htT : t ∈ sv.T) (huT : u ∈ sv.T) (htuNe : t ≠ u) (htuAdj : G.Adj t u)
    (htDegB1 : degIn G sv.B t = 1) (huDegB1 : degIn G sv.B u = 1)
    (hcEndT : rY.cEnd = sv.cT G t) (hptAdj : G.Adj rY.pEnd t)
    (hcEndU : rY'.cEnd = sv.cT G u) (hp'uAdj : G.Adj rY'.pEnd u) :
    match isolated_edge_tu_trial_fn G s V A hB sd H y t rdY rdY' with
    | .exit ex => ex.Valid G V A s
    | .improve sd' =>
      sd'.Valid G V A s ∧
      replayIndex n sd.m (sd.Y G).card < replayIndex n sd'.m (sd'.Y G).card
    | .ok => False := by
  have hH : H ∈ sv.env.Hs := rY.hValid.hH
  set H0 := colorClassOn sv.U0 sv.env.c H
  set p := rY.pEnd
  set p' := rY'.pEnd
  set Oy := (sv.B ∪ contIns rY.steps) \ deps y rY.steps
  set B1y := insert p Oy
  have hDisjBH0 : Disjoint sv.B H0 :=
    Finset.disjoint_left.mpr fun x hxB hxH => (mem_sdiff.mp (mem_filter.mp hxH).1).2 hxB
  have hSchedProps := sched_items_disjoint_and_notC G sv hd
  obtain ⟨hpNotOy, st1y, hbipOy, hdegB1y, _, hOther1y, hH1yForm, hMovKeepy,
    hKySub, _, _, _, _, hQyDeg, hQyClosed, _, hpUniqX, _, hOyFin, hRepY⟩ := rY.hOddData hOddY
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hQy'Closed, _, hp'UniqX, _, _, _⟩ := rY'.hOddData hOddY'
  obtain ⟨hKySubB, hKyClosedB, _, _, hKyEndH, _, _⟩ := oddStop_path_props G sv hd rY hyIso hOddY
  obtain ⟨hKy'SubB, hKy'ClosedB, _, _, _, _, _⟩ := oddStop_path_props G sv hd rY' hy'Iso hOddY'
  have htB : t ∈ sv.B := sv.exh.hDsub (mem_sdiff.mp htT).1
  have huB : u ∈ sv.B := sv.exh.hDsub (mem_sdiff.mp huT).1
  have htOy : t ∈ Oy := by
    have htNotY : t ≠ y := fun e => (mem_sdiff.mp htT).2 (e ▸ hyY)
    have htIn : t ∈ Oy \ schedVerts (applySteps sv.exh.sched rY.steps) :=
      hOyFin.symm ▸ mem_erase.mpr ⟨htNotY, (mem_sdiff.mp htT).1⟩
    exact (mem_sdiff.mp htIn).1
  have huOy : u ∈ Oy := by
    have huNotY : u ≠ y := fun e => (mem_sdiff.mp huT).2 (e ▸ hyY)
    have huIn : u ∈ Oy \ schedVerts (applySteps sv.exh.sched rY.steps) :=
      hOyFin.symm ▸ mem_erase.mpr ⟨huNotY, (mem_sdiff.mp huT).1⟩
    exact (mem_sdiff.mp huIn).1
  -- `rY.K = {t, u}` and `rY'.K = {t, u}`, so `p, p'` are BOTH adjacent to BOTH `t` and `u`!
  have htInKy : t ∈ rY.K := (mem_insert.mp (hQyClosed p (mem_insert_self _ _) t (mem_insert_of_mem htOy) hptAdj)).resolve_left (G.ne_of_adj hptAdj).symm
  have huInKy : u ∈ rY.K := hKyClosedB t htInKy u huB htuAdj
  have hKyEq : rY.K = {t, u} := by
    have hNbrT : nbrsIn G sv.B t = {u} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨huB, htuAdj⟩))
        (by rw [card_singleton]; unfold degIn at htDegB1; omega)).symm
    have hNbrU : nbrsIn G sv.B u = {t} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨htB, htuAdj.symm⟩))
        (by rw [card_singleton]; unfold degIn at huDegB1; omega)).symm
    -- Every `z ∈ rY.K` is reachable from `t` in `rY.K ⊆ sv.B`, hence `z ∈ {t, u}`!
    have hReach : ∀ z, ReachIn G rY.K t z → z ∈ ({t, u} : Finset (Fin n)) := by
      intro z hr; induction hr with
      | refl _ => exact mem_insert_self _ _
      | step h1 h2 hAdj ih =>
        rcases mem_insert.mp ih with rfl | h2'
        · exact mem_insert_of_mem (hNbrT ▸ (mem_nbrsIn G).mpr ⟨hKySubB h2, hAdj⟩)
        · rw [mem_singleton.mp h2'] at hAdj
          exact (mem_singleton.mp (hNbrU ▸ (mem_nbrsIn G).mpr ⟨hKySubB h2, hAdj⟩)) ▸ mem_insert_self t {u}
    ext z; constructor
    · intro hz; exact hReach z ((oddStop_path_props G sv hd rY hyIso hOddY).2.2.1 t htInKy z hz)
    · intro hz; rcases mem_insert.mp hz with rfl | h2'; exact htInKy; exact (mem_singleton.mp h2') ▸ huInKy
  have hpuAdj : G.Adj p u := by
    have h2 : (nbrsIn G (insert p rY.K) p).card = 2 := (hQyDeg p (mem_insert_self p rY.K)).1
    have hsub : nbrsIn G (insert p rY.K) p ⊆ {t, u} := fun z hz => by
      obtain ⟨hzQ, hpz⟩ := (mem_nbrsIn G).mp hz
      exact hKyEq ▸ (mem_insert.mp hzQ).resolve_left (G.ne_of_adj hpz).symm
    have heq : nbrsIn G (insert p rY.K) p = {t, u} :=
      eq_of_subset_of_card_le hsub (by rw [card_pair htuNe]; omega)
    exact ((mem_nbrsIn G).mp (heq.symm ▸ mem_insert_of_mem (mem_singleton_self u))).2
  -- Same for `rY'.K = {t, u}` so `G.Adj p' t`!
  have hp'tAdj : G.Adj p' t := by
    have huOy' : u ∈ (sv.B ∪ contIns rY'.steps) \ deps y' rY'.steps := by
      have hOy'Fin := (rY'.hOddData hOddY').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have huNotY' : u ≠ y' := fun e => by
        have hpos : 1 ≤ degIn G sv.B y' := card_pos.mpr ⟨t, (mem_nbrsIn G).mpr ⟨htB, e ▸ htuAdj.symm⟩⟩
        omega
      exact (mem_sdiff.mp (hOy'Fin.symm ▸ mem_erase.mpr ⟨huNotY', (mem_sdiff.mp huT).1⟩)).1
    have huInKy' : u ∈ rY'.K := (mem_insert.mp (hQy'Closed p' (mem_insert_self _ _) u (mem_insert_of_mem huOy') hp'uAdj)).resolve_left (G.ne_of_adj hp'uAdj).symm
    have htInKy' : t ∈ rY'.K := hKy'ClosedB u huInKy' t htB htuAdj.symm
    have hKy'Eq : rY'.K = {t, u} := by
      have hNbrT : nbrsIn G sv.B t = {u} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨huB, htuAdj⟩))
          (by rw [card_singleton]; unfold degIn at htDegB1; omega)).symm
      have hNbrU : nbrsIn G sv.B u = {t} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨htB, htuAdj.symm⟩))
          (by rw [card_singleton]; unfold degIn at huDegB1; omega)).symm
      have hReach : ∀ z, ReachIn G rY'.K u z → z ∈ ({t, u} : Finset (Fin n)) := by
        intro z hr; induction hr with
        | refl _ => exact mem_insert_of_mem (mem_singleton_self _)
        | step h1 h2 hAdj ih =>
          rcases mem_insert.mp ih with rfl | h2'
          · exact mem_insert_of_mem (hNbrT ▸ (mem_nbrsIn G).mpr ⟨hKy'SubB h2, hAdj⟩)
          · rw [mem_singleton.mp h2'] at hAdj
            exact (mem_singleton.mp (hNbrU ▸ (mem_nbrsIn G).mpr ⟨hKy'SubB h2, hAdj⟩)) ▸ mem_insert_self t {u}
      ext z; constructor
      · intro hz; exact hReach z ((oddStop_path_props G sv hd rY' hy'Iso hOddY').2.2.1 u huInKy' z hz)
      · intro hz; rcases mem_insert.mp hz with rfl | h2'; exact htInKy'; exact (mem_singleton.mp h2') ▸ huInKy'
    have h2 : (nbrsIn G (insert p' rY'.K) p').card = 2 := ((rY'.hOddData hOddY').2.2.2.2.2.2.2.2.2.2.2.2.2.1 p' (mem_insert_self p' rY'.K)).1
    have hsub : nbrsIn G (insert p' rY'.K) p' ⊆ {t, u} := fun z hz => by
      obtain ⟨hzQ, hpz⟩ := (mem_nbrsIn G).mp hz
      exact hKy'Eq ▸ (mem_insert.mp hzQ).resolve_left (G.ne_of_adj hpz).symm
    have heq : nbrsIn G (insert p' rY'.K) p' = {t, u} :=
      eq_of_subset_of_card_le hsub (by rw [card_pair htuNe]; omega)
    exact ((mem_nbrsIn G).mp (heq.symm ▸ mem_insert_self t {u})).2
  -- `p ≠ p'` since `cT t ≠ cT u`!
  have hpp'Ne : p ≠ p' := fun e => by
    have hctu : sv.cT G t ≠ sv.cT G u := fun ec => htuNe (sv.cT_injOn G htT huT ec)
    have hc1 : G.Adj p (sv.cT G u) := e ▸ (hp'UniqX (sv.cT G u) (sv.exh.hCsub (mem_sdiff.mp (sv.cT_spec G huT).1).1)).mpr hcEndU.symm
    have hc2 := (hpUniqX (sv.cT G u) (sv.exh.hCsub (mem_sdiff.mp (sv.cT_spec G huT).1).1)).mp hc1
    exact hctu (hc2.trans hcEndT).symm
  -- `p' ∉ contIns rY.steps` (since `p'` hits `sv.C` at `cT u`, while continuing insertions miss `sv.C`)!
  have hp'NotContY : p' ∉ contIns rY.steps := fun h => by
    obtain ⟨st, hst, hpeq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
    have hSj := rY.hValid.hSteps j hj
    have hcuC : sv.cT G u ∈ sv.C := (mem_sdiff.mp (sv.cT_spec G huT).1).1
    have hp'cu : G.Adj p' (sv.cT G u) := (hp'UniqX _ (sv.exh.hCsub hcuC)).mpr hcEndU.symm
    have hEq := (hSj.2.2.2.2.1 (sv.cT G u) (sv.exh.hCsub hcuC)).mp (hpeq ▸ hp'cu)
    exact (mem_sdiff.mp hSj.2.2.2.1).2 (hEq ▸ hcuC)
  have hp'H0 : p' ∈ H0 := (mem_sdiff.mp rY'.hpEndH0).1
  have hp'InH1y : p' ∈ colorClassOn (V \ B1y) rY.c1 H := by
    rw [hH1yForm]
    exact mem_sdiff.mpr ⟨mem_union_left _ hp'H0, by simp [show p' ≠ rY.pEnd from hpp'Ne.symm, hp'NotContY]⟩
  -- `t` is a SOLO in `colorClassOn (V \ B1y) rY.c1 H` at `p'`!
  have htSoloH1y : nbrsIn G (colorClassOn (V \ B1y) rY.c1 H) t = {p'} := by
    have htDegH0 : degIn G H0 t = 2 := (hKyEndH t htInKy hptAdj).2.1
    have htNbrH0 : nbrsIn G H0 t = {p, p'} := by
      have hpair : ({p, p'} : Finset (Fin n)) ⊆ nbrsIn G H0 t :=
        insert_subset ((mem_nbrsIn G).mpr ⟨(mem_sdiff.mp rY.hpEndH0).1, hptAdj.symm⟩)
          (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hp'H0, hp'tAdj.symm⟩))
      exact (eq_of_subset_of_card_le hpair (by rw [card_pair hpp'Ne]; unfold degIn at htDegH0; omega)).symm
    ext z; simp only [mem_nbrsIn, mem_singleton]
    constructor
    · rintro ⟨hzH, htz⟩
      rw [hH1yForm] at hzH; obtain ⟨hzU, hzNot⟩ := mem_sdiff.mp hzH
      rcases mem_union.mp hzU with hzH0 | hzD
      · have hm : z ∈ ({p, p'} : Finset (Fin n)) := htNbrH0 ▸ (mem_nbrsIn G).mpr ⟨hzH0, htz⟩
        exact (mem_insert.mp hm).resolve_left (fun h => hzNot (h ▸ mem_insert_self _ _)) |> mem_singleton.mp
      · exfalso
        -- `t ∈ rY.K` has NO neighbor in `deps y rY.steps` (since `rY.K = {t, u} ⊆ Oy` is closed in `sv.B`)!
        have hzB : z ∈ sv.B := by
          rcases mem_insert.mp hzD with rfl | huM
          · exact sv.exh.hDsub rY.hValid.hyD
          · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp huM)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
            have hSj := rY.hValid.hSteps j hj
            have hm : rY.steps[j].u ∈ ({sv.exh.sched[rY.steps[j].idx].u1, sv.exh.sched[rY.steps[j].idx].u2} : Finset (Fin n)) :=
              hSj.2.2.2.2.2.1 ▸ mem_insert_self _ _
            rcases mem_insert.mp hm with h1 | h2
            · exact h1 ▸ (mem_sdiff.mp (hSchedProps.1 _ hSj.1).1).1
            · exact (mem_singleton.mp h2) ▸ (mem_sdiff.mp (hSchedProps.1 _ hSj.1).2.1).1
        have hzInKy : z ∈ rY.K := hKyClosedB t htInKy z hzB htz
        exact (mem_sdiff.mp (hKySub hzInKy)).2 hzD
    · rintro rfl; exact ⟨hp'InH1y, hp'tAdj.symm⟩
  -- `{p, u}` is an isolated edge of `B1y.erase t`, and `B1y.erase t` is bipartite!
  have hB1yErBip : IsBipartiteOn G (B1y.erase t) := by
    have hEq : B1y.erase t = insert p (Oy.erase t) := by
      ext z; simp only [B1y, mem_erase, mem_insert]
      by_cases hzt : z = t
      · subst z; simp [show t ≠ p from (G.ne_of_adj hptAdj).symm]
      · simp [hzt]
    rw [hEq]
    have hpDeg1 : degIn G (Oy.erase t) p ≤ 1 := by
      have hsub : nbrsIn G (Oy.erase t) p ⊆ {u} := fun z hz => by
        obtain ⟨hzEr, hpz⟩ := (mem_nbrsIn G).mp hz
        have hzQ := hQyClosed p (mem_insert_self p rY.K) z (mem_insert_of_mem (mem_of_mem_erase hzEr)) hpz
        have hzKy : z ∈ ({t, u} : Finset (Fin n)) := hKyEq ▸ (mem_insert.mp hzQ).resolve_left (G.ne_of_adj hpz).symm
        exact mem_singleton.mpr ((mem_insert.mp hzKy).resolve_left (mem_erase.mp hzEr).1 |> mem_singleton.mp)
      have := card_le_card hsub; simpa [degIn] using this
    exact isBipartiteOn_insert_le_one G (isBipartiteOn_subset G (erase_subset t Oy) hbipOy) hpDeg1
  have hpIsoEr : nbrsIn G (B1y.erase t) p = {u} := by
    ext z; simp only [mem_nbrsIn, mem_erase, mem_singleton]
    constructor
    · rintro ⟨⟨hzt, hzB1⟩, hpz⟩
      have hzQ := hQyClosed p (mem_insert_self _ _) z hzB1 hpz
      have hzKy : z ∈ ({t, u} : Finset (Fin n)) := hKyEq ▸ (mem_insert.mp hzQ).resolve_left (G.ne_of_adj hpz).symm
      exact (mem_insert.mp hzKy).resolve_left hzt |> mem_singleton.mp
    · rintro rfl; exact ⟨⟨htuNe.symm, mem_insert_of_mem huOy⟩, hpuAdj⟩
  have huIsoEr : nbrsIn G (B1y.erase t) u = {p} := by
    ext z; simp only [mem_nbrsIn, mem_erase, mem_singleton]
    constructor
    · rintro ⟨⟨hzt, hzB1⟩, huz⟩
      have hzQ := hQyClosed u (mem_insert_of_mem huInKy) z hzB1 huz
      rcases mem_insert.mp hzQ with rfl | hzKy
      · rfl
      · rw [hKyEq] at hzKy
        rcases mem_insert.mp hzKy with rfl | h2
        · exact (hzt rfl).elim
        · exact (G.ne_of_adj huz (mem_singleton.mp h2).symm).elim
    · rintro rfl; exact ⟨⟨G.ne_of_adj hptAdj, mem_insert_self p Oy⟩, hpuAdj.symm⟩
  -- Exchange `t` for `p'` via `soloExchange`!
  have hEq := savedTwoSync_eq G hSync
  have ⟨hS, hc, hD, _, hHs, _, _, _, _, _, hSched⟩ := hSync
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
  have hB1yErCard : (B1y.erase t).card = 2 * s := by
    rw [card_erase_of_mem (mem_insert_of_mem htOy), st1y.dcard]; omega
  have hbalEr : IsEqualOn G (B1y.erase t) 2 (balanceTwo G (B1y.erase t) s) :=
    balanceTwo_spec G hB1yErCard hB1yErBip
      (fun x hx => (degIn_mono G (erase_subset t B1y) x).trans (hdegB1y x (mem_of_mem_erase hx)))
  let bal : Unit → (Fin n → Fin 2) × Option FixedSchedule.CallTree :=
    fun _ => (balanceTwo G (B1y.erase t) s, none)
  have hExSpec := soloExchange_spec G (hB := hB) (bal := bal) st1y hd
    (Or.inr ⟨sv.env.hHs hH, htH1y, hHleaf⟩) (mem_insert_of_mem htOy) hp'InH1y htSoloH1y
    ⟨hbalEr, oracleTreeOk_none 2 B1y.card s⟩
  unfold isolated_edge_tu_trial_fn
  dsimp only
  rw [← hEq.1, ← hRY.1, ← hRY.2.1, ← hRY.2.2.2.2.1, ← hRY'.2.1, ← hS, ← hSched]
  cases hres : soloExchange G V B1y A hB sv.env.S H tH rY.c1 t p' bal with
  | some pr =>
    dsimp only; exact (hExSpec.1 pr.1 pr.2 hres).1
  | none =>
    dsimp only
    obtain ⟨_, _, st2, hOther2', hH2eq', _, _⟩ := hExSpec.2 hres
    set B2 := insert p' (B1y.erase t)
    set c2 := Function.update rY.c1 t H
    have hOther2 : ∀ k' ∈ A.erase H, colorClassOn (V \ B2) c2 k' = colorClassOn sv.U0 sv.env.c k' :=
      fun k' hk' => (hOther2' k' hk').trans (hOther1y k' hk')
    have hMovKeep2 : movable G sv.U0 sv.env.c A H ⊆ colorClassOn (V \ B2) c2 H := by
      intro m hm
      have hmNeP' : m ≠ p' := fun e => by
        have hm' : p' ∈ movable G sv.U0 sv.env.c A H := e ▸ hm
        exact (mem_sdiff.mp rY'.hpEndH0).2 hm'
      rw [hH2eq']; exact mem_insert_of_mem (mem_erase.mpr ⟨hmNeP', hMovKeepy hm⟩)
    -- Prove `B2 = insert p' (B1y.erase t)` is BIPARTITE via `bipartite_attach_isolated_edge`!
    have hp'NotEr : p' ∉ B1y.erase t := fun h =>
      (mem_sdiff.mp (mem_filter.mp hp'InH1y).1).2 (mem_of_mem_erase h)
    have hp'NotP : ¬ G.Adj p' p := fun h =>
      sv.env.st.proper p' (mem_filter.mp hp'H0).1 p (mem_filter.mp (mem_sdiff.mp rY.hpEndH0).1).1 h
        ((mem_filter.mp hp'H0).2.trans (mem_filter.mp (mem_sdiff.mp rY.hpEndH0).1).2.symm)
    have hp'RestDeg1 : degIn G ((B1y.erase t) \ {p, u}) p' ≤ 1 := by
      have hp'DegB3 := degB_le_three_of_nonMov G sv hd hH hp'H0 (mem_sdiff.mp rY'.hpEndH0).2
      have hsub : nbrsIn G ((B1y.erase t) \ {p, u}) p' ⊆ (nbrsIn G sv.B p') \ {t, u} := fun z hz => by
        obtain ⟨hzR, hp'z⟩ := (mem_nbrsIn G).mp hz
        obtain ⟨hzEr, hzNotPU⟩ := mem_sdiff.mp hzR
        have hzOy : z ∈ Oy := (mem_insert.mp (mem_of_mem_erase hzEr)).resolve_left fun h => hzNotPU (h ▸ mem_insert_self _ _)
        have hzB : z ∈ sv.B := by
          rcases mem_union.mp (mem_sdiff.mp hzOy).1 with hzB | hzC
          · exact hzB
          · exfalso
            obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzC)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
            have hpjH0 : rY.steps[j].p ∈ H0 := (mem_sdiff.mp (rY.hValid.hSteps j hj).2.1).1
            exact sv.env.st.proper p' (mem_filter.mp hp'H0).1 _ (mem_filter.mp hpjH0).1 hp'z
              ((mem_filter.mp hp'H0).2.trans (mem_filter.mp hpjH0).2.symm)
        exact mem_sdiff.mpr ⟨(mem_nbrsIn G).mpr ⟨hzB, hp'z⟩, by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨(mem_erase.mp hzEr).1, fun h => hzNotPU (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩⟩
      have hpair : ({t, u} : Finset (Fin n)) ⊆ nbrsIn G sv.B p' :=
        insert_subset ((mem_nbrsIn G).mpr ⟨htB, hp'tAdj⟩) (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨huB, hp'uAdj⟩))
      have h1 := card_le_card hsub
      rw [card_sdiff_of_subset hpair, card_pair htuNe] at h1
      unfold degIn at hp'DegB3 ⊢; omega
    have hB2bip : IsBipartiteOn G B2 :=
      bipartite_attach_isolated_edge G hB1yErBip
        (mem_erase.mpr ⟨G.ne_of_adj hptAdj, mem_insert_self p Oy⟩)
        (mem_erase.mpr ⟨htuNe.symm, mem_insert_of_mem huOy⟩)
        (G.ne_of_adj hpuAdj) hpIsoEr huIsoEr hp'NotEr hp'NotP hp'RestDeg1
    -- Replay the EXACT SAME schedule `schedY := applySteps sv.exh.sched rY.steps` via `testBipartiteReplay_gen_fn_spec` (`S = ∅`)!
    set schedY := applySteps sv.exh.sched rY.steps
    have hlenY : schedY.length = sv.exh.sched.length := applySteps_length _ _
    have htbr := testBipartiteReplay_gen_fn_spec G (hB := hB) sv hval hSync hd hH st2 hB2bip hOther2 hMovKeep2 schedY hlenY
      (fun i hi => by
        obtain ⟨hcEq, hCase⟩ := hRepY i hi (by omega)
        refine ⟨hcEq, ?_⟩
        by_cases hiRep : i ∈ repIdxs rY.steps
        · obtain ⟨st, hst, hiEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hiRep)
          obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hst
          have hSl := rY.hValid.hSteps l hl
          have hEql := applySteps_getElem_of_mem sv.exh.sched rY.steps rY.hValid.hIdxNodup l hl hSl.1
          have hGet : schedY[i]'(by omega) = { u1 := rY.steps[l].p, u2 := rY.steps[l].v, c := rY.steps[l].c } := by
            simp only [schedY, ← hiEq]; exact hEql
          have h1H0 : schedY[i].u1 ∈ H0 := by rw [hGet]; exact (mem_sdiff.mp hSl.2.1).1
          rcases hCase with ⟨hEq, _, _⟩ | ⟨h1O, h2O, hne', h12', hIso1, _, _, hs1, hs2, hOld, hDisj⟩
          · exfalso; exact Finset.disjoint_left.mp hDisjBH0 (hEq ▸ (mem_sdiff.mp (hSchedProps.1 i hi).1).1) h1H0
          · have htNotY : t ≠ y := fun e => (mem_sdiff.mp htT).2 (e ▸ hyY)
            have htNotSY : t ∉ schedVerts schedY := fun h =>
              (mem_sdiff.mp (hOyFin.symm ▸ mem_erase.mpr ⟨htNotY, (mem_sdiff.mp htT).1⟩)).2 h
            have h1neT : schedY[i].u1 ≠ t := fun e =>
              htNotSY (mem_schedVerts.mpr ⟨schedY[i], List.getElem_mem (by omega), Or.inl e.symm⟩)
            have h2neT : schedY[i].u2 ≠ t := fun e =>
              htNotSY (mem_schedVerts.mpr ⟨schedY[i], List.getElem_mem (by omega), Or.inr e.symm⟩)
            refine Or.inr ⟨mem_insert_of_mem (mem_erase.mpr ⟨h1neT, mem_insert_of_mem h1O⟩),
              mem_insert_of_mem (mem_erase.mpr ⟨h2neT, mem_insert_of_mem h2O⟩), hne', h12',
              ⟨∅, empty_subset _, disjoint_empty_left _, disjoint_empty_left _, Or.inl fun z hz => ?_⟩,
              hs1, hs2, hOld, hDisj⟩
            obtain ⟨hzB2, h1z⟩ := (mem_nbrsIn G).mp hz
            rcases mem_insert.mp hzB2 with rfl | hzEr
            · exact (sv.env.st.proper _ (mem_filter.mp h1H0).1 p' (mem_filter.mp hp'H0).1 h1z
                ((mem_filter.mp h1H0).2.trans (mem_filter.mp hp'H0).2.symm)).elim
            · rcases mem_insert.mp (mem_of_mem_erase hzEr) with rfl | hzO
              · exact (sv.env.st.proper _ (mem_filter.mp h1H0).1 p (mem_filter.mp (mem_sdiff.mp rY.hpEndH0).1).1 h1z
                  ((mem_filter.mp h1H0).2.trans (mem_filter.mp (mem_sdiff.mp rY.hpEndH0).1).2.symm)).elim
              · exact hIso1.subset ((mem_nbrsIn G).mpr ⟨hzO, h1z⟩)
        · have hEq : schedY[i]'(by omega) = sv.exh.sched[i] :=
            applySteps_getElem_of_notMem sv.exh.sched rY.steps i hi hiRep
          have h1neT : sv.exh.sched[i].u1 ≠ t := fun e => (mem_sdiff.mp (hSchedProps.1 i hi).1).2 (e ▸ (mem_sdiff.mp htT).1)
          have h2neT : sv.exh.sched[i].u2 ≠ t := fun e => (mem_sdiff.mp (hSchedProps.1 i hi).2.1).2 (e ▸ (mem_sdiff.mp htT).1)
          have h12O : sv.exh.sched[i].u1 ∈ Oy ∧ sv.exh.sched[i].u2 ∈ Oy := by
            rcases hCase with ⟨_, h1, h2⟩ | ⟨h1, h2, _⟩
            · exact ⟨h1, h2⟩
            · exact ⟨hEq ▸ h1, hEq ▸ h2⟩
          exact Or.inl ⟨hEq, mem_insert_of_mem (mem_erase.mpr ⟨h1neT, mem_insert_of_mem h12O.1⟩),
            mem_insert_of_mem (mem_erase.mpr ⟨h2neT, mem_insert_of_mem h12O.2⟩)⟩)
    cases htbrRes : testBipartiteReplay_fn G (s := s) V B2 A hB sd H c2 schedY with
    | exit ex => rw [htbrRes] at htbr; exact htbr
    | improve sd' => rw [htbrRes] at htbr; exact htbr
    | none =>
      rw [htbrRes] at htbr; dsimp only at htbr ⊢
      obtain ⟨_, hYcardLe⟩ := htbr
      have hpNotSY : p ∉ schedVerts schedY := fun h => by
        obtain ⟨it, hit, hpeq⟩ := mem_schedVerts.mp h
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hit
        have hj' : j < sv.exh.sched.length := by omega
        by_cases hjRep : j ∈ repIdxs rY.steps
        · obtain ⟨st, hst, hjEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hjRep)
          obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hst
          have hSl := rY.hValid.hSteps l hl
          have hEql := applySteps_getElem_of_mem sv.exh.sched rY.steps rY.hValid.hIdxNodup l hl hSl.1
          have hGet : schedY[j] = { u1 := rY.steps[l].p, u2 := rY.steps[l].v, c := rY.steps[l].c } := by
            simp only [schedY, ← hjEq]; exact hEql
          rw [hGet] at hpeq
          rcases hpeq with h1 | h2
          · have hmC : p ∈ contIns rY.steps := by
              rw [h1]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨rY.steps[l], List.getElem_mem hl, rfl⟩)
            exact rY.hpEndNotCont hmC
          · have hpH0' : p ∈ H0 := (mem_sdiff.mp rY.hpEndH0).1
            have hm : rY.steps[l].v ∈ ({sv.exh.sched[rY.steps[l].idx].u1, sv.exh.sched[rY.steps[l].idx].u2} : Finset (Fin n)) :=
              hSl.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hm with h' | h'
            · exact Finset.disjoint_left.mp hDisjBH0 (by rw [h2, h']; exact (mem_sdiff.mp (hSchedProps.1 _ hSl.1).1).1) hpH0'
            · exact Finset.disjoint_left.mp hDisjBH0 (by rw [h2, mem_singleton.mp h']; exact (mem_sdiff.mp (hSchedProps.1 _ hSl.1).2.1).1) hpH0'
        · rw [applySteps_getElem_of_notMem sv.exh.sched rY.steps j hj' hjRep] at hpeq
          have hpH0' : p ∈ H0 := (mem_sdiff.mp rY.hpEndH0).1
          rcases hpeq with h1 | h2
          · exact Finset.disjoint_left.mp hDisjBH0 (by rw [h1]; exact (mem_sdiff.mp (hSchedProps.1 j hj').1).1) hpH0'
          · exact Finset.disjoint_left.mp hDisjBH0 (by rw [h2]; exact (mem_sdiff.mp (hSchedProps.1 j hj').2.1).1) hpH0'
      have hp'NotSY : p' ∉ schedVerts schedY := fun h => by
        obtain ⟨it, hit, hpeq⟩ := mem_schedVerts.mp h
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hit
        have hj' : j < sv.exh.sched.length := by omega
        by_cases hjRep : j ∈ repIdxs rY.steps
        · obtain ⟨st, hst, hjEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hjRep)
          obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hst
          have hSl := rY.hValid.hSteps l hl
          have hEql := applySteps_getElem_of_mem sv.exh.sched rY.steps rY.hValid.hIdxNodup l hl hSl.1
          have hGet : schedY[j] = { u1 := rY.steps[l].p, u2 := rY.steps[l].v, c := rY.steps[l].c } := by
            simp only [schedY, ← hjEq]; exact hEql
          rw [hGet] at hpeq
          rcases hpeq with h1 | h2
          · exact hp'NotContY (by rw [h1]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨rY.steps[l], List.getElem_mem hl, rfl⟩))
          · have hm : rY.steps[l].v ∈ ({sv.exh.sched[rY.steps[l].idx].u1, sv.exh.sched[rY.steps[l].idx].u2} : Finset (Fin n)) :=
              hSl.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hm with h' | h'
            · exact Finset.disjoint_left.mp hDisjBH0 (by rw [h2, h']; exact (mem_sdiff.mp (hSchedProps.1 _ hSl.1).1).1) hp'H0
            · exact Finset.disjoint_left.mp hDisjBH0 (by rw [h2, mem_singleton.mp h']; exact (mem_sdiff.mp (hSchedProps.1 _ hSl.1).2.1).1) hp'H0
        · rw [applySteps_getElem_of_notMem sv.exh.sched rY.steps j hj' hjRep] at hpeq
          rcases hpeq with h1 | h2
          · exact Finset.disjoint_left.mp hDisjBH0 (by rw [h1]; exact (mem_sdiff.mp (hSchedProps.1 j hj').1).1) hp'H0
          · exact Finset.disjoint_left.mp hDisjBH0 (by rw [h2]; exact (mem_sdiff.mp (hSchedProps.1 j hj').2.1).1) hp'H0
      have hD2eq : B2 \ schedVerts schedY = insert p' (insert p ((sv.D.erase y).erase t)) := by
        rw [← hOyFin]
        ext z; simp only [B2, B1y, mem_sdiff, mem_insert, mem_erase]
        by_cases hzp' : z = p'
        · subst z; simp [hp'NotSY]
        · by_cases hzp : z = p
          · subst z; simp [hzp', hpNotSY, G.ne_of_adj hptAdj]
          · by_cases hzt : z = t
            · subst z; simp [hzp', hzp]
            · simp only [Oy, mem_sdiff, mem_union]; simp [hzp', hzp, hzt]
      have hpDegC1 : degIn G sv.C p ≤ 1 := by
        have hsub : nbrsIn G sv.C p ⊆ {rY.cEnd} := fun z hz => by
          obtain ⟨hzC, hpz⟩ := (mem_nbrsIn G).mp hz
          exact mem_singleton.mpr ((hpUniqX z (sv.exh.hCsub hzC)).mp hpz)
        have := card_le_card hsub; simpa [degIn] using this
      have hp'DegC1 : degIn G sv.C p' ≤ 1 := by
        have hsub : nbrsIn G sv.C p' ⊆ {rY'.cEnd} := fun z hz => by
          obtain ⟨hzC, hpz⟩ := (mem_nbrsIn G).mp hz
          exact mem_singleton.mpr ((hp'UniqX z (sv.exh.hCsub hzC)).mp hpz)
        have := card_le_card hsub; simpa [degIn] using this
      have hpNotD : p ∉ sv.D := fun h => Finset.disjoint_left.mp hDisjBH0 (sv.exh.hDsub h) (mem_sdiff.mp rY.hpEndH0).1
      have hp'NotD : p' ∉ sv.D := fun h => Finset.disjoint_left.mp hDisjBH0 (sv.exh.hDsub h) hp'H0
      have hFilt : (insert p' (insert p ((sv.D.erase y).erase t))).filter (fun z => 2 ≤ degIn G sv.C z) =
          sv.Y.erase y := by
        ext z; simp only [SavedTwo.Y, mem_filter, mem_insert, mem_erase]
        by_cases hzp' : z = p'
        · subst z; simp only [true_or, true_and, hp'NotD, and_false]; omega
        · by_cases hzp : z = p
          · subst z; simp only [hzp', false_or, true_or, true_and, hpNotD, and_false]; omega
          · by_cases hzt : z = t
            · subst z; have := sv.t_degC_eq_one G htT; simp only [hzp', hzp, false_or]; omega
            · simp [hzp', hzp, hzt, and_assoc]
      rw [hD2eq, hFilt, card_erase_of_mem hyY] at hYcardLe
      have hpos : 1 ≤ sv.Y.card := card_pos.mpr ⟨y, hyY⟩
      omega

/-! ### 5. Helper lemmas for Lemma 9.11 (`h = 2`): pinning surviving vertices -/

/-- Per-`(H, y, t)` step of Lemma 9.11 (`d_X(t) ≥ 2`) linked directly to `pinSurviving_deg2_fn`. -/
theorem twoHelpers_deg2_step_fn_spec {V : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {sd : SavedTwoData n r} {H : Fin r} {y t : Fin n} {rdY : ReqReportData n r}
    (sv : SavedTwo G V A s) (hval : sd.Valid G V A s) (hSync : SavedTwoSync G sv sd)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hH : H ∈ sv.env.Hs)
    (rY : ReqReport G sv H y) (hRY : ReqReportSync G rY rdY)
    (hyY : y ∈ sv.Y) (hyIso : degIn G sv.B y = 0) (hOdd : rY.isOdd = true)
    (htT : t ∈ sv.T) (htDegX2 : 2 ≤ degIn G sv.X0 t)
    (htNbrD : ∀ w ∈ sv.B, G.Adj t w → w ∈ sv.D) (hcEnd : rY.cEnd = sv.cT G t) :
    match pinSurviving_deg2_fn G s V ((sd.B ∪ contIns rdY.steps) \ deps y rdY.steps) A hB sd H rdY.c1 rdY.pEnd t
        (applySteps sd.exh.sched rdY.steps) with
    | some ex => ex.Valid G V A s
    | none =>
      ∃ (i : ℕ) (hi : i < sv.exh.sched.length) (K : Finset (Fin n)),
        sv.exh.sched[i].u1 ∈ K ∧ G.Adj sv.exh.sched[i].c t ∧
        K ⊆ sv.B ∧ (∀ x ∈ K, ∀ z ∈ sv.B, G.Adj x z → z ∈ K) ∧
        (∀ x ∈ K, ∀ z ∈ K, ReachIn G K x z) ∧
        (∀ x ∈ K, degIn G sv.B x = 1 →
          degIn G (colorClassOn sv.U0 sv.env.c H) x = 2 ∧
          ∀ H' ∈ sv.env.Hs.erase H, degIn G (colorClassOn sv.U0 sv.env.c H') x = 1) ∧
        (∃ e ∈ K, degIn G sv.B e = 1) := by
  have hEq := savedTwoSync_eq G hSync
  have hSchedProps := sched_items_disjoint_and_notC G sv hd
  obtain ⟨hpNotO, st1, hbipO, hdegB1, hAllC, hOther1, _, hMovKeep,
    _, _, _, _, _, _, hQclosed, _, hpUniqX, hCdegOther, hOfin, hRep⟩ := rY.hOddData hOdd
  obtain ⟨hKsubB, hKclosedB, hKconn, hKdegX1, hKendH, hKintDeg2, ⟨e, heK, hpe⟩⟩ :=
    oddStop_path_props G sv hd rY hyIso hOdd
  set O := (sv.B ∪ contIns rY.steps) \ deps y rY.steps
  set sched' := applySteps sv.exh.sched rY.steps
  have htNotK : t ∉ rY.K := fun h => by have := hKdegX1 t h; omega
  have htOfin : t ∈ O \ schedVerts sched' :=
    hOfin.symm ▸ mem_erase.mpr ⟨fun e' => (mem_sdiff.mp htT).2 (e' ▸ hyY), (mem_sdiff.mp htT).1⟩
  have hptNot : ¬ G.Adj rY.pEnd t := fun h => by
    have h1 := hQclosed rY.pEnd (mem_insert_self _ _) t (mem_insert_of_mem (mem_sdiff.mp htOfin).1) h
    exact htNotK ((mem_insert.mp h1).resolve_left (G.ne_of_adj h).symm)
  have htNoSched : ∀ u ∈ schedVerts sched', ¬ G.Adj t u := by
    intro u hu htu
    obtain ⟨it, hit, huEq⟩ := mem_schedVerts.mp hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hit
    have hj' : j < sv.exh.sched.length := by simpa [sched', applySteps_length] using hj
    by_cases hjRep : j ∈ repIdxs rY.steps
    · obtain ⟨st, hst, hjEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hjRep)
      obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hst
      have hSl := rY.hValid.hSteps l hl
      have hEql := applySteps_getElem_of_mem sv.exh.sched rY.steps rY.hValid.hIdxNodup l hl hSl.1
      have hGet : sched'[j] = { u1 := rY.steps[l].p, u2 := rY.steps[l].v, c := rY.steps[l].c } := by
        simp only [sched', ← hjEq]; exact hEql
      rw [hGet] at huEq
      rcases huEq with rfl | rfl
      · have htIn : t ∈ ({prevDepAt y rY.steps l, rY.steps[l].u, rY.steps[l].v} : Finset (Fin n)) :=
          hSl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ (mem_nbrsIn G).mpr ⟨sv.exh.hDsub (mem_sdiff.mp htT).1, htu.symm⟩
        rcases mem_insert.mp htIn with h1 | h2
        · have hprevDep : prevDepAt y rY.steps l ∈ deps y rY.steps := by
            unfold prevDepAt; cases l with
            | zero => exact mem_insert_self _ _
            | succ m =>
              have hmlt : m < rY.steps.length := by omega
              simp only [dite_eq_left hmlt]
              exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨rY.steps[m], List.getElem_mem hmlt, rfl⟩))
          exact (mem_sdiff.mp (mem_sdiff.mp htOfin).1).2 (h1 ▸ hprevDep)
        · have hm : t ∈ ({sv.exh.sched[rY.steps[l].idx].u1, sv.exh.sched[rY.steps[l].idx].u2} : Finset (Fin n)) :=
            hSl.2.2.2.2.2.1 ▸ h2
          rcases mem_insert.mp hm with h' | h'
          · exact (mem_sdiff.mp (hSchedProps.1 _ hSl.1).1).2 (h' ▸ (mem_sdiff.mp htT).1)
          · exact (mem_sdiff.mp (hSchedProps.1 _ hSl.1).2.1).2 ((mem_singleton.mp h') ▸ (mem_sdiff.mp htT).1)
      · have hm : rY.steps[l].v ∈ ({sv.exh.sched[rY.steps[l].idx].u1, sv.exh.sched[rY.steps[l].idx].u2} : Finset (Fin n)) :=
          hSl.2.2.2.2.2.1 ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp hm with h' | h'
        · exact (mem_sdiff.mp (hSchedProps.1 _ hSl.1).1).2 (htNbrD _ (h' ▸ (mem_sdiff.mp (hSchedProps.1 _ hSl.1).1).1) (h' ▸ htu))
        · exact (mem_sdiff.mp (hSchedProps.1 _ hSl.1).2.1).2 (htNbrD _ ((mem_singleton.mp h') ▸ (mem_sdiff.mp (hSchedProps.1 _ hSl.1).2.1).1) ((mem_singleton.mp h') ▸ htu))
    · rw [applySteps_getElem_of_notMem sv.exh.sched rY.steps j hj' hjRep] at huEq
      rcases huEq with rfl | rfl
      · exact (mem_sdiff.mp (hSchedProps.1 j hj').1).2 (htNbrD _ (mem_sdiff.mp (hSchedProps.1 j hj').1).1 htu)
      · exact (mem_sdiff.mp (hSchedProps.1 j hj').2.1).2 (htNbrD _ (mem_sdiff.mp (hSchedProps.1 j hj').2.1).1 htu)
  have hpin := pinSurviving_deg2_fn_spec G (hB := hB) sv hval hSync hd hH st1 hpNotO hbipO hdegB1 hAllC
      hOther1 hMovKeep hQclosed htT htOfin hptNot htNoSched
      (fun x hx => by rw [← hcEnd]; exact hpUniqX x hx)
      (fun c' hc' hne => hCdegOther c' hc' (hcEnd ▸ hne))
      (applySteps_length _ _) (hOfin ▸ erase_subset _ _) hRep
  rw [← hEq.1, ← hRY.1, ← hRY.2.2.2.2.1, ← hRY.2.1, ← hSync.2.2.2.2.2.2.2.2.2.2]
  cases hres : pinSurviving_deg2_fn G s V O A hB sd H rY.c1 rY.pEnd t sched' with
  | some ex => rw [hres] at hpin; exact hpin
  | none =>
    rw [hres] at hpin; dsimp only at hpin ⊢
    obtain ⟨i, hi, _, hu1K, _, hcit⟩ := hpin
    refine ⟨i, hi, rY.K, hu1K, hcit, hKsubB, hKclosedB, hKconn, fun x hxK hxDeg1 => ?_, e, heK, (hKendH e heK hpe).1⟩
    have hpx : G.Adj rY.pEnd x := by
      by_contra hnot; have := hKintDeg2 x hxK hnot; omega
    exact (hKendH x hxK hpx).2

/-- Counting conclusion of Lemma 9.11 (`d_X(t) ≥ 2`): given per-helper pinning witnesses `hPick`,
we have `Ks.card ≤ deg_X(t) - 1`! -/
lemma twoHelpers_k_le_of_picks {V : Finset (Fin n)} {A : Finset (Fin r)}
    (sv : SavedTwo G V A s) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    {t : Fin n} (htT : t ∈ sv.T) (Ks : Finset (Fin r)) (hKsSub : Ks ⊆ sv.env.Hs)
    (hPick : ∀ H ∈ Ks, ∃ (i : ℕ) (hi : i < sv.exh.sched.length) (K : Finset (Fin n)),
        sv.exh.sched[i].u1 ∈ K ∧ G.Adj sv.exh.sched[i].c t ∧
        K ⊆ sv.B ∧ (∀ x ∈ K, ∀ z ∈ sv.B, G.Adj x z → z ∈ K) ∧
        (∀ x ∈ K, ∀ z ∈ K, ReachIn G K x z) ∧
        (∀ x ∈ K, degIn G sv.B x = 1 →
          degIn G (colorClassOn sv.U0 sv.env.c H) x = 2 ∧
          ∀ H' ∈ sv.env.Hs.erase H, degIn G (colorClassOn sv.U0 sv.env.c H') x = 1) ∧
        (∃ e ∈ K, degIn G sv.B e = 1)) :
    Ks.card ≤ degIn G sv.X0 t - 1 := by
  have hSchedProps := sched_items_disjoint_and_notC G sv hd
  ·
    classical
    let idxOf (H : Fin r) : ℕ := if hH : H ∈ Ks then (hPick H hH).choose else 0
    have hidxLt : ∀ H (hH : H ∈ Ks), idxOf H < sv.exh.sched.length := fun H hH => by
      simp only [idxOf, dite_eq_left hH]; exact (hPick H hH).choose_spec.choose
    have hidxSpec : ∀ H (hH : H ∈ Ks), idxOf H < sv.exh.sched.length ∧
        ∃ K : Finset (Fin n), (sv.exh.sched[idxOf H]'(hidxLt H hH)).u1 ∈ K ∧
          G.Adj (sv.exh.sched[idxOf H]'(hidxLt H hH)).c t ∧
          K ⊆ sv.B ∧ (∀ x ∈ K, ∀ z ∈ sv.B, G.Adj x z → z ∈ K) ∧
          (∀ x ∈ K, ∀ z ∈ K, ReachIn G K x z) ∧
          (∀ x ∈ K, degIn G sv.B x = 1 →
            degIn G (colorClassOn sv.U0 sv.env.c H) x = 2 ∧
            ∀ H' ∈ sv.env.Hs.erase H, degIn G (colorClassOn sv.U0 sv.env.c H') x = 1) ∧
          (∃ e ∈ K, degIn G sv.B e = 1) := by
      intro H hH; simp only [idxOf, dite_eq_left hH]
      exact ⟨(hPick H hH).choose_spec.choose, (hPick H hH).choose_spec.choose_spec⟩
    let cOf (H : Fin r) : Fin n :=
      if hH : H ∈ Ks then (sv.exh.sched[idxOf H]'(hidxSpec H hH).1).c else t
    have hMaps : ∀ H ∈ Ks, cOf H ∈ (nbrsIn G sv.X0 t).erase (sv.cT G t) := by
      intro H hH; simp only [cOf, dite_eq_left hH]
      obtain ⟨hi, _, _, hct, _⟩ := hidxSpec H hH
      have hcNotC := (hSchedProps.1 _ hi).2.2.2.1
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hcNotC).2 (e ▸ (mem_sdiff.mp (sv.cT_spec G htT).1).1),
        (mem_nbrsIn G).mpr ⟨(mem_sdiff.mp hcNotC).1, hct.symm⟩⟩
    have hInj : Set.InjOn cOf (Ks : Set (Fin r)) := by
      intro H1 hH1 H2 hH2 heq
      have hH1' : H1 ∈ Ks := hH1
      have hH2' : H2 ∈ Ks := hH2
      by_contra hne
      simp only [cOf, dite_eq_left hH1', dite_eq_left hH2'] at heq
      obtain ⟨hi1, K1, hu1, _, _, hK1cl, _, hK1deg1, _⟩ := hidxSpec H1 hH1'
      obtain ⟨hi2, K2, hu2, _, hK2B, _, hK2co, hK2deg1, e2, he2K2, he2Deg1⟩ := hidxSpec H2 hH2'
      have hidxEq : idxOf H1 = idxOf H2 := by
        by_contra hneI
        exact (hSchedProps.2 _ hi1 _ hi2 hneI).2.2.2.2 heq
      have huIn2 : (sv.exh.sched[idxOf H1]'hi1).u1 ∈ K2 := by
        have hEqGet : sv.exh.sched[idxOf H1]'hi1 = sv.exh.sched[idxOf H2]'hi2 := by congr 1
        rw [hEqGet]; exact hu2
      have hReachK : ∀ x y, ReachIn G K2 x y → x ∈ K1 → y ∈ K1 := by
        intro x y hr hx1; induction hr with
        | refl _ => exact hx1
        | step _ h2 hAdj ih => exact hK1cl _ ih _ (hK2B h2) hAdj
      have he2InK1 : e2 ∈ K1 := hReachK _ e2 (hK2co _ huIn2 e2 he2K2) hu1
      have h1 := (hK1deg1 e2 he2InK1 he2Deg1).2 H2 (mem_erase.mpr ⟨Ne.symm hne, hKsSub hH2⟩)
      have h2 := (hK2deg1 e2 he2K2 he2Deg1).1
      omega
    have h1 := card_le_card_of_injOn cOf hMaps hInj
    have hcTIn : sv.cT G t ∈ nbrsIn G sv.X0 t :=
      (mem_nbrsIn G).mpr ⟨sv.exh.hCsub (mem_sdiff.mp (sv.cT_spec G htT).1).1, (sv.cT_spec G htT).2.2⟩
    rw [card_erase_of_mem hcTIn] at h1
    exact h1

/-- If `t ∈ sv.T`, `deg_X(t) = 1`, and `rY` is an isolated-root odd stop of `H` at `sv.cT G t`,
then either we exit (`calls = 0`) OR `G.Adj rY.pEnd t` (making `t` an endpoint of `rY.K`,
with `deg_B(t) = 1`, `deg_H(t) = 2`, `deg_{H'}(t) = 1` for `H' ≠ H`, and its unique `B`-neighbor
`u` in `rY.K` having `deg_X(u) = 1`)! -/
theorem twoHelpers_deg1_end_fn_spec {V : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {sd : SavedTwoData n r} {H : Fin r} {y t : Fin n} {rdY : ReqReportData n r}
    (sv : SavedTwo G V A s) (hval : sd.Valid G V A s) (hSync : SavedTwoSync G sv sd)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (rY : ReqReport G sv H y) (hRY : ReqReportSync G rY rdY)
    (hyY : y ∈ sv.Y) (hyIso : degIn G sv.B y = 0) (hOdd : rY.isOdd = true)
    (htT : t ∈ sv.T) (htDegX1 : degIn G sv.X0 t = 1) (hcEnd : rY.cEnd = sv.cT G t) :
    match pinSurviving_deg1_fn G s V ((sd.B ∪ contIns rdY.steps) \ deps y rdY.steps) A hB sd H rdY.c1 rdY.pEnd t with
    | some ex => ex.Valid G V A s
    | none =>
      G.Adj rY.pEnd t ∧
      degIn G sv.B t = 1 ∧
      degIn G (colorClassOn sv.U0 sv.env.c H) t = 2 ∧
      (∀ H' ∈ sv.env.Hs.erase H, degIn G (colorClassOn sv.U0 sv.env.c H') t = 1) ∧
      ∃ u ∈ sv.B, nbrsIn G sv.B t = {u} ∧ degIn G sv.X0 u = 1 ∧
        (∀ z ∈ sv.B, G.Adj u z → degIn G sv.X0 z = 1) := by
  have hH := rY.hValid.hH
  obtain ⟨hpNotO, st1, hbipO, hdegB1, hAllC, hOther1, _, hMovKeep,
    _, _, _, _, _, _, hQclosed, _, hpUniqX, _, hOfin, _⟩ := rY.hOddData hOdd
  set O := (sv.B ∪ contIns rY.steps) \ deps y rY.steps
  have htNotY : t ≠ y := fun e => (mem_sdiff.mp htT).2 (e ▸ hyY)
  have htO : t ∈ O :=
    (mem_sdiff.mp (hOfin.symm ▸ mem_erase.mpr ⟨htNotY, (mem_sdiff.mp htT).1⟩)).1
  have htSoloX : ∀ x ∈ sv.X0, G.Adj t x ↔ x = sv.cT G t := by
    have hcTIn : sv.cT G t ∈ nbrsIn G sv.X0 t :=
      (mem_nbrsIn G).mpr ⟨sv.exh.hCsub (mem_sdiff.mp (sv.cT_spec G htT).1).1, (sv.cT_spec G htT).2.2⟩
    have hEq : nbrsIn G sv.X0 t = {sv.cT G t} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcTIn) (by rw [card_singleton]; unfold degIn at htDegX1; omega)).symm
    intro x hx; constructor
    · intro htx; exact mem_singleton.mp (hEq ▸ (mem_nbrsIn G).mpr ⟨hx, htx⟩)
    · rintro rfl; exact (sv.cT_spec G htT).2.2
  have hcNbrsD : ∀ z ∈ O, G.Adj (sv.cT G t) z → z ∈ sv.D := by
    intro z hzO hcz
    have hzB : z ∈ sv.B := by
      rcases mem_union.mp (mem_sdiff.mp hzO).1 with hzB | hzC
      · exact hzB
      · exfalso
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzC)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
        have hSj := rY.hValid.hSteps j hj
        have hEq := (hSj.2.2.2.2.1 (sv.cT G t) (sv.exh.hCsub (mem_sdiff.mp (sv.cT_spec G htT).1).1)).mp hcz.symm
        exact (mem_sdiff.mp hSj.2.2.2.1).2 (hEq ▸ (mem_sdiff.mp (sv.cT_spec G htT).1).1)
    by_contra hzNotD
    exact sv.exh.hDelNoC z (mem_sdiff.mpr ⟨hzB, hzNotD⟩) (sv.cT G t) (mem_sdiff.mp (sv.cT_spec G htT).1).1 hcz.symm
  have hEq := savedTwoSync_eq G hSync
  have hpin := pinSurviving_deg1_fn_spec G (hB := hB) sv hval hSync hd hH st1 hpNotO hbipO hdegB1 hAllC hOther1 hMovKeep
      htT htO (fun x hx => by rw [← hcEnd]; exact hpUniqX x hx) htSoloX hcNbrsD
  rw [← hEq.1, ← hRY.1, ← hRY.2.2.2.2.1, ← hRY.2.1]
  cases hres : pinSurviving_deg1_fn G s V O A hB sd H rY.c1 rY.pEnd t with
  | some ex => rw [hres] at hpin; exact hpin
  | none =>
    rw [hres] at hpin; dsimp only at hpin ⊢
    have hpt : G.Adj rY.pEnd t := hpin
    obtain ⟨hKsubB, hKclosedB, _, hKdegX1, hKendH, _, _⟩ := oddStop_path_props G sv hd rY hyIso hOdd
    have htK : t ∈ rY.K :=
      (mem_insert.mp (hQclosed rY.pEnd (mem_insert_self _ _) t (mem_insert_of_mem htO) hpt)).resolve_left
        (G.ne_of_adj hpt).symm
    obtain ⟨htB1, htH2, htOther1⟩ := hKendH t htK hpt
    obtain ⟨u, huNbr⟩ := card_eq_one.mp htB1
    have huMem := (mem_nbrsIn G).mp (huNbr.symm ▸ mem_singleton_self u)
    have huK : u ∈ rY.K := hKclosedB t htK u huMem.1 huMem.2
    exact ⟨hpt, htB1, htH2, htOther1, u, huMem.1, huNbr, hKdegX1 u huK,
      fun z hzB huz => hKdegX1 z (hKclosedB u huK z hzB huz)⟩

/-! ### 6. Main `stepSavedTwo` & `solveReplayTwo` (`h ≥ 3` and `h = 2`) -/

/-- Outcome of a single `stepSavedTwo_fn` pass. -/
inductive StepTwoOut (n r : ℕ) : Type where
  | exit (ex : PhaseExit n r)
  | improve (sd' : SavedTwoData n r)

/-- Intermediate outcome of Phase A request collection. -/
inductive CollectOut (n r : ℕ) : Type where
  | exit (ex : PhaseExit n r)
  | improve (sd' : SavedTwoData n r)
  | ok (tbl : List ((Fin r × Fin n) × ReqReportData n r))

/-- Computable Phase A loop: run `runRequest_fn` on every `(H, y)` pair in `ps`. -/
def collectReqs_loop (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) : List (Fin r × Fin n) → CollectOut n r
  | [] => .ok []
  | (H, y) :: rest =>
    match runRequest_fn G s V A hB sd H y with
    | .exit ex => .exit ex
    | .improve sd' => .improve sd'
    | .report rd =>
      match collectReqs_loop s V A hB sd rest with
      | .exit ex => .exit ex
      | .improve sd' => .improve sd'
      | .ok tbl => .ok (((H, y), rd) :: tbl)

lemma collectReqs_loop_spec {V : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {sd : SavedTwoData n r} (sv : SavedTwo G V A s) (hval : sd.Valid G V A s) (hSync : SavedTwoSync G sv sd)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (ps : List (Fin r × Fin n))
    (hps : ∀ p ∈ ps, p.1 ∈ sv.env.Hs ∧ p.2 ∈ sv.D ∧ degIn G (colorClassOn sv.U0 sv.env.c p.1) p.2 = 1) :
    match collectReqs_loop G s V A hB sd ps with
    | .exit ex => ex.Valid G V A s
    | .improve sd' =>
      sd'.Valid G V A s ∧
      replayIndex n sd.m (sd.Y G).card < replayIndex n sd'.m (sd'.Y G).card
    | .ok tbl =>
      (∀ p ∈ ps, ∃ rd, (p, rd) ∈ tbl) ∧
      (∀ e ∈ tbl, e.1 ∈ ps ∧ runRequest_fn G s V A hB sd e.1.1 e.1.2 = .report e.2) := by
  induction ps with
  | nil =>
    exact ⟨(fun _ hp => nomatch hp), (fun _ he => nomatch he)⟩
  | cons p rest ih =>
    rcases p with ⟨H, y⟩
    have hp0 := hps (H, y) List.mem_cons_self
    have hrr := runRequest_fn_spec G (hB := hB) sv hval hSync hd hp0.1 hp0.2.1 hp0.2.2
    unfold collectReqs_loop
    cases hres : runRequest_fn G s V A hB sd H y with
    | exit ex => rw [hres] at hrr; exact hrr
    | improve sd' => rw [hres] at hrr; exact hrr
    | report rd =>
      have hih := ih (fun q hq => hps q (List.mem_cons_of_mem (H, y) hq))
      cases hcl : collectReqs_loop G s V A hB sd rest with
      | exit ex => rw [hcl] at hih; exact hih
      | improve sd' => rw [hcl] at hih; exact hih
      | ok tbl =>
        rw [hcl] at hih; dsimp only at hih ⊢
        refine ⟨fun q hq => ?_, fun e he => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨rd, List.mem_cons_self⟩
          · obtain ⟨rd', hmem'⟩ := hih.1 q hq'
            exact ⟨rd', List.mem_cons_of_mem _ hmem'⟩
        · rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨List.mem_cons_self, hres⟩
          · obtain ⟨h1, h2⟩ := hih.2 e he'
            exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- Generic computable short-circuit scan returning the first exit or improvement. -/
def firstCol {α : Type*} (f : α → CollisionOut n r) : List α → CollisionOut n r
  | [] => .ok
  | a :: rest =>
    match f a with
    | .exit ex => .exit ex
    | .improve sd' => .improve sd'
    | .ok => firstCol f rest

lemma firstCol_spec {α : Type*} {Pex : PhaseExit n r → Prop} {Pimp : SavedTwoData n r → Prop}
    {Pok : α → Prop} {f : α → CollisionOut n r} {xs : List α}
    (h : ∀ a ∈ xs, match f a with | .exit ex => Pex ex | .improve sd' => Pimp sd' | .ok => Pok a) :
    match firstCol f xs with
    | .exit ex => Pex ex
    | .improve sd' => Pimp sd'
    | .ok => ∀ a ∈ xs, Pok a := by
  induction xs with
  | nil => exact fun _ ha => nomatch ha
  | cons a rest ih =>
    unfold firstCol
    have ha := h a List.mem_cons_self
    cases hfa : f a with
    | exit ex => rw [hfa] at ha; exact ha
    | improve sd' => rw [hfa] at ha; exact ha
    | ok =>
      rw [hfa] at ha
      have hih := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      cases hfr : firstCol f rest with
      | exit ex => rw [hfr] at hih; exact hih
      | improve sd' => rw [hfr] at hih; exact hih
      | ok =>
        rw [hfr] at hih
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ha
        · exact hih b hb'

/-- Phase B single-pair check (Lemma 9.10 Parts 2 & 3). -/
def phaseBItem (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (e1 e2 : (Fin r × Fin n) × ReqReportData n r) : CollisionOut n r :=
  if e1.1.1 = e2.1.1 ∧ e1.1.2 ≠ e2.1.2 ∧ e1.2.pEnd = e2.2.pEnd then
    if ¬ G.Adj e1.1.2 e2.1.2 then
      .exit (collision_nonadj_exit_fn G s V A hB sd e1.1.1 e1.1.2 e2.1.2 e1.2 e2.2)
    else if e1.1.2 ∈ sd.Y G ∧ degIn G sd.B e1.1.2 = 1 ∧ degIn G sd.B e2.1.2 = 1 then
      collision_deg1_twoC_fn G s V A hB sd e1.1.1 e1.1.2 e1.2 e2.2
    else .ok
  else .ok

/-- Phase C1 single-pair check (Lemma 9.11 degree-1 pinning). -/
def phaseC1Item (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (e : (Fin r × Fin n) × ReqReportData n r) (t : Fin n) : CollisionOut n r :=
  if e.1.2 ∈ sd.Y G ∧ degIn G sd.B e.1.2 = 0 ∧ e.2.isOdd = true ∧
      degIn G (sd.X0 V) t = 1 ∧ e.2.cEnd = sd.cT G t then
    let O := (sd.B ∪ contIns e.2.steps) \ deps e.1.2 e.2.steps
    match pinSurviving_deg1_fn G s V O A hB sd e.1.1 e.2.c1 e.2.pEnd t with
    | some ex => .exit ex
    | none => .ok
  else .ok

/-- Phase C2 single-pair check (Lemma 9.11 degree-2+ pinning). -/
def phaseC2Item (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (e : (Fin r × Fin n) × ReqReportData n r) (t : Fin n) : CollisionOut n r :=
  if e.1.2 ∈ sd.Y G ∧ degIn G sd.B e.1.2 = 0 ∧ e.2.isOdd = true ∧
      2 ≤ degIn G (sd.X0 V) t ∧ (∀ w ∈ sd.B, G.Adj t w → w ∈ sd.D) ∧
      e.2.cEnd = sd.cT G t then
    let O := (sd.B ∪ contIns e.2.steps) \ deps e.1.2 e.2.steps
    let sched' := applySteps sd.exh.sched e.2.steps
    match pinSurviving_deg2_fn G s V O A hB sd e.1.1 e.2.c1 e.2.pEnd t sched' with
    | some ex => .exit ex
    | none => .ok
  else .ok

/-- Phase C3 single-quadruple check (Lemma 9.11 isolated-edge `tu` trial). -/
def phaseC3Item (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (e1 e2 : (Fin r × Fin n) × ReqReportData n r) (t u : Fin n) :
    CollisionOut n r :=
  if e1.1.1 = e2.1.1 ∧
      e1.1.2 ∈ sd.Y G ∧ degIn G sd.B e1.1.2 = 0 ∧ e1.2.isOdd = true ∧
      degIn G sd.B e2.1.2 = 0 ∧ e2.2.isOdd = true ∧
      t ≠ u ∧ G.Adj t u ∧ degIn G sd.B t = 1 ∧ degIn G sd.B u = 1 ∧
      e1.2.cEnd = sd.cT G t ∧ G.Adj e1.2.pEnd t ∧
      e2.2.cEnd = sd.cT G u ∧ G.Adj e2.2.pEnd u then
    isolated_edge_tu_trial_fn G s V A hB sd e1.1.1 e1.1.2 t e1.2 e2.2
  else .ok

/-- Computable Section 9.10 + Lemma 9.11 single-step solver (`stepSavedTwo_fn`). -/
def stepSavedTwo_fn (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) : StepTwoOut n r :=
  let ps : List (Fin r × Fin n) :=
    (sd.hs.Hs.sort (· ≤ ·)).flatMap fun H =>
      ((sd.D.filter (fun y => degIn G (colorClassOn (sd.U0 V) sd.hs.c H) y = 1)).sort (· ≤ ·)).map
        fun y => (H, y)
  match collectReqs_loop G s V A hB sd ps with
  | .exit ex => .exit ex
  | .improve sd' => .improve sd'
  | .ok tbl =>
    -- Phase B: Same-helper endpoint collision checks (Lemma 9.10 Parts 2 & 3).
    match firstCol (fun e1 => firstCol (phaseBItem G s V A hB sd e1) tbl) tbl with
    | .exit ex => .exit ex
    | .improve sd' => .improve sd'
    | .ok =>
      let tList := (sd.T G).sort (· ≤ ·)
      -- Phase C1: Lemma 9.11 degree-1 pinning (`d_X(t) = 1`).
      match firstCol (fun e => firstCol (phaseC1Item G s V A hB sd e) tList) tbl with
      | .exit ex => .exit ex
      | .improve sd' => .improve sd'
      | .ok =>
        -- Phase C2: Lemma 9.11 degree-2+ pinning (`d_X(t) ≥ 2`, `N_B(t) ⊆ D`).
        match firstCol (fun e => firstCol (phaseC2Item G s V A hB sd e) tList) tbl with
        | .exit ex => .exit ex
        | .improve sd' => .improve sd'
        | .ok =>
          -- Phase C3: Lemma 9.11 isolated-edge `tu` extra surviving-vertex trial.
          match firstCol (fun e1 => firstCol (fun e2 => firstCol (fun t =>
              firstCol (phaseC3Item G s V A hB sd e1 e2 t) tList) tList) tbl) tbl with
          | .exit ex => .exit ex
          | .improve sd' => .improve sd'
          | .ok => .exit (.equal sd.hs.c)

set_option maxHeartbeats 3600000 in
theorem stepSavedTwo_fn_spec {V : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {sd : SavedTwoData n r} (hval : sd.Valid G V A s) (hd : ∀ x ∈ V, degIn G V x ≤ r) :
    match stepSavedTwo_fn G s V A hB sd with
    | .exit ex => ex.Valid G V A s
    | .improve sd' =>
      sd'.Valid G V A s ∧
      replayIndex n sd.m (sd.Y G).card < replayIndex n sd'.m (sd'.Y G).card := by
  obtain ⟨⟨sv, hSync⟩⟩ := sd.toSavedTwo hval
  have hEq := savedTwoSync_eq G hSync
  have ⟨hS, hc, hD, _, hHs, _, _, _, _, _, hSched⟩ := hSync
  have hCastSync : ∀ {H1 H2 : Fin r} {y : Fin n} (he : H1 = H2)
      (r0 : ReqReport G sv H2 y) (rd : ReqReportData n r),
      ReqReportSync G r0 rd → ReqReportSync G (he.symm ▸ r0) rd := by
    intro H1 H2 y he r0 rd h; subst he; exact h
  set ps : List (Fin r × Fin n) :=
    (sd.hs.Hs.sort (· ≤ ·)).flatMap fun H =>
      ((sd.D.filter (fun y => degIn G (colorClassOn (sd.U0 V) sd.hs.c H) y = 1)).sort (· ≤ ·)).map
        fun y => (H, y)
  have hpsMem : ∀ p : Fin r × Fin n, p ∈ ps ↔
      p.1 ∈ sv.env.Hs ∧ p.2 ∈ sv.D ∧ degIn G (colorClassOn sv.U0 sv.env.c p.1) p.2 = 1 := by
    intro ⟨H, y⟩
    simp only [ps, List.mem_flatMap, List.mem_map, mem_sort, mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨H', hH', y', ⟨hyD, hy1⟩, rfl, rfl⟩
      exact ⟨hHs ▸ hH', hEq.2.2.2.2.1 ▸ hyD, by rwa [← hEq.2.1, ← hc] at hy1⟩
    · rintro ⟨hH, hyD, hy1⟩
      exact ⟨H, hHs.symm ▸ hH, y, ⟨hEq.2.2.2.2.1.symm ▸ hyD, by rwa [← hEq.2.1, ← hc]⟩, rfl, rfl⟩
  have hCol := collectReqs_loop_spec G (hB := hB) sv hval hSync hd ps (fun p hp => (hpsMem p).mp hp)
  unfold stepSavedTwo_fn
  dsimp only
  cases hA : collectReqs_loop G s V A hB sd ps with
  | exit ex => rw [hA] at hCol; exact hCol
  | improve sd' => rw [hA] at hCol; exact hCol
  | ok tbl =>
    rw [hA] at hCol; dsimp only at hCol ⊢
    obtain ⟨hTblCov, hTblSound⟩ := hCol
    -- Helper: extract a synchronized `ReqReport` for ANY entry `e ∈ tbl`!
    have hEntryRep : ∀ e ∈ tbl,
        e.1.1 ∈ sv.env.Hs ∧ e.1.2 ∈ sv.D ∧ degIn G (colorClassOn sv.U0 sv.env.c e.1.1) e.1.2 = 1 ∧
        Nonempty { rp : ReqReport G sv e.1.1 e.1.2 // ReqReportSync G rp e.2 } := by
      intro e he
      obtain ⟨hMem, hRun⟩ := hTblSound e he
      obtain ⟨hH, hyD, hy1⟩ := (hpsMem e.1).mp hMem
      have hsp := runRequest_fn_spec G (hB := hB) sv hval hSync hd hH hyD hy1
      rw [hRun] at hsp
      exact ⟨hH, hyD, hy1, hsp⟩
    -- Phase B check spec!
    have hBspec := firstCol_spec (Pex := fun ex => ex.Valid G V A s)
      (Pimp := fun sd' => sd'.Valid G V A s ∧ replayIndex n sd.m (sd.Y G).card < replayIndex n sd'.m (sd'.Y G).card)
      (Pok := fun e1 => ∀ e2 ∈ tbl,
        e1.1.1 = e2.1.1 → e1.1.2 ≠ e2.1.2 → e1.2.pEnd = e2.2.pEnd →
        G.Adj e1.1.2 e2.1.2 ∧
        (e1.1.2 ∈ sv.Y → degIn G sv.B e1.1.2 = 1 → degIn G sv.B e2.1.2 = 1 → 2 ≤ degIn G sv.C e1.2.pEnd))
      (f := fun e1 => firstCol (phaseBItem G s V A hB sd e1) tbl) (xs := tbl)
      (fun e1 he1 => firstCol_spec (f := phaseBItem G s V A hB sd e1) (xs := tbl) (fun e2 he2 => by
        unfold phaseBItem
        by_cases hcond : e1.1.1 = e2.1.1 ∧ e1.1.2 ≠ e2.1.2 ∧ e1.2.pEnd = e2.2.pEnd
        · rw [ite_eq_left hcond]
          obtain ⟨hH1, _, _, ⟨⟨r1, hR1⟩⟩⟩ := hEntryRep e1 he1
          obtain ⟨_, _, _, ⟨⟨r2, hR2⟩⟩⟩ := hEntryRep e2 he2
          obtain ⟨hHeq, hyNe, hpEq⟩ := hcond
          let hr2' : ReqReport G sv e1.1.1 e2.1.2 := hHeq.symm ▸ r2
          have hR2' : ReqReportSync G hr2' e2.2 := hCastSync hHeq r2 e2.2 hR2
          have hpEqR : r1.pEnd = hr2'.pEnd := by rw [hR1.2.1, hR2'.2.1, hpEq]
          by_cases hna : ¬ G.Adj e1.1.2 e2.1.2
          · rw [ite_eq_left hna]; dsimp only
            exact collision_nonadj_exit_fn_spec G (hB := hB) sv hval hSync hd r1 hr2' hR1 hR2' hyNe hna hpEqR
          · rw [ite_eq_right hna]
            have hadj : G.Adj e1.1.2 e2.1.2 := not_not.mp hna
            by_cases hd1 : e1.1.2 ∈ sd.Y G ∧ degIn G sd.B e1.1.2 = 1 ∧ degIn G sd.B e2.1.2 = 1
            · rw [ite_eq_left hd1]
              have hcd := collision_deg1_twoC_fn_spec G (hB := hB) sv hval hSync hd r1 hr2' hR1 hR2'
                (hEq.2.2.2.2.2.2.2.1.symm ▸ hd1.1) hyNe hadj (hEq.1.symm ▸ hd1.2.1) (hEq.1.symm ▸ hd1.2.2) hpEqR
              cases hres : collision_deg1_twoC_fn G s V A hB sd e1.1.1 e1.1.2 e1.2 e2.2 with
              | exit ex => rw [hres] at hcd; exact hcd
              | improve sd' => rw [hres] at hcd; exact hcd
              | ok =>
                rw [hres] at hcd; dsimp only at hcd ⊢
                exact fun _ _ _ => ⟨hadj, fun _ _ _ => hR1.2.1 ▸ hcd⟩
            · rw [ite_eq_right hd1]; dsimp only
              refine fun _ _ _ => ⟨hadj, fun h1 h2 h3 => (hd1 ⟨hEq.2.2.2.2.2.2.2.1 ▸ h1, hEq.1 ▸ h2, hEq.1 ▸ h3⟩).elim⟩
        · rw [ite_eq_right hcond]; dsimp only
          exact fun h1 h2 h3 => (hcond ⟨h1, h2, h3⟩).elim))
    cases hBres : firstCol (fun e1 => firstCol (phaseBItem G s V A hB sd e1) tbl) tbl with
    | exit ex => rw [hBres] at hBspec; exact hBspec
    | improve sd' => rw [hBres] at hBspec; exact hBspec
    | ok =>
      rw [hBres] at hBspec; dsimp only at hBspec ⊢
      set tList := (sd.T G).sort (· ≤ ·)
      have htListMem : ∀ t, t ∈ tList ↔ t ∈ sv.T := fun t => by simp [tList, hEq.2.2.2.2.2.2.2.2.1]
      -- Phase C1 check spec!
      have hC1spec := firstCol_spec (Pex := fun ex => ex.Valid G V A s)
        (Pimp := fun sd' => sd'.Valid G V A s ∧ replayIndex n sd.m (sd.Y G).card < replayIndex n sd'.m (sd'.Y G).card)
        (Pok := fun e => ∀ t ∈ tList,
          e.1.2 ∈ sv.Y → degIn G sv.B e.1.2 = 0 → e.2.isOdd = true →
          degIn G sv.X0 t = 1 → e.2.cEnd = sv.cT G t →
          pinSurviving_deg1_fn G s V ((sd.B ∪ contIns e.2.steps) \ deps e.1.2 e.2.steps) A hB sd e.1.1 e.2.c1 e.2.pEnd t = none)
        (f := fun e => firstCol (phaseC1Item G s V A hB sd e) tList) (xs := tbl)
        (fun e he => firstCol_spec (f := phaseC1Item G s V A hB sd e) (xs := tList) (fun t ht => by
          unfold phaseC1Item
          by_cases hcond : e.1.2 ∈ sd.Y G ∧ degIn G sd.B e.1.2 = 0 ∧ e.2.isOdd = true ∧
              degIn G (sd.X0 V) t = 1 ∧ e.2.cEnd = sd.cT G t
          · rw [ite_eq_left hcond]; dsimp only
            obtain ⟨_, _, _, ⟨⟨rY, hRY⟩⟩⟩ := hEntryRep e he
            have hpin := twoHelpers_deg1_end_fn_spec G (hB := hB) sv hval hSync hd rY hRY
              (hEq.2.2.2.2.2.2.2.1.symm ▸ hcond.1) (hEq.1.symm ▸ hcond.2.1)
              (hRY.2.2.1.trans hcond.2.2.1) ((htListMem t).mp ht)
              (hEq.2.2.1.symm ▸ hcond.2.2.2.1) (hRY.2.2.2.2.2.trans (hcond.2.2.2.2.trans (congrFun hEq.2.2.2.2.2.2.2.2.2.symm t)))
            cases hres : pinSurviving_deg1_fn G s V ((sd.B ∪ contIns e.2.steps) \ deps e.1.2 e.2.steps) A hB sd e.1.1 e.2.c1 e.2.pEnd t with
            | some ex => rw [hres] at hpin; exact hpin
            | none => exact fun _ _ _ _ _ => rfl
          · rw [ite_eq_right hcond]; dsimp only
            exact fun h1 h2 h3 h4 h5 =>
              (hcond ⟨hEq.2.2.2.2.2.2.2.1 ▸ h1, hEq.1 ▸ h2, h3, hEq.2.2.1 ▸ h4, h5.trans (congrFun hEq.2.2.2.2.2.2.2.2.2 t)⟩).elim))
      cases hC1res : firstCol (fun e => firstCol (phaseC1Item G s V A hB sd e) tList) tbl with
      | exit ex => rw [hC1res] at hC1spec; exact hC1spec
      | improve sd' => rw [hC1res] at hC1spec; exact hC1spec
      | ok =>
        rw [hC1res] at hC1spec; dsimp only at hC1spec ⊢
        -- Phase C2 check spec!
        have hC2spec := firstCol_spec (Pex := fun ex => ex.Valid G V A s)
          (Pimp := fun sd' => sd'.Valid G V A s ∧ replayIndex n sd.m (sd.Y G).card < replayIndex n sd'.m (sd'.Y G).card)
          (Pok := fun e => ∀ t ∈ tList,
            e.1.2 ∈ sv.Y → degIn G sv.B e.1.2 = 0 → e.2.isOdd = true →
            2 ≤ degIn G sv.X0 t → (∀ w ∈ sv.B, G.Adj t w → w ∈ sv.D) → e.2.cEnd = sv.cT G t →
            pinSurviving_deg2_fn G s V ((sd.B ∪ contIns e.2.steps) \ deps e.1.2 e.2.steps) A hB sd e.1.1 e.2.c1 e.2.pEnd t
              (applySteps sd.exh.sched e.2.steps) = none)
          (f := fun e => firstCol (phaseC2Item G s V A hB sd e) tList) (xs := tbl)
          (fun e he => firstCol_spec (f := phaseC2Item G s V A hB sd e) (xs := tList) (fun t ht => by
            unfold phaseC2Item
            by_cases hcond : e.1.2 ∈ sd.Y G ∧ degIn G sd.B e.1.2 = 0 ∧ e.2.isOdd = true ∧
                2 ≤ degIn G (sd.X0 V) t ∧ (∀ w ∈ sd.B, G.Adj t w → w ∈ sd.D) ∧ e.2.cEnd = sd.cT G t
            · rw [ite_eq_left hcond]; dsimp only
              obtain ⟨hH, _, _, ⟨⟨rY, hRY⟩⟩⟩ := hEntryRep e he
              have hpin := twoHelpers_deg2_step_fn_spec G (hB := hB) sv hval hSync hd hH rY hRY
                (hEq.2.2.2.2.2.2.2.1.symm ▸ hcond.1) (hEq.1.symm ▸ hcond.2.1)
                (hRY.2.2.1.trans hcond.2.2.1) ((htListMem t).mp ht)
                (hEq.2.2.1.symm ▸ hcond.2.2.2.1)
                (fun w hw htw => hEq.2.2.2.2.1.symm ▸ hcond.2.2.2.2.1 w (hEq.1 ▸ hw) htw)
                (hRY.2.2.2.2.2.trans (hcond.2.2.2.2.2.trans (congrFun hEq.2.2.2.2.2.2.2.2.2.symm t)))
              cases hres : pinSurviving_deg2_fn G s V ((sd.B ∪ contIns e.2.steps) \ deps e.1.2 e.2.steps) A hB sd e.1.1 e.2.c1 e.2.pEnd t
                  (applySteps sd.exh.sched e.2.steps) with
              | some ex => rw [hres] at hpin; exact hpin
              | none => exact fun _ _ _ _ _ _ => rfl
            · rw [ite_eq_right hcond]; dsimp only
              exact fun h1 h2 h3 h4 h5 h6 =>
                (hcond ⟨hEq.2.2.2.2.2.2.2.1 ▸ h1, hEq.1 ▸ h2, h3, hEq.2.2.1 ▸ h4,
                  fun w hw htw => hEq.2.2.2.2.1 ▸ h5 w (hEq.1.symm ▸ hw) htw,
                  h6.trans (congrFun hEq.2.2.2.2.2.2.2.2.2 t)⟩).elim))
        cases hC2res : firstCol (fun e => firstCol (phaseC2Item G s V A hB sd e) tList) tbl with
        | exit ex => rw [hC2res] at hC2spec; exact hC2spec
        | improve sd' => rw [hC2res] at hC2spec; exact hC2spec
        | ok =>
          rw [hC2res] at hC2spec; dsimp only at hC2spec ⊢
          -- Phase C3 check spec!
          have hC3spec := firstCol_spec (Pex := fun ex => ex.Valid G V A s)
            (Pimp := fun sd' => sd'.Valid G V A s ∧ replayIndex n sd.m (sd.Y G).card < replayIndex n sd'.m (sd'.Y G).card)
            (Pok := fun e1 => ∀ e2 ∈ tbl, ∀ t ∈ tList, ∀ u ∈ tList,
              e1.1.1 = e2.1.1 →
              e1.1.2 ∈ sv.Y → degIn G sv.B e1.1.2 = 0 → e1.2.isOdd = true →
              degIn G sv.B e2.1.2 = 0 → e2.2.isOdd = true →
              t ≠ u → G.Adj t u → degIn G sv.B t = 1 → degIn G sv.B u = 1 →
              e1.2.cEnd = sv.cT G t → G.Adj e1.2.pEnd t →
              e2.2.cEnd = sv.cT G u → G.Adj e2.2.pEnd u → False)
            (f := fun e1 => firstCol (fun e2 => firstCol (fun t => firstCol (phaseC3Item G s V A hB sd e1 e2 t) tList) tList) tbl) (xs := tbl)
            (fun e1 he1 => firstCol_spec (f := fun e2 => firstCol (fun t => firstCol (phaseC3Item G s V A hB sd e1 e2 t) tList) tList) (xs := tbl) (fun e2 he2 =>
              firstCol_spec (f := fun t => firstCol (phaseC3Item G s V A hB sd e1 e2 t) tList) (xs := tList) (fun t ht =>
                firstCol_spec (f := phaseC3Item G s V A hB sd e1 e2 t) (xs := tList) (fun u hu => by
                  unfold phaseC3Item
                  by_cases hcond : e1.1.1 = e2.1.1 ∧
                      e1.1.2 ∈ sd.Y G ∧ degIn G sd.B e1.1.2 = 0 ∧ e1.2.isOdd = true ∧
                      degIn G sd.B e2.1.2 = 0 ∧ e2.2.isOdd = true ∧
                      t ≠ u ∧ G.Adj t u ∧ degIn G sd.B t = 1 ∧ degIn G sd.B u = 1 ∧
                      e1.2.cEnd = sd.cT G t ∧ G.Adj e1.2.pEnd t ∧
                      e2.2.cEnd = sd.cT G u ∧ G.Adj e2.2.pEnd u
                  · rw [ite_eq_left hcond]
                    obtain ⟨_, _, _, ⟨⟨r1, hR1⟩⟩⟩ := hEntryRep e1 he1
                    obtain ⟨_, _, _, ⟨⟨r2, hR2⟩⟩⟩ := hEntryRep e2 he2
                    let hr2' : ReqReport G sv e1.1.1 e2.1.2 := hcond.1.symm ▸ r2
                    have hR2' : ReqReportSync G hr2' e2.2 := hCastSync hcond.1 r2 e2.2 hR2
                    have hiso := isolated_edge_tu_trial_fn_spec G (hB := hB) sv hval hSync hd r1 hr2' hR1 hR2'
                      (hEq.2.2.2.2.2.2.2.1.symm ▸ hcond.2.1) (hEq.1.symm ▸ hcond.2.2.1)
                      (hR1.2.2.1.trans hcond.2.2.2.1) (hEq.1.symm ▸ hcond.2.2.2.2.1)
                      (hR2'.2.2.1.trans hcond.2.2.2.2.2.1) ((htListMem t).mp ht) ((htListMem u).mp hu)
                      hcond.2.2.2.2.2.2.1 hcond.2.2.2.2.2.2.2.1
                      (hEq.1.symm ▸ hcond.2.2.2.2.2.2.2.2.1) (hEq.1.symm ▸ hcond.2.2.2.2.2.2.2.2.2.1)
                      (hR1.2.2.2.2.2.trans (hcond.2.2.2.2.2.2.2.2.2.2.1.trans (congrFun hEq.2.2.2.2.2.2.2.2.2.symm t)))
                      (hR1.2.1.symm ▸ hcond.2.2.2.2.2.2.2.2.2.2.2.1)
                      (hR2'.2.2.2.2.2.trans (hcond.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (congrFun hEq.2.2.2.2.2.2.2.2.2.symm u)))
                      (hR2'.2.1.symm ▸ hcond.2.2.2.2.2.2.2.2.2.2.2.2.2)
                    cases hres : isolated_edge_tu_trial_fn G s V A hB sd e1.1.1 e1.1.2 t e1.2 e2.2 with
                    | exit ex => rw [hres] at hiso; exact hiso
                    | improve sd' => rw [hres] at hiso; exact hiso
                    | ok => rw [hres] at hiso; exact hiso.elim
                  · rw [ite_eq_right hcond]; dsimp only
                    exact fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
                      hcond ⟨h1, hEq.2.2.2.2.2.2.2.1 ▸ h2, hEq.1 ▸ h3, h4, hEq.1 ▸ h5, h6, h7, h8, hEq.1 ▸ h9, hEq.1 ▸ h10,
                        h11.trans (congrFun hEq.2.2.2.2.2.2.2.2.2 t), h12,
                        h13.trans (congrFun hEq.2.2.2.2.2.2.2.2.2 u), h14⟩))))
          cases hC3res : firstCol (fun e1 => firstCol (fun e2 => firstCol (fun t => firstCol (phaseC3Item G s V A hB sd e1 e2 t) tList) tList) tbl) tbl with
          | exit ex => rw [hC3res] at hC3spec; exact hC3spec
          | improve sd' => rw [hC3res] at hC3spec; exact hC3spec
          | ok =>
            rw [hC3res] at hC3spec; dsimp only at hC3spec ⊢
            exfalso
            -- All checks passed without exiting or improving — derive `False` by Section 9.10 + Lemma 9.11!
            classical
            let reqDom (H : Fin r) : Finset (Fin n) :=
              sv.D.filter (fun y => degIn G (colorClassOn sv.U0 sv.env.c H) y = 1)
            have hRdEx : ∀ (H : Fin r) (hH : H ∈ sv.env.Hs) (y : Fin n) (hy : y ∈ reqDom H),
                ∃ rd, ((H, y), rd) ∈ tbl ∧ Nonempty { rp : ReqReport G sv H y // ReqReportSync G rp rd } := by
              intro H hH y hy
              obtain ⟨rd, hmem⟩ := hTblCov (H, y) ((hpsMem (H, y)).mpr ⟨hH, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩)
              exact ⟨rd, hmem, (hEntryRep ((H, y), rd) hmem).2.2.2⟩
            let rdOf (H : Fin r) (hH : H ∈ sv.env.Hs) (y : Fin n) (hy : y ∈ reqDom H) : ReqReportData n r :=
              (hRdEx H hH y hy).choose
            have hrdMem : ∀ H hH y hy, ((H, y), rdOf H hH y hy) ∈ tbl :=
              fun H hH y hy => (hRdEx H hH y hy).choose_spec.1
            let rep (H : Fin r) (hH : H ∈ sv.env.Hs) (y : Fin n) (hy : y ∈ reqDom H) : ReqReport G sv H y :=
              (Classical.choice (hRdEx H hH y hy).choose_spec.2).1
            have hrepSync : ∀ H hH y hy, ReqReportSync G (rep H hH y hy) (rdOf H hH y hy) :=
              fun H hH y hy => (Classical.choice (hRdEx H hH y hy).choose_spec.2).2
            let pEndOf (H : Fin r) (y : Fin n) : Fin n :=
              if h : H ∈ sv.env.Hs ∧ y ∈ reqDom H then (rep H h.1 y h.2).pEnd else y
            let rootsAt (H : Fin r) (p : Fin n) : Finset (Fin n) :=
              (reqDom H).filter (fun y => pEndOf H y = p)
            have hShareAdj : ∀ H ∈ sv.env.Hs, ∀ y1 ∈ reqDom H, ∀ y2 ∈ reqDom H,
                y1 ≠ y2 → pEndOf H y1 = pEndOf H y2 → G.Adj y1 y2 := by
              intro H hH y1 hy1 y2 hy2 hne hEqP
              simp only [pEndOf, dite_eq_left (And.intro hH hy1), dite_eq_left (And.intro hH hy2)] at hEqP
              have hpRd : (rdOf H hH y1 hy1).pEnd = (rdOf H hH y2 hy2).pEnd :=
                (hrepSync H hH y1 hy1).2.1.symm.trans (hEqP.trans (hrepSync H hH y2 hy2).2.1)
              exact (hBspec _ (hrdMem H hH y1 hy1) _ (hrdMem H hH y2 hy2) rfl hne hpRd).1
            have hRootsLe2 : ∀ H ∈ sv.env.Hs, ∀ p, (rootsAt H p).card ≤ 2 := by
              intro H hH p
              exact bipartite_no_triangle G (sv.env.hStruct.1 rfl)
                (fun y hy => sv.exh.hDsub (mem_filter.mp (mem_filter.mp hy).1).1)
                (fun y1 hy1 y2 hy2 hne =>
                  hShareAdj H hH y1 (mem_filter.mp hy1).1 y2 (mem_filter.mp hy2).1 hne
                    ((mem_filter.mp hy1).2.trans (mem_filter.mp hy2).2.symm))
            have hShareYDeg1 : ∀ H ∈ sv.env.Hs, ∀ y ∈ reqDom H, ∀ t ∈ reqDom H,
                y ∈ sv.Y → y ≠ t → pEndOf H y = pEndOf H t → degIn G sv.B t = 1 →
                2 ≤ degIn G sv.C (pEndOf H y) := by
              intro H hH y hy t ht hyY hne hEqP htB1
              have hytAdj := hShareAdj H hH y hy t ht hne hEqP
              have hyB1 : degIn G sv.B y = 1 := by
                have hBud := budgettwo G sv hd (sv.exh.hDsub (mem_filter.mp hy).1)
                have h2X : 2 ≤ degIn G sv.X0 y :=
                  (mem_filter.mp hyY).2.trans (degIn_mono G sv.exh.hCsub y)
                have hpos : 1 ≤ degIn G sv.B y := card_pos.mpr ⟨t, (mem_nbrsIn G).mpr ⟨sv.exh.hDsub (mem_filter.mp ht).1, hytAdj⟩⟩
                omega
              simp only [pEndOf, dite_eq_left (And.intro hH hy), dite_eq_left (And.intro hH ht)] at hEqP ⊢
              have hpRd : (rdOf H hH y hy).pEnd = (rdOf H hH t ht).pEnd :=
                (hrepSync H hH y hy).2.1.symm.trans (hEqP.trans (hrepSync H hH t ht).2.1)
              have h2C := (hBspec _ (hrdMem H hH y hy) _ (hrdMem H hH t ht) rfl hne hpRd).2 hyY hyB1 htB1
              rwa [← (hrepSync H hH y hy).2.1] at h2C
            -- 3. Half-unit allocation `alloc2 H y`!
            let alloc2 (H : Fin r) (y : Fin n) : ℕ :=
              if h : H ∈ sv.env.Hs ∧ y ∈ reqDom H then
                let p := pEndOf H y
                let S := rootsAt H p
                if S.card = 1 then 2 * degIn G sv.C p
                else if y ∈ sv.Y then 2
                else if ∃ y' ∈ S.erase y, y' ∈ sv.Y then (if degIn G sv.B y = 1 then 2 else 0)
                else 1
              else 0
            let totalAlloc2 (y : Fin n) : ℕ := ∑ H ∈ sv.env.Hs, alloc2 H y
            let credit (t : Fin n) : ℕ := totalAlloc2 t
            set h := sv.env.Hs.card
            -- 4. Per-endpoint allocation bound: `∑ y ∈ rootsAt H p, alloc2 H y ≤ 2 * deg_C(p)`!
            have hEndSumLe : ∀ H ∈ sv.env.Hs, ∀ p,
                ∑ y ∈ rootsAt H p, alloc2 H y ≤ 2 * degIn G sv.C p := by
              intro H hH p
              set S := rootsAt H p
              have hLe2 : S.card ≤ 2 := hRootsLe2 H hH p
              change ∑ y ∈ S, alloc2 H y ≤ 2 * degIn G sv.C p
              rcases Nat.le_iff_lt_or_eq.mp hLe2 with hLt2 | hEq2
              · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hLt2) with hLt1 | hEq1
                · have h0 : S = ∅ := card_eq_zero.mp (by omega); simp [h0]
                · obtain ⟨y, hS⟩ := card_eq_one.mp hEq1
                  have hyS : y ∈ S := by rw [hS]; exact mem_singleton_self y
                  have hyDom : y ∈ reqDom H := (mem_filter.mp hyS).1
                  have hpEq : pEndOf H y = p := (mem_filter.mp hyS).2
                  rw [hS, sum_singleton]
                  simp only [alloc2, dite_eq_left (And.intro hH hyDom), hpEq, show rootsAt H p = S from rfl, hEq1, ite_true]
                  exact le_rfl
              · obtain ⟨y1, y2, hne12, hS⟩ := card_eq_two.mp hEq2
                have hy1S : y1 ∈ S := by rw [hS]; exact mem_insert_self _ _
                have hy2S : y2 ∈ S := by rw [hS]; exact mem_insert_of_mem (mem_singleton_self _)
                have hy1Dom : y1 ∈ reqDom H := (mem_filter.mp hy1S).1
                have hy2Dom : y2 ∈ reqDom H := (mem_filter.mp hy2S).1
                have hp1 : pEndOf H y1 = p := (mem_filter.mp hy1S).2
                have hp2 : pEndOf H y2 = p := (mem_filter.mp hy2S).2
                have hpHit1 : 1 ≤ degIn G sv.C p := by
                  have := (rep H hH y1 hy1Dom).hpEndHitC
                  rwa [show (rep H hH y1 hy1Dom).pEnd = p by simpa [pEndOf, dite_eq_left (And.intro hH hy1Dom)] using hp1] at this
                have hEr1 : S.erase y1 = {y2} := by
                  rw [hS]; ext z; simp only [mem_erase, mem_insert, mem_singleton]
                  exact ⟨fun ⟨hz1, h⟩ => h.resolve_left hz1, fun h => ⟨h ▸ hne12.symm, Or.inr h⟩⟩
                have hEr2 : S.erase y2 = {y1} := by
                  rw [hS]; ext z; simp only [mem_erase, mem_insert, mem_singleton]
                  exact ⟨fun ⟨hz2, h⟩ => h.resolve_right hz2, fun h => ⟨h ▸ hne12, Or.inl h⟩⟩
                rw [hS, sum_pair hne12]
                simp only [alloc2, dite_eq_left (And.intro hH hy1Dom), dite_eq_left (And.intro hH hy2Dom), hp1, hp2,
                  show rootsAt H p = S from rfl, hEq2, (show ¬ (2 = 1) by omega), ite_false, hEr1, hEr2,
                  mem_singleton, exists_eq_left]
                by_cases h1Y : y1 ∈ sv.Y <;> by_cases h2Y : y2 ∈ sv.Y
                · simp only [h1Y, h2Y, ite_true]
                  have hy2B1 : degIn G sv.B y2 = 1 := by
                    have hBud := budgettwo G sv hd (sv.exh.hDsub (mem_filter.mp hy2Dom).1)
                    have h2X : 2 ≤ degIn G sv.X0 y2 := (mem_filter.mp h2Y).2.trans (degIn_mono G sv.exh.hCsub y2)
                    have hpos : 1 ≤ degIn G sv.B y2 := card_pos.mpr ⟨y1, (mem_nbrsIn G).mpr ⟨sv.exh.hDsub (mem_filter.mp hy1Dom).1,
                      (hShareAdj H hH y1 hy1Dom y2 hy2Dom hne12 (hp1.trans hp2.symm)).symm⟩⟩
                    omega
                  have h2C := hShareYDeg1 H hH y1 hy1Dom y2 hy2Dom h1Y hne12 (hp1.trans hp2.symm) hy2B1
                  rw [hp1] at h2C; omega
                · simp only [h1Y, h2Y, ite_true, ite_false]
                  by_cases h2B1 : degIn G sv.B y2 = 1
                  · simp only [h2B1, ite_true]
                    have h2C := hShareYDeg1 H hH y1 hy1Dom y2 hy2Dom h1Y hne12 (hp1.trans hp2.symm) h2B1
                    rw [hp1] at h2C; omega
                  · simp only [h2B1, ite_false]; omega
                · simp only [h1Y, h2Y, ite_true, ite_false]
                  by_cases h1B1 : degIn G sv.B y1 = 1
                  · simp only [h1B1, ite_true]
                    have h2C := hShareYDeg1 H hH y2 hy2Dom y1 hy1Dom h2Y hne12.symm (hp2.trans hp1.symm) h1B1
                    rw [hp2] at h2C; omega
                  · simp only [h1B1, ite_false]; omega
                · simp only [h1Y, h2Y, ite_false]; omega
            -- 5. Sum over all `H ∈ sv.env.Hs` and `y ∈ sv.D`: `∑ y ∈ sv.D, totalAlloc2 y ≤ 2 * crossEdges G sv.UH sv.C`!
            have hTotalSumLe : ∑ y ∈ sv.D, totalAlloc2 y ≤ 2 * crossEdges G sv.UH sv.C := by
              have hSwap : ∑ y ∈ sv.D, totalAlloc2 y = ∑ H ∈ sv.env.Hs, ∑ y ∈ sv.D, alloc2 H y := sum_comm
              rw [hSwap]
              have hPerH : ∀ H ∈ sv.env.Hs, ∑ y ∈ sv.D, alloc2 H y ≤
                  2 * crossEdges G (usableClass sv.U0 sv.env.c sv.env.omitW H) sv.C := by
                intro H hH
                have hZeroOff : ∑ y ∈ sv.D, alloc2 H y = ∑ y ∈ reqDom H, alloc2 H y := by
                  symm; apply sum_subset (filter_subset _ _)
                  intro y _ hyNot; simp only [alloc2]; exact dite_eq_right (fun h => hyNot h.2)
                rw [hZeroOff]
                have hImgSub : (reqDom H).image (pEndOf H) ⊆ usableClass sv.U0 sv.env.c sv.env.omitW H := by
                  intro p hp; obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
                  simp only [pEndOf, dite_eq_left (And.intro hH hy)]
                  exact (rep H hH y hy).hpEndUsable
                rw [← sum_fiberwise_of_maps_to (g := pEndOf H) (t := usableClass sv.U0 sv.env.c sv.env.omitW H)
                  (fun y hy => hImgSub (mem_image_of_mem _ hy))]
                calc ∑ p ∈ usableClass sv.U0 sv.env.c sv.env.omitW H, ∑ y ∈ rootsAt H p, alloc2 H y
                    ≤ ∑ p ∈ usableClass sv.U0 sv.env.c sv.env.omitW H, 2 * degIn G sv.C p :=
                      sum_le_sum fun p _ => hEndSumLe H hH p
                  _ = 2 * crossEdges G (usableClass sv.U0 sv.env.c sv.env.omitW H) sv.C := by
                      rw [← mul_sum]; rfl
              calc ∑ H ∈ sv.env.Hs, ∑ y ∈ sv.D, alloc2 H y
                  ≤ ∑ H ∈ sv.env.Hs, 2 * crossEdges G (usableClass sv.U0 sv.env.c sv.env.omitW H) sv.C :=
                    sum_le_sum hPerH
                _ = 2 * ∑ H ∈ sv.env.Hs, crossEdges G (usableClass sv.U0 sv.env.c sv.env.omitW H) sv.C := by
                    rw [← mul_sum]
                _ = 2 * crossEdges G sv.UH sv.C := by
                    congr 1; unfold crossEdges SavedTwo.UH
                    exact (sum_biUnion (usableClass_pairwiseDisjoint G sv)).symm
            -- 6. Characterize `R := sv.Y.filter (fun y => totalAlloc2 y < 2 * h)`!
            let repIsOdd (H : Fin r) (y : Fin n) : Bool :=
              if h : H ∈ sv.env.Hs ∧ y ∈ reqDom H then (rep H h.1 y h.2).isOdd else false
            let R := sv.Y.filter (fun y => totalAlloc2 y < 2 * h)
            have hAlloc2Yge2 : ∀ H ∈ sv.env.Hs, ∀ y ∈ reqDom H, y ∈ sv.Y → 2 ≤ alloc2 H y := by
              intro H hH y hy hyY
              simp only [alloc2, dite_eq_left (And.intro hH hy)]
              by_cases h1 : (rootsAt H (pEndOf H y)).card = 1
              · simp only [h1, ite_true]
                have := (rep H hH y hy).hpEndHitC
                simp only [pEndOf, dite_eq_left (And.intro hH hy)]; omega
              · simp [h1, hyY]
            have hRprops : ∀ y ∈ R,
                degIn G sv.B y = 0 ∧
                degIn G sv.X0 y = 2 ∧
                (∃ Hbad ∈ sv.env.Hs, degIn G (colorClassOn sv.U0 sv.env.c Hbad) y = 2 ∧
                  ∀ H ∈ sv.env.Hs.erase Hbad,
                    y ∈ reqDom H ∧
                    (rootsAt H (pEndOf H y)).card = 1 ∧
                    repIsOdd H y = true ∧
                    degIn G sv.C (pEndOf H y) = 1) ∧
                totalAlloc2 y = 2 * (h - 1) := by
              -- Prove cleanly with `Hbad`!
              intro y hyR
              have hyY : y ∈ sv.Y := (mem_filter.mp hyR).1
              have hyLt : totalAlloc2 y < 2 * h := (mem_filter.mp hyR).2
              have hyD : y ∈ sv.D := (mem_filter.mp hyY).1
              have hyB : y ∈ sv.B := sv.exh.hDsub hyD
              have hBud := budgettwo G sv hd hyB
              have h2X : 2 ≤ degIn G sv.X0 y := (mem_filter.mp hyY).2.trans (degIn_mono G sv.exh.hCsub y)
              have hHitHs : ∀ H ∈ sv.env.Hs, 1 ≤ degIn G (colorClassOn sv.U0 sv.env.c H) y := fun H hH => by
                obtain ⟨w, hw, hyw⟩ := sv.env.st.contacts y hyB H (mem_of_mem_erase (sv.env.hHs hH))
                exact card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hw, hyw⟩⟩
              -- If `∑ H ∈ Hs, (deg_H(y) - 1) = 0`, then `y ∈ reqDom H` for ALL `H ∈ Hs`, so `totalAlloc2 y ≥ 2 * h`, contradiction!
              have hExBad : ∃ Hbad ∈ sv.env.Hs, 2 ≤ degIn G (colorClassOn sv.U0 sv.env.c Hbad) y := by
                by_contra hNone; push Not at hNone
                have hGe : 2 * h ≤ totalAlloc2 y := by
                  calc 2 * h = ∑ _H ∈ sv.env.Hs, 2 := by simp [h, Nat.mul_comm]
                    _ ≤ ∑ H ∈ sv.env.Hs, alloc2 H y := sum_le_sum fun H hH =>
                        hAlloc2Yge2 H hH y (mem_filter.mpr ⟨hyD, by have := hHitHs H hH; have := hNone H hH; omega⟩) hyY
                omega
              obtain ⟨Hbad, hHbad, hDegBad⟩ := hExBad
              have hSumSplit := add_sum_erase sv.env.Hs
                (fun H => degIn G (colorClassOn sv.U0 sv.env.c H) y - 1) hHbad
              have hyIso : degIn G sv.B y = 0 := by omega
              have hyX2 : degIn G sv.X0 y = 2 := by omega
              have hDegBadEq2 : degIn G (colorClassOn sv.U0 sv.env.c Hbad) y = 2 := by omega
              have hOtherDom : ∀ H ∈ sv.env.Hs.erase Hbad, y ∈ reqDom H := fun H hH => by
                have hLe := single_le_sum (f := fun H' => degIn G (colorClassOn sv.U0 sv.env.c H') y - 1) (fun _ _ => Nat.zero_le _) hH
                have hGe1 := hHitHs H (mem_of_mem_erase hH)
                exact mem_filter.mpr ⟨hyD, by omega⟩
              have hUnsh : ∀ H (hH : H ∈ sv.env.Hs.erase Hbad), (rootsAt H (pEndOf H y)).card = 1 := fun H hH => by
                have hMem : y ∈ rootsAt H (pEndOf H y) := mem_filter.mpr ⟨hOtherDom H hH, rfl⟩
                have hSub : rootsAt H (pEndOf H y) ⊆ {y} := fun z hz => by
                  by_contra hne
                  have hadj := hShareAdj H (mem_of_mem_erase hH) z (mem_filter.mp hz).1 y (hOtherDom H hH)
                    (mem_singleton.not.mp hne) (mem_filter.mp hz).2
                  have hpos : 1 ≤ degIn G sv.B y := card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨sv.exh.hDsub (mem_filter.mp (mem_filter.mp hz).1).1, hadj.symm⟩⟩
                  omega
                exact card_eq_one.mpr ⟨y, eq_of_subset_of_card_le hSub (by simpa using card_pos.mpr ⟨y, hMem⟩)⟩
              have hAllocBad0 : alloc2 Hbad y = 0 := by
                simp only [alloc2]
                have hNot : ¬ (Hbad ∈ sv.env.Hs ∧ y ∈ reqDom Hbad) := fun h => by
                  have := (mem_filter.mp h.2).2; omega
                simp [hNot]
              have hAllocOther : ∀ H (hH : H ∈ sv.env.Hs.erase Hbad), alloc2 H y = 2 * degIn G sv.C (pEndOf H y) := fun H hH => by
                simp only [alloc2, dite_eq_left (And.intro (mem_of_mem_erase hH) (hOtherDom H hH)), hUnsh H hH, ite_true]
              have hDegC1 : ∀ H (hH : H ∈ sv.env.Hs.erase Hbad), degIn G sv.C (pEndOf H y) = 1 := fun H hH => by
                have hHit1 : 1 ≤ degIn G sv.C (pEndOf H y) := by
                  simpa [pEndOf, dite_eq_left (And.intro (mem_of_mem_erase hH) (hOtherDom H hH))] using
                    (rep H (mem_of_mem_erase hH) y (hOtherDom H hH)).hpEndHitC
                by_contra hne1
                have h2C : 2 ≤ degIn G sv.C (pEndOf H y) := by omega
                have hSumOther : 2 * (sv.env.Hs.erase Hbad).card + 2 ≤ ∑ H' ∈ sv.env.Hs.erase Hbad, alloc2 H' y := by
                  rw [← add_sum_erase (sv.env.Hs.erase Hbad) (fun H' => alloc2 H' y) hH]
                  have hRest : 2 * ((sv.env.Hs.erase Hbad).erase H).card ≤
                      ∑ H' ∈ (sv.env.Hs.erase Hbad).erase H, alloc2 H' y := by
                    calc 2 * ((sv.env.Hs.erase Hbad).erase H).card = ∑ _H' ∈ (sv.env.Hs.erase Hbad).erase H, 2 := by simp [Nat.mul_comm]
                      _ ≤ _ := sum_le_sum fun H' hH' =>
                          hAlloc2Yge2 H' (mem_of_mem_erase (mem_of_mem_erase hH')) y
                            (hOtherDom H' (mem_of_mem_erase hH')) hyY
                  have hA1 := hAllocOther H hH
                  have hErCard := card_erase_of_mem hH
                  have hPos : 1 ≤ (sv.env.Hs.erase Hbad).card := card_pos.mpr ⟨H, hH⟩
                  omega
                have hTotEq : totalAlloc2 y = ∑ H' ∈ sv.env.Hs.erase Hbad, alloc2 H' y := by
                  unfold totalAlloc2; rw [← add_sum_erase sv.env.Hs (fun H' => alloc2 H' y) hHbad, hAllocBad0, zero_add]
                have hErHbad := card_erase_of_mem hHbad
                have hPosH : 1 ≤ h := card_pos.mpr ⟨Hbad, hHbad⟩
                omega
              have hTotEq : totalAlloc2 y = 2 * (h - 1) := by
                unfold totalAlloc2
                rw [← add_sum_erase sv.env.Hs (fun H' => alloc2 H' y) hHbad, hAllocBad0, zero_add]
                calc ∑ H' ∈ sv.env.Hs.erase Hbad, alloc2 H' y
                    = ∑ H' ∈ sv.env.Hs.erase Hbad, 2 := sum_congr rfl fun H' hH' => by rw [hAllocOther H' hH', hDegC1 H' hH']
                  _ = 2 * (sv.env.Hs.erase Hbad).card := by simp [Nat.mul_comm]
                  _ = 2 * (h - 1) := by rw [card_erase_of_mem hHbad]
              refine ⟨hyIso, hyX2, ⟨Hbad, hHbad, hDegBadEq2, fun H hH =>
                ⟨hOtherDom H hH, hUnsh H hH, ?_, hDegC1 H hH⟩⟩, hTotEq⟩
              simp only [repIsOdd, dite_eq_left (And.intro (mem_of_mem_erase hH) (hOtherDom H hH))]
              cases hOdd : (rep H (mem_of_mem_erase hH) y (hOtherDom H hH)).isOdd with
              | true => rfl
              | false =>
                have h2 := (rep H (mem_of_mem_erase hH) y (hOtherDom H hH)).hBipStop hOdd hyY
                have h1 := hDegC1 H hH
                simp only [pEndOf, dite_eq_left (And.intro (mem_of_mem_erase hH) (hOtherDom H hH))] at h1
                omega
            -- 7. Aggregate inequality (eq. 9.8): `2 * h * sv.Y.card + ∑ t ∈ sv.T, credit t + 4 ≤ 2 * h * sv.q + 2 * R.card`!
            obtain ⟨_, hTZq, hYqz, _, hCapZ, _, hCapC, hCapU⟩ := sv.capacity_bounds G hd
            have hYsumGe : 2 * h * sv.Y.card ≤ (∑ y ∈ sv.Y, totalAlloc2 y) + 2 * R.card := by
              have hPart : sv.Y = R ∪ (sv.Y \ R) := (union_sdiff_of_subset (filter_subset _ _)).symm
              have hDisjR : Disjoint R (sv.Y \ R) := disjoint_sdiff_self_right
              have hCardY : sv.Y.card = R.card + (sv.Y \ R).card := by conv_lhs => rw [hPart]; rw [card_union_of_disjoint hDisjR]
              have hSumY : ∑ y ∈ sv.Y, totalAlloc2 y = (∑ y ∈ R, totalAlloc2 y) + ∑ y ∈ sv.Y \ R, totalAlloc2 y := by
                conv_lhs => rw [hPart]; rw [sum_union hDisjR]
              have hRsum : ∑ y ∈ R, totalAlloc2 y = 2 * (h - 1) * R.card := by
                calc ∑ y ∈ R, totalAlloc2 y = ∑ _y ∈ R, 2 * (h - 1) := sum_congr rfl fun y hy => (hRprops y hy).2.2.2
                  _ = 2 * (h - 1) * R.card := by simp [Nat.mul_comm]
              have hNonRsum : 2 * h * (sv.Y \ R).card ≤ ∑ y ∈ sv.Y \ R, totalAlloc2 y := by
                calc 2 * h * (sv.Y \ R).card = ∑ _y ∈ sv.Y \ R, 2 * h := by simp [Nat.mul_comm]
                  _ ≤ _ := sum_le_sum fun y hy => by
                      have hNotR := (mem_sdiff.mp hy).2
                      by_contra hlt; exact hNotR (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, Nat.lt_of_not_ge hlt⟩)
              have hh2 : 2 ≤ h := sv.env.hHge
              rw [hCardY, hSumY, hRsum]
              have hmul : 2 * (h - 1) * R.card + 2 * R.card = 2 * h * R.card := by
                have : 2 * (h - 1) + 2 = 2 * h := by omega
                calc 2 * (h - 1) * R.card + 2 * R.card = (2 * (h - 1) + 2) * R.card := by ring
                  _ = 2 * h * R.card := by rw [this]
              rw [Nat.mul_add]; omega
            have hDpart : ∑ y ∈ sv.D, totalAlloc2 y = (∑ y ∈ sv.Y, totalAlloc2 y) + ∑ t ∈ sv.T, credit t := by
              have h1 : sv.D = sv.Y ∪ sv.T := (union_sdiff_of_subset (filter_subset _ _)).symm
              rw [h1, sum_union disjoint_sdiff_self_right]
            have hAgg2 : 2 * h * sv.Y.card + (∑ t ∈ sv.T, credit t) + 4 ≤ 2 * h * sv.q + 2 * R.card := by
              have hCapC' : crossEdges G sv.UH sv.C + 2 ≤ h * sv.q := hCapC
              have h2hq : 2 * (h * sv.q) = 2 * h * sv.q := by ring
              omega
            -- 8. Case split: `3 ≤ h` (`many_helpers`) vs `h = 2` (`two_helpers` + Lemma 9.11)!
            by_cases hh3 : 3 ≤ h
            · -- **`h ≥ 3`**: apply `FixedCounting.many_helpers`!
              set Yiso := sv.Y.filter (fun y => degIn G sv.B y = 0)
              set Tadj := sv.T.filter (fun t => ∃ y ∈ sv.Y, G.Adj t y)
              set Trest := sv.T \ Tadj
              set credits := ∑ t ∈ sv.T, credit t / 2
              have hRleIso : R.card ≤ Yiso.card := card_le_card fun y hy =>
                mem_filter.mpr ⟨(mem_filter.mp hy).1, (hRprops y hy).1⟩
              have hTadjLe : Tadj.card + Yiso.card ≤ sv.Y.card := by
                -- Each `y ∈ sv.Y \ Yiso` has `deg_B(y) = 1`, so `Tadj` maps injectively? Wait: two `t` cannot hit the same `y`,
                -- each `t ∈ Tadj` picks SOME `y ∈ sv.Y \ Yiso` adjacent to `t`, and that `y` has `deg_B(y) = 1`, so `y` uniquely determines `t`!
                let fT (t : Fin n) : Fin n :=
                  if ht : ∃ y ∈ sv.Y, G.Adj t y then ht.choose else t
                have hfMaps : ∀ t ∈ Tadj, fT t ∈ sv.Y \ Yiso := by
                  intro t ht
                  have hex := (mem_filter.mp ht).2
                  simp only [fT, dite_eq_left hex]
                  have hyY := hex.choose_spec.1
                  have hty := hex.choose_spec.2
                  have hpos : 1 ≤ degIn G sv.B hex.choose :=
                    card_pos.mpr ⟨t, (mem_nbrsIn G).mpr ⟨sv.exh.hDsub (mem_sdiff.mp (mem_filter.mp ht).1).1, hty.symm⟩⟩
                  exact mem_sdiff.mpr ⟨hyY, fun h => by have := (mem_filter.mp h).2; omega⟩
                have hfInj : Set.InjOn fT (Tadj : Set (Fin n)) := by
                  intro t1 ht1 t2 ht2 heq
                  have hex1 := (mem_filter.mp ht1).2; have hex2 := (mem_filter.mp ht2).2
                  simp only [fT, dite_eq_left hex1, dite_eq_left hex2] at heq
                  set y := hex1.choose
                  have hyY := hex1.choose_spec.1
                  have hyB1 : degIn G sv.B y = 1 := by
                    have hBud : degIn G sv.B y + (degIn G sv.X0 y - 1) +
                        ∑ H ∈ sv.env.Hs, (degIn G (colorClassOn sv.U0 sv.env.c H) y - 1) ≤ 2 :=
                      budgettwo G sv hd (sv.exh.hDsub (mem_filter.mp hyY).1)
                    have h2X : 2 ≤ degIn G sv.X0 y := (mem_filter.mp hyY).2.trans (degIn_mono G sv.exh.hCsub y)
                    have hpos : 1 ≤ degIn G sv.B y :=
                      card_pos.mpr ⟨t1, (mem_nbrsIn G).mpr ⟨sv.exh.hDsub (mem_sdiff.mp (mem_filter.mp ht1).1).1, hex1.choose_spec.2.symm⟩⟩
                    omega
                  have hle1 : (nbrsIn G sv.B y).card ≤ 1 := by change degIn G sv.B y ≤ 1; omega
                  exact card_le_one.mp hle1
                    t1 ((mem_nbrsIn G).mpr ⟨sv.exh.hDsub (mem_sdiff.mp (mem_filter.mp ht1).1).1, hex1.choose_spec.2.symm⟩)
                    t2 ((mem_nbrsIn G).mpr ⟨sv.exh.hDsub (mem_sdiff.mp (mem_filter.mp ht2).1).1, (heq ▸ hex2.choose_spec.2).symm⟩)
                have h1 := card_le_card_of_injOn fT hfMaps hfInj
                have h2 : (sv.Y \ Yiso).card + Yiso.card = sv.Y.card := card_sdiff_add_card_eq_card (filter_subset _ _)
                omega
              have hTrestLe : Trest.card ≤ credits := by
                have hGe1 : ∀ t ∈ Trest, 1 ≤ credit t / 2 := by
                  intro t ht
                  have htT : t ∈ sv.T := (mem_sdiff.mp ht).1
                  have htNoY : ∀ y ∈ sv.Y, ¬ G.Adj t y := fun y hy hty =>
                    (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨htT, y, hy, hty⟩)
                  have htD : t ∈ sv.D := (mem_sdiff.mp htT).1
                  have htB : t ∈ sv.B := sv.exh.hDsub htD
                  have hBud := budgettwo G sv hd htB
                  have hHitHs : ∀ H ∈ sv.env.Hs, 1 ≤ degIn G (colorClassOn sv.U0 sv.env.c H) t := fun H hH => by
                    obtain ⟨w, hw, htw⟩ := sv.env.st.contacts t htB H (mem_of_mem_erase (sv.env.hHs hH))
                    exact card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hw, htw⟩⟩
                  let HsGood := sv.env.Hs.filter (fun H => t ∈ reqDom H)
                  have hBadCard : (sv.env.Hs \ HsGood).card ≤ ∑ H ∈ sv.env.Hs, (degIn G (colorClassOn sv.U0 sv.env.c H) t - 1) := by
                    calc (sv.env.Hs \ HsGood).card = ∑ _H ∈ sv.env.Hs \ HsGood, 1 := by simp
                      _ ≤ ∑ H ∈ sv.env.Hs \ HsGood, (degIn G (colorClassOn sv.U0 sv.env.c H) t - 1) :=
                          sum_le_sum fun H hH => by
                            have h1 := hHitHs H (mem_sdiff.mp hH).1
                            have hne1 : degIn G (colorClassOn sv.U0 sv.env.c H) t ≠ 1 := fun e =>
                              (mem_sdiff.mp hH).2 (mem_filter.mpr ⟨(mem_sdiff.mp hH).1, mem_filter.mpr ⟨htD, e⟩⟩)
                            omega
                      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
                  have hGoodCard : HsGood.card + (sv.env.Hs \ HsGood).card = h := by
                    rw [add_comm]; exact card_sdiff_add_card_eq_card (filter_subset _ _)
                  by_cases htIso : degIn G sv.B t = 0
                  · have hGood1 : 1 ≤ HsGood.card := by omega
                    obtain ⟨H1, hH1⟩ := card_pos.mp hGood1
                    have hH1Hs := (mem_filter.mp hH1).1; have htDom1 := (mem_filter.mp hH1).2
                    have hUnsh1 : (rootsAt H1 (pEndOf H1 t)).card = 1 := by
                      have hMem : t ∈ rootsAt H1 (pEndOf H1 t) := mem_filter.mpr ⟨htDom1, rfl⟩
                      have hSub : rootsAt H1 (pEndOf H1 t) ⊆ {t} := fun z hz => by
                        by_contra hne
                        have hadj := hShareAdj H1 hH1Hs z (mem_filter.mp hz).1 t htDom1 (mem_singleton.not.mp hne) (mem_filter.mp hz).2
                        have hpos : 1 ≤ degIn G sv.B t := card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨sv.exh.hDsub (mem_filter.mp (mem_filter.mp hz).1).1, hadj.symm⟩⟩
                        omega
                      exact card_eq_one.mpr ⟨t, eq_of_subset_of_card_le hSub (by simpa using card_pos.mpr ⟨t, hMem⟩)⟩
                    have h2 : 2 ≤ alloc2 H1 t := by
                      simp only [alloc2, dite_eq_left (And.intro hH1Hs htDom1), hUnsh1, ite_true]
                      have := (rep H1 hH1Hs t htDom1).hpEndHitC
                      simp only [pEndOf, dite_eq_left (And.intro hH1Hs htDom1)]; omega
                    have hcr : 2 ≤ credit t := h2.trans (single_le_sum (f := fun H => alloc2 H t) (fun _ _ => Nat.zero_le _) hH1Hs)
                    omega
                  · have hGood2 : 2 ≤ HsGood.card := by omega
                    have hEach1 : ∀ H ∈ HsGood, 1 ≤ alloc2 H t := fun H hH => by
                      have hHs := (mem_filter.mp hH).1; have htDom := (mem_filter.mp hH).2
                      simp only [alloc2, dite_eq_left (And.intro hHs htDom)]
                      by_cases h1 : (rootsAt H (pEndOf H t)).card = 1
                      · simp only [h1, ite_true]
                        have := (rep H hHs t htDom).hpEndHitC
                        simp only [pEndOf, dite_eq_left (And.intro hHs htDom)]; omega
                      · have hNoYShare : ¬ ∃ y' ∈ (rootsAt H (pEndOf H t)).erase t, y' ∈ sv.Y := by
                          rintro ⟨y', hy', hy'Y⟩
                          have hne := (mem_erase.mp hy').1
                          have hy'R := mem_of_mem_erase hy'
                          exact htNoY y' hy'Y (hShareAdj H hHs t htDom y' (mem_filter.mp hy'R).1 hne.symm (mem_filter.mp hy'R).2.symm)
                        simp only [h1, ite_false, (mem_sdiff.mp htT).2, hNoYShare, ite_false]; exact le_rfl
                    have hcr : 2 ≤ credit t := by
                      calc 2 ≤ HsGood.card := hGood2
                        _ = ∑ _H ∈ HsGood, 1 := by simp
                        _ ≤ ∑ H ∈ HsGood, alloc2 H t := sum_le_sum hEach1
                        _ ≤ ∑ H ∈ sv.env.Hs, alloc2 H t := sum_le_sum_of_subset (filter_subset _ _)
                    omega
                calc Trest.card = ∑ _t ∈ Trest, 1 := by simp
                  _ ≤ ∑ t ∈ Trest, credit t / 2 := sum_le_sum hGe1
                  _ ≤ credits := sum_le_sum_of_subset sdiff_subset
              have hTcard : Tadj.card + Trest.card = sv.T.card := by
                rw [add_comm]; exact card_sdiff_add_card_eq_card (filter_subset _ _)
              have hCredSum : 2 * credits ≤ ∑ t ∈ sv.T, credit t := by
                unfold credits; rw [mul_sum]; exact sum_le_sum fun t _ => Nat.mul_div_le (credit t) 2
              have hAggHalf : h * sv.Y.card + credits + 2 ≤ h * sv.q + R.card := by
                have hm1 : 2 * h * sv.Y.card = 2 * (h * sv.Y.card) := by ring
                have hm2 : 2 * h * sv.q = 2 * (h * sv.q) := by ring
                omega
              exact many_helpers hh3 hYqz hTZq hRleIso (by omega) hAggHalf
            · -- **`h = 2`**: Eq. (9.9) + Lemma 9.11 (`two_helpers`)!
              have hh2 : h = 2 := by have := sv.env.hHge; omega
              -- For each `y ∈ R`, there is a UNIQUE `H_y ∈ sv.env.Hs` with `y ∈ reqDom H_y`!
              have hRuniqH : ∀ y ∈ R, ∃ H ∈ sv.env.Hs, y ∈ reqDom H ∧
                  (rootsAt H (pEndOf H y)).card = 1 ∧
                  repIsOdd H y = true ∧ degIn G sv.C (pEndOf H y) = 1 ∧
                  ∀ H' ∈ sv.env.Hs, y ∈ reqDom H' → H' = H := by
                intro y hyR
                obtain ⟨_, _, ⟨Hbad, hHbad, hDegBad2, hOth⟩, _⟩ := hRprops y hyR
                have hErCard : (sv.env.Hs.erase Hbad).card = 1 := by rw [card_erase_of_mem hHbad]; omega
                obtain ⟨H, hHEq⟩ := card_eq_one.mp hErCard
                have hHEr : H ∈ sv.env.Hs.erase Hbad := hHEq.symm ▸ mem_singleton_self H
                obtain ⟨hyDom, hUnsh, hOdd, hDeg1⟩ := hOth H hHEr
                refine ⟨H, mem_of_mem_erase hHEr, hyDom, hUnsh, hOdd, hDeg1, fun H' hH' hyDom' => ?_⟩
                by_cases hH'bad : H' = Hbad
                · subst H'; have := (mem_filter.mp hyDom').2; omega
                · exact mem_singleton.mp (hHEq ▸ mem_erase.mpr ⟨hH'bad, hH'⟩)
              let HOf (y : Fin n) : Fin r := if hy : y ∈ R then (hRuniqH y hy).choose else sv.env.S
              have hHOfSpec : ∀ y (hy : y ∈ R),
                  HOf y ∈ sv.env.Hs ∧ y ∈ reqDom (HOf y) ∧
                  (rootsAt (HOf y) (pEndOf (HOf y) y)).card = 1 ∧
                  repIsOdd (HOf y) y = true ∧
                  degIn G sv.C (pEndOf (HOf y) y) = 1 := by
                intro y hy; simp only [HOf, dite_eq_left hy]
                have hs := (hRuniqH y hy).choose_spec
                exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
              let repR (y : Fin n) (hy : y ∈ R) : ReqReport G sv (HOf y) y :=
                rep (HOf y) (hHOfSpec y hy).1 y (hHOfSpec y hy).2.1
              have hrepR_odd : ∀ y (hy : y ∈ R), (repR y hy).isOdd = true := fun y hy => by
                have hO := (hHOfSpec y hy).2.2.2.1
                simpa [repIsOdd, repR, dite_eq_left (And.intro (hHOfSpec y hy).1 (hHOfSpec y hy).2.1)] using hO
              let pR (y : Fin n) : Fin n := if hy : y ∈ R then (repR y hy).pEnd else y
              let cR (y : Fin n) : Fin n := if hy : y ∈ R then (repR y hy).cEnd else y
              have hpR_eq : ∀ y (hy : y ∈ R), pR y = pEndOf (HOf y) y := fun y hy => by
                simp [pR, repR, pEndOf, dite_eq_left hy, dite_eq_left (And.intro (hHOfSpec y hy).1 (hHOfSpec y hy).2.1)]
              have hpR_inj : Set.InjOn pR (R : Set (Fin n)) := by
                intro y1 hy1 y2 hy2 heq
                have hy1' : y1 ∈ R := hy1
                have hy2' : y2 ∈ R := hy2
                have hp1 : pR y1 ∈ usableClass sv.U0 sv.env.c sv.env.omitW (HOf y1) := by
                  simp only [pR, dite_eq_left hy1']; exact (repR y1 hy1').hpEndUsable
                have hp2 : pR y2 ∈ usableClass sv.U0 sv.env.c sv.env.omitW (HOf y2) := by
                  simp only [pR, dite_eq_left hy2']; exact (repR y2 hy2').hpEndUsable
                have hHeq : HOf y1 = HOf y2 := by
                  by_contra hne
                  exact Finset.disjoint_left.mp
                    (usableClass_pairwiseDisjoint G sv (hHOfSpec y1 hy1).1 (hHOfSpec y2 hy2).1 hne) hp1 (heq ▸ hp2)
                have h1In : y1 ∈ rootsAt (HOf y1) (pEndOf (HOf y1) y1) :=
                  mem_filter.mpr ⟨(hHOfSpec y1 hy1).2.1, rfl⟩
                have h2In : y2 ∈ rootsAt (HOf y1) (pEndOf (HOf y1) y1) := by
                  refine mem_filter.mpr ⟨hHeq ▸ (hHOfSpec y2 hy2).2.1, ?_⟩
                  rw [← hpR_eq y1 hy1, heq, hpR_eq y2 hy2, hHeq]
                exact card_le_one.mp (by rw [(hHOfSpec y1 hy1).2.2.1]) y1 h1In y2 h2In
              have hcR_adj : ∀ y (hy : y ∈ R), cR y ∈ sv.C ∧ G.Adj (pR y) (cR y) := by
                intro y hy
                simp only [cR, pR, dite_eq_left hy]
                have hOD := (repR y hy).hOddData (hrepR_odd y hy)
                have hcC := hOD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                exact ⟨hcC, (hOD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (sv.exh.hCsub hcC)).mpr rfl⟩
              -- Define `k t` = number of helpers `H ∈ sv.env.Hs` having some `y ∈ R` with `HOf y = H` and `cR y = sv.cT G t`!
              let RU_tH (t : Fin n) (H : Fin r) : Finset (Fin n) :=
                R.filter (fun y => HOf y = H ∧ cR y = sv.cT G t)
              let k (t : Fin n) : ℕ :=
                (sv.env.Hs.filter (fun H => (RU_tH t H).Nonempty)).card
              -- Step 8a: Prove Eq. (9.9) (`hdem : R.card + 2 ≤ 2 * sv.Z.card + ∑ t ∈ sv.T, k t`)!
              have hdem : R.card + 2 ≤ 2 * sv.Z.card + ∑ t ∈ sv.T, k t := by
                set RZ := R.filter (fun y => cR y ∈ sv.Z)
                set RU := R.filter (fun y => cR y ∈ sv.U)
                have hRpart : R.card = RZ.card + RU.card := by
                  have hEq : R = RZ ∪ RU := by
                    ext y; simp only [RZ, RU, mem_union, mem_filter]
                    constructor
                    · intro hy
                      have hcC := (hcR_adj y hy).1
                      by_cases hcU : cR y ∈ sv.U
                      · exact Or.inr ⟨hy, hcU⟩
                      · exact Or.inl ⟨hy, mem_sdiff.mpr ⟨hcC, hcU⟩⟩
                    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
                  have hDisj : Disjoint RZ RU := Finset.disjoint_left.mpr fun y h1 h2 =>
                    (mem_sdiff.mp (mem_filter.mp h1).2).2 (mem_filter.mp h2).2
                  rw [hEq, card_union_of_disjoint hDisj]
                -- `RZ.card ≤ crossEdges G sv.UH sv.Z`, so `RZ.card + sv.sigma + 2 ≤ 2 * sv.Z.card`!
                have hRZle : RZ.card ≤ crossEdges G sv.UH sv.Z := by
                  have hImgSub : RZ.image pR ⊆ sv.UH := by
                    intro p hp; obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
                    have hyR := (mem_filter.mp hy).1
                    exact mem_biUnion.mpr ⟨HOf y, (hHOfSpec y hyR).1, by simp only [pR, dite_eq_left hyR]; exact (repR y hyR).hpEndUsable⟩
                  have hCardEq : RZ.card = (RZ.image pR).card :=
                    (card_image_of_injOn (hpR_inj.mono (filter_subset _ _))).symm
                  rw [hCardEq]
                  calc (RZ.image pR).card = ∑ _p ∈ RZ.image pR, 1 := by simp
                    _ ≤ ∑ p ∈ RZ.image pR, degIn G sv.Z p := sum_le_sum fun p hp => by
                        obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
                        exact card_pos.mpr ⟨cR y, (mem_nbrsIn G).mpr ⟨(mem_filter.mp hy).2, (hcR_adj y (mem_filter.mp hy).1).2⟩⟩
                    _ ≤ ∑ p ∈ sv.UH, degIn G sv.Z p := sum_le_sum_of_subset hImgSub
                -- `RU.card ≤ (∑ t ∈ sv.T, k t) + sv.sigma`!
                have hRUle : RU.card ≤ (∑ t ∈ sv.T, k t) + sv.sigma := by
                  have hUbi : RU = sv.T.biUnion (fun t => sv.env.Hs.biUnion (fun H => RU_tH t H)) := by
                    ext y; simp only [RU, RU_tH, mem_biUnion, mem_filter]
                    constructor
                    · rintro ⟨hyR, hcU⟩
                      obtain ⟨t, htT, hctEq⟩ := mem_image.mp hcU
                      exact ⟨t, htT, HOf y, (hHOfSpec y hyR).1, hyR, rfl, hctEq.symm⟩
                    · rintro ⟨t, htT, H, _, hyR, _, hctEq⟩
                      exact ⟨hyR, hctEq ▸ mem_image_of_mem _ htT⟩
                  have hCardRU : RU.card ≤ ∑ t ∈ sv.T, ∑ H ∈ sv.env.Hs, (RU_tH t H).card := by
                    rw [hUbi]
                    exact (card_biUnion_le).trans (sum_le_sum fun t _ => card_biUnion_le)
                  have hPerTH : ∀ t ∈ sv.T, ∀ H ∈ sv.env.Hs, (RU_tH t H).card ≤
                      (if (RU_tH t H).Nonempty then 1 else 0) +
                      (degIn G (colorClassOn sv.U0 sv.env.c H) (sv.cT G t) - 1) := by
                    intro t htT H hH
                    by_cases hNon : (RU_tH t H).Nonempty
                    · simp only [hNon, ite_true]
                      have hMaps : ∀ y ∈ RU_tH t H, pR y ∈ nbrsIn G (colorClassOn sv.U0 sv.env.c H) (sv.cT G t) := by
                        intro y hy
                        obtain ⟨hyR, hHy, hcy⟩ := mem_filter.mp hy
                        refine (mem_nbrsIn G).mpr ⟨?_, hcy ▸ (hcR_adj y hyR).2.symm⟩
                        rw [← hHy]; simp only [pR, dite_eq_left hyR]
                        exact (mem_sdiff.mp (repR y hyR).hpEndH0).1
                      have h1 := card_le_card_of_injOn pR hMaps (hpR_inj.mono (filter_subset _ _))
                      have hpos : 1 ≤ degIn G (colorClassOn sv.U0 sv.env.c H) (sv.cT G t) :=
                        (card_pos.mpr hNon).trans_le h1
                      unfold degIn at hpos ⊢; omega
                    · have h0 : RU_tH t H = ∅ := not_nonempty_iff_eq_empty.mp hNon
                      simp [h0]
                  have hPerT : ∀ t ∈ sv.T, ∑ H ∈ sv.env.Hs, (RU_tH t H).card ≤
                      k t + (3 - degIn G sv.B (sv.cT G t)) := by
                    intro t htT
                    calc ∑ H ∈ sv.env.Hs, (RU_tH t H).card
                        ≤ ∑ H ∈ sv.env.Hs, ((if (RU_tH t H).Nonempty then 1 else 0) +
                            (degIn G (colorClassOn sv.U0 sv.env.c H) (sv.cT G t) - 1)) := sum_le_sum (hPerTH t htT)
                      _ = k t + ∑ H ∈ sv.env.Hs, (degIn G (colorClassOn sv.U0 sv.env.c H) (sv.cT G t) - 1) := by
                          rw [sum_add_distrib]; congr 1; simp [k, sum_boole]
                      _ ≤ k t + (3 - degIn G sv.B (sv.cT G t)) :=
                          Nat.add_le_add_left (hCapU (sv.cT G t) (mem_image_of_mem _ htT)) _
                  have hSigEq : ∑ t ∈ sv.T, (3 - degIn G sv.B (sv.cT G t)) = sv.sigma := by
                    unfold SavedTwo.sigma SavedTwo.U
                    exact (sum_image (f := fun c => 3 - degIn G sv.B c) (fun a ha b hb h => sv.cT_injOn G ha hb h)).symm
                  calc RU.card ≤ ∑ t ∈ sv.T, ∑ H ∈ sv.env.Hs, (RU_tH t H).card := hCardRU
                    _ ≤ ∑ t ∈ sv.T, (k t + (3 - degIn G sv.B (sv.cT G t))) := sum_le_sum hPerT
                    _ = (∑ t ∈ sv.T, k t) + sv.sigma := by rw [sum_add_distrib, hSigEq]
                have hCapZ' : crossEdges G sv.UH sv.Z + sv.sigma + 2 ≤ h * sv.Z.card := hCapZ
                rw [hh2] at hCapZ'
                omega
              -- Step 8b: Define `transfer` and prove `hpay` (Lemma 9.11)!
              let transfer (t u : Fin n) : ℕ :=
                if G.Adj t u ∧
                   degIn G sv.X0 u = 1 ∧ degIn G sv.B u = 1 ∧ 1 ≤ k u ∧
                   degIn G sv.X0 t = 1 ∧ k t = 0 ∧
                   ((degIn G sv.B t = 2 ∧ ∀ y ∈ sv.Y, ¬ G.Adj t y) ∨ degIn G sv.B t = 1)
                then 1 else 0
              -- Helper for `deg_X(t) = 1 ∧ 1 ≤ k t`: extracts exact endpoint data!
              have hDeg1Data : ∀ t ∈ sv.T, degIn G sv.X0 t = 1 → 1 ≤ k t →
                  ∃ H ∈ sv.env.Hs, ∃ y ∈ R, HOf y = H ∧ cR y = sv.cT G t ∧
                    G.Adj (pR y) t ∧
                    degIn G sv.B t = 1 ∧
                    degIn G (colorClassOn sv.U0 sv.env.c H) t = 2 ∧
                    (∀ H' ∈ sv.env.Hs.erase H, degIn G (colorClassOn sv.U0 sv.env.c H') t = 1) ∧
                    k t = 1 ∧
                    ∃ u ∈ sv.B, nbrsIn G sv.B t = {u} ∧ degIn G sv.X0 u = 1 ∧
                      (∀ z ∈ sv.B, G.Adj u z → degIn G sv.X0 z = 1) := by
                intro t htT htX1 hktPos
                obtain ⟨H, hHFilt⟩ := card_pos.mp hktPos
                have hH := (mem_filter.mp hHFilt).1
                obtain ⟨y, hyRU⟩ := (mem_filter.mp hHFilt).2
                obtain ⟨hyR, hHy, hcy⟩ := mem_filter.mp hyRU
                have hRepOdd : (repR y hyR).isOdd = true := hrepR_odd y hyR
                have hcEndEq : (repR y hyR).cEnd = sv.cT G t := by simpa [cR, dite_eq_left hyR] using hcy
                have hSyncR := hrepSync (HOf y) (hHOfSpec y hyR).1 y (hHOfSpec y hyR).2.1
                have hPinNone := hC1spec _ (hrdMem (HOf y) (hHOfSpec y hyR).1 y (hHOfSpec y hyR).2.1) t ((htListMem t).mpr htT)
                  (mem_filter.mp hyR).1 (hRprops y hyR).1 (hSyncR.2.2.1.symm.trans hRepOdd) htX1 (hSyncR.2.2.2.2.2.symm.trans hcEndEq)
                have hDeg1Sp := twoHelpers_deg1_end_fn_spec G (hB := hB) sv hval hSync hd (repR y hyR) hSyncR
                  (mem_filter.mp hyR).1 (hRprops y hyR).1 hRepOdd htT htX1 hcEndEq
                rw [hPinNone] at hDeg1Sp
                obtain ⟨hpt, htB1, htH2, htOth1, u, huB, huNbr, huX1, huNbrX1⟩ := hDeg1Sp
                -- `k t = 1` because any other `H' ∈ Hs` hitting `t` would also force `deg_{H'}(t) = 2`, impossible!
                have hkt1 : k t = 1 := by
                  have hSub : sv.env.Hs.filter (fun H' => (RU_tH t H').Nonempty) ⊆ {H} := fun H' hH' => by
                    by_contra hne
                    have hH'Hs := (mem_filter.mp hH').1
                    obtain ⟨y', hy'RU⟩ := (mem_filter.mp hH').2
                    obtain ⟨hy'R, hH'y', hc'y'⟩ := mem_filter.mp hy'RU
                    have hOdd' : (repR y' hy'R).isOdd = true := hrepR_odd y' hy'R
                    have hcEnd' : (repR y' hy'R).cEnd = sv.cT G t := by simpa [cR, dite_eq_left hy'R] using hc'y'
                    have hSyncR' := hrepSync (HOf y') (hHOfSpec y' hy'R).1 y' (hHOfSpec y' hy'R).2.1
                    have hPinNone' := hC1spec _ (hrdMem (HOf y') (hHOfSpec y' hy'R).1 y' (hHOfSpec y' hy'R).2.1) t ((htListMem t).mpr htT)
                      (mem_filter.mp hy'R).1 (hRprops y' hy'R).1 (hSyncR'.2.2.1.symm.trans hOdd') htX1 (hSyncR'.2.2.2.2.2.symm.trans hcEnd')
                    have hDeg1Sp' := twoHelpers_deg1_end_fn_spec G (hB := hB) sv hval hSync hd (repR y' hy'R) hSyncR'
                      (mem_filter.mp hy'R).1 (hRprops y' hy'R).1 hOdd' htT htX1 hcEnd'
                    rw [hPinNone'] at hDeg1Sp'
                    have htH'2 := hDeg1Sp'.2.2.1
                    have hne' : H' ≠ HOf y := by rw [hHy]; exact mem_singleton.not.mp hne
                    have h1 := htOth1 H' (mem_erase.mpr ⟨hne', hH'Hs⟩)
                    rw [hH'y'] at htH'2; omega
                  exact (le_antisymm ((card_le_card hSub).trans (by simp)) hktPos)
                have hpt' : G.Adj (pR y) t := by simp only [pR, dite_eq_left hyR]; exact hpt
                exact ⟨H, hH, y, hyR, hHy, hcy, hpt', htB1, hHy ▸ htH2, hHy ▸ htOth1, hkt1, u, huB, huNbr, huX1, huNbrX1⟩
              -- Helper: on an isolated edge `{t, u}` in `sv.T` with `deg_X = 1, deg_B = 1`, `k t + k u ≤ 1`!
              have hIsoEdgeNotBoth : ∀ t ∈ sv.T, ∀ u ∈ sv.T, t ≠ u → G.Adj t u →
                  degIn G sv.B t = 1 → degIn G sv.B u = 1 →
                  degIn G sv.X0 t = 1 → degIn G sv.X0 u = 1 →
                  1 ≤ k t → k u = 0 := by
                intro t htT u huT htuNe htuAdj htB1 huB1 htX1 huX1 hktPos
                by_contra hkuNe0
                have hkuPos : 1 ≤ k u := by omega
                obtain ⟨Ht, hHt, yt, hytR, hHyt, hcyt, hpt', _, htHt2, htOth1, _, _, _, _, _⟩ := hDeg1Data t htT htX1 hktPos
                obtain ⟨Hu, hHu, yu, hyuR, hHyu, hcyu, hpu', _, _, huOth1, _, _, _, _, _⟩ := hDeg1Data u huT huX1 hkuPos
                have hpt : G.Adj (repR yt hytR).pEnd t := by simpa [pR, dite_eq_left hytR] using hpt'
                have hpu : G.Adj (repR yu hyuR).pEnd u := by simpa [pR, dite_eq_left hyuR] using hpu'
                -- Prove `Ht = Hu` (since `u` is also an endpoint of `rYt.K = {t, u}`, giving `deg_{Ht}(u) = 2`!)
                have hHtEqHu : Ht = Hu := by
                  by_contra hneH
                  have hOddT : (repR yt hytR).isOdd = true := hrepR_odd yt hytR
                  obtain ⟨hKsubB, hKclB, _, _, hKendH, hKint2, _⟩ := oddStop_path_props G sv hd (repR yt hytR) (hRprops yt hytR).1 hOddT
                  have htInK : t ∈ (repR yt hytR).K := by
                    have hOD := (repR yt hytR).hOddData hOddT
                    have htNeYt : t ≠ yt := fun e => (mem_sdiff.mp htT).2 (e ▸ (mem_filter.mp hytR).1)
                    have htO : t ∈ (sv.B ∪ contIns (repR yt hytR).steps) \ deps yt (repR yt hytR).steps :=
                      (mem_sdiff.mp (hOD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸
                        mem_erase.mpr ⟨htNeYt, (mem_sdiff.mp htT).1⟩)).1
                    exact (mem_insert.mp (hOD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (mem_insert_self _ _) t (mem_insert_of_mem htO) hpt)).resolve_left
                      (G.ne_of_adj hpt).symm
                  have huInK : u ∈ (repR yt hytR).K := hKclB t htInK u (sv.exh.hDsub (mem_sdiff.mp huT).1) htuAdj
                  have hpuT : G.Adj (repR yt hytR).pEnd u := by
                    by_contra hnot; have := hKint2 u huInK hnot; omega
                  have huHt2 : degIn G (colorClassOn sv.U0 sv.env.c Ht) u = 2 := hHyt ▸ (hKendH u huInK hpuT).2.1
                  have huHt1 := huOth1 Ht (mem_erase.mpr ⟨hneH, hHt⟩)
                  omega
                -- Cast `repR yt hytR` and `repR yu hyuR` to the SAME helper `H := HOf yt`!
                have hSameH : HOf yu = HOf yt := hHyu.trans (hHtEqHu.symm.trans hHyt.symm)
                have hCast : ∀ {H1 H2 : Fin r} (he : H1 = H2) (r1 : ReqReport G sv H1 yu),
                    (he ▸ r1).isOdd = r1.isOdd ∧ (he ▸ r1).cEnd = r1.cEnd ∧ (he ▸ r1).pEnd = r1.pEnd :=
                  fun he _ => by subst he; exact ⟨rfl, rfl, rfl⟩
                let rY : ReqReport G sv (HOf yt) yt := repR yt hytR
                let rY' : ReqReport G sv (HOf yt) yu := hSameH ▸ repR yu hyuR
                have hC := hCast hSameH (repR yu hyuR)
                have hOddT : rY.isOdd = true := hrepR_odd yt hytR
                have hOddU : rY'.isOdd = true := hC.1.trans (hrepR_odd yu hyuR)
                have hcEndT : rY.cEnd = sv.cT G t := by simpa [cR, dite_eq_left hytR] using hcyt
                have hcEndU : rY'.cEnd = sv.cT G u := hC.2.1.trans (by simpa [cR, dite_eq_left hyuR] using hcyu)
                have hpu'' : G.Adj rY'.pEnd u := hC.2.2.symm ▸ hpu
                have hSyncT := hrepSync (HOf yt) (hHOfSpec yt hytR).1 yt (hHOfSpec yt hytR).2.1
                have hSyncU := hrepSync (HOf yu) (hHOfSpec yu hyuR).1 yu (hHOfSpec yu hyuR).2.1
                have hEqH12 : HOf yt = HOf yu := hSameH.symm
                exact hC3spec _ (hrdMem (HOf yt) (hHOfSpec yt hytR).1 yt (hHOfSpec yt hytR).2.1)
                  _ (hrdMem (HOf yu) (hHOfSpec yu hyuR).1 yu (hHOfSpec yu hyuR).2.1)
                  t ((htListMem t).mpr htT) u ((htListMem u).mpr huT)
                  hEqH12 (mem_filter.mp hytR).1 (hRprops yt hytR).1 (hSyncT.2.2.1.symm.trans hOddT)
                  (hRprops yu hyuR).1 (hSyncU.2.2.1.symm.trans (hrepR_odd yu hyuR))
                  htuNe htuAdj htB1 huB1
                  (hSyncT.2.2.2.2.2.symm.trans hcEndT) (hSyncT.2.1.symm ▸ hpt)
                  (hSyncU.2.2.2.2.2.symm.trans (by simpa [cR, dite_eq_left hyuR] using hcyu)) (hSyncU.2.1.symm ▸ hpu)
              -- Helper: for any `t ∈ sv.T` and `H ∈ sv.env.Hs` with `t ∈ reqDom H`, lower bounds on `alloc2 H t`!
              have hAlloc2T_unsh : ∀ H ∈ sv.env.Hs, ∀ t ∈ reqDom H, (∀ w ∈ sv.D, ¬ G.Adj t w) → 2 ≤ alloc2 H t := by
                intro H hH t ht hNoD
                have hUnsh : (rootsAt H (pEndOf H t)).card = 1 := by
                  have hMem : t ∈ rootsAt H (pEndOf H t) := mem_filter.mpr ⟨ht, rfl⟩
                  have hSub : rootsAt H (pEndOf H t) ⊆ {t} := fun z hz => by
                    by_contra hne
                    have hadj := hShareAdj H hH t ht z (mem_filter.mp hz).1 (Ne.symm (mem_singleton.not.mp hne)) (mem_filter.mp hz).2.symm
                    exact hNoD z (mem_filter.mp (mem_filter.mp hz).1).1 hadj
                  exact card_eq_one.mpr ⟨t, eq_of_subset_of_card_le hSub (by simpa using card_pos.mpr ⟨t, hMem⟩)⟩
                simp only [alloc2, dite_eq_left (And.intro hH ht), hUnsh, ite_true]
                have := (rep H hH t ht).hpEndHitC
                simp only [pEndOf, dite_eq_left (And.intro hH ht)]; omega
              have hAlloc2T_noY : ∀ H ∈ sv.env.Hs, ∀ t ∈ reqDom H, t ∈ sv.T → (∀ y ∈ sv.Y, ¬ G.Adj t y) → 1 ≤ alloc2 H t := by
                intro H hH t ht htT hNoY
                simp only [alloc2, dite_eq_left (And.intro hH ht)]
                by_cases h1 : (rootsAt H (pEndOf H t)).card = 1
                · simp only [h1, ite_true]
                  have := (rep H hH t ht).hpEndHitC; simp only [pEndOf, dite_eq_left (And.intro hH ht)]; omega
                · have hNoYS : ¬ ∃ y' ∈ (rootsAt H (pEndOf H t)).erase t, y' ∈ sv.Y := by
                    rintro ⟨y', hy', hy'Y⟩
                    exact hNoY y' hy'Y (hShareAdj H hH t ht y' (mem_filter.mp (mem_of_mem_erase hy')).1
                      (mem_erase.mp hy').1.symm (mem_filter.mp (mem_of_mem_erase hy')).2.symm)
                  simp only [h1, ite_false, (mem_sdiff.mp htT).2, hNoYS, ite_false]; exact le_rfl
              have hAlloc2T_deg1 : ∀ H ∈ sv.env.Hs, ∀ t ∈ reqDom H, t ∈ sv.T → degIn G sv.B t = 1 → 1 ≤ alloc2 H t := by
                intro H hH t ht htT htB1
                simp only [alloc2, dite_eq_left (And.intro hH ht)]
                by_cases h1 : (rootsAt H (pEndOf H t)).card = 1
                · simp only [h1, ite_true]
                  have := (rep H hH t ht).hpEndHitC; simp only [pEndOf, dite_eq_left (And.intro hH ht)]; omega
                · simp only [h1, ite_false, (mem_sdiff.mp htT).2, htB1, ite_true]
                  split_ifs <;> omega
              -- Now prove `hpay` for EVERY `t ∈ sv.T`!
              have hpay : ∀ t ∈ sv.T, 2 * k t + (∑ u ∈ sv.T, transfer t u) ≤
                  credit t + ∑ u ∈ sv.T, transfer u t := by
                intro t htT
                have htD : t ∈ sv.D := (mem_sdiff.mp htT).1
                have htB : t ∈ sv.B := sv.exh.hDsub htD
                have hBud := budgettwo G sv hd htB
                have hHitHs : ∀ H ∈ sv.env.Hs, 1 ≤ degIn G (colorClassOn sv.U0 sv.env.c H) t := fun H hH => by
                  obtain ⟨w, hw, htw⟩ := sv.env.st.contacts t htB H (mem_of_mem_erase (sv.env.hHs hH))
                  exact card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hw, htw⟩⟩
                have htXge1 : 1 ≤ degIn G sv.X0 t :=
                  card_pos.mpr ⟨sv.cT G t, (mem_nbrsIn G).mpr ⟨sv.exh.hCsub (mem_sdiff.mp (sv.cT_spec G htT).1).1, (sv.cT_spec G htT).2.2⟩⟩
                by_cases htX2 : 2 ≤ degIn G sv.X0 t
                · -- **Case 1: `deg_X(t) ≥ 2`**! `transfer t u = 0` for all `u`!
                  have hOut0 : ∑ u ∈ sv.T, transfer t u = 0 :=
                    sum_eq_zero fun u _ => by simp only [transfer]; split_ifs with hcond <;> omega
                  rw [hOut0, add_zero]
                  have hktLe2 : k t ≤ 2 := (card_le_card (filter_subset _ _)).trans (by omega)
                  have hktBoundIfNbrD : (∀ w ∈ sv.B, G.Adj t w → w ∈ sv.D) → k t ≤ degIn G sv.X0 t - 1 := by
                    intro hND
                    refine twoHelpers_k_le_of_picks G sv hd htT (sv.env.Hs.filter (fun H => (RU_tH t H).Nonempty)) (filter_subset _ _) (fun H hH => ?_)
                    obtain ⟨y, hyRU⟩ := (mem_filter.mp hH).2
                    obtain ⟨hyR, hHy, hcy⟩ := mem_filter.mp hyRU
                    have hOdd : (repR y hyR).isOdd = true := hrepR_odd y hyR
                    have hcEq : (repR y hyR).cEnd = sv.cT G t := by simpa [cR, dite_eq_left hyR] using hcy
                    have hSyncY := hrepSync (HOf y) (hHOfSpec y hyR).1 y (hHOfSpec y hyR).2.1
                    have hPinNone := hC2spec _ (hrdMem (HOf y) (hHOfSpec y hyR).1 y (hHOfSpec y hyR).2.1) t ((htListMem t).mpr htT)
                      (mem_filter.mp hyR).1 (hRprops y hyR).1 (hSyncY.2.2.1.symm.trans hOdd) htX2 hND (hSyncY.2.2.2.2.2.symm.trans hcEq)
                    have hDeg2Sp := twoHelpers_deg2_step_fn_spec G (hB := hB) sv hval hSync hd (hHOfSpec y hyR).1 (repR y hyR) hSyncY
                      (mem_filter.mp hyR).1 (hRprops y hyR).1 hOdd htT htX2 hND hcEq
                    rw [hPinNone] at hDeg2Sp
                    rwa [hHy] at hDeg2Sp
                  by_cases htX3 : 3 ≤ degIn G sv.X0 t
                  · -- `(deg_X, deg_B) = (3, 0)`: BOTH helpers requested, BOTH unshared → `credit t ≥ 4 ≥ 2 * k t`!
                    have htIso : degIn G sv.B t = 0 := by omega
                    have hAllDom : ∀ H ∈ sv.env.Hs, t ∈ reqDom H := fun H hH => by
                      have hLe := single_le_sum (f := fun H' => degIn G (colorClassOn sv.U0 sv.env.c H') t - 1) (fun _ _ => Nat.zero_le _) hH
                      have h1 := hHitHs H hH; exact mem_filter.mpr ⟨htD, by omega⟩
                    have hNoD : ∀ w ∈ sv.D, ¬ G.Adj t w := fun w hw htw => by
                      have hpos : 1 ≤ degIn G sv.B t := card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨sv.exh.hDsub hw, htw⟩⟩; omega
                    have h4 : 4 ≤ credit t := by
                      calc 4 = 2 * h := by omega
                        _ = ∑ _H ∈ sv.env.Hs, 2 := by simp [h, Nat.mul_comm]
                        _ ≤ ∑ H ∈ sv.env.Hs, alloc2 H t := sum_le_sum fun H hH => hAlloc2T_unsh H hH t (hAllDom H hH) hNoD
                    omega
                  · -- `deg_X(t) = 2`, so `deg_B(t) ∈ {0, 1}`!
                    have htXeq2 : degIn G sv.X0 t = 2 := by omega
                    by_cases htB0 : degIn G sv.B t = 0
                    · -- `(2, 0)`: `N_B(t) = ∅ ⊆ sv.D`, so `k t ≤ 1`; and at least `1` helper requested (unshared), so `credit t ≥ 2`!
                      have hkt1 : k t ≤ 1 := by
                        have := hktBoundIfNbrD fun w hw htw => by
                          have hpos : 1 ≤ degIn G sv.B t := card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hw, htw⟩⟩; omega
                        omega
                      have hExDom : ∃ H ∈ sv.env.Hs, t ∈ reqDom H := by
                        by_contra hNone; push Not at hNone
                        have h2 : h ≤ ∑ H ∈ sv.env.Hs, (degIn G (colorClassOn sv.U0 sv.env.c H) t - 1) := by
                          calc h = ∑ _H ∈ sv.env.Hs, 1 := by simp [h]
                            _ ≤ _ := sum_le_sum fun H hH => by
                                have h1 := hHitHs H hH
                                have hne1 : degIn G (colorClassOn sv.U0 sv.env.c H) t ≠ 1 := fun e => hNone H hH (mem_filter.mpr ⟨htD, e⟩)
                                omega
                        omega
                      obtain ⟨H1, hH1, htDom1⟩ := hExDom
                      have hNoD : ∀ w ∈ sv.D, ¬ G.Adj t w := fun w hw htw => by
                        have hpos : 1 ≤ degIn G sv.B t := card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨sv.exh.hDsub hw, htw⟩⟩; omega
                      have h2 : 2 ≤ credit t := (hAlloc2T_unsh H1 hH1 t htDom1 hNoD).trans
                        (single_le_sum (f := fun H' => alloc2 H' t) (fun _ _ => Nat.zero_le _) hH1)
                      omega
                    · -- `(2, 1)`: BOTH helpers requested!
                      have htB1 : degIn G sv.B t = 1 := by omega
                      have hAllDom : ∀ H ∈ sv.env.Hs, t ∈ reqDom H := fun H hH => by
                        have hLe := single_le_sum (f := fun H' => degIn G (colorClassOn sv.U0 sv.env.c H') t - 1) (fun _ _ => Nat.zero_le _) hH
                        have h1 := hHitHs H hH; exact mem_filter.mpr ⟨htD, by omega⟩
                      by_cases hND : ∀ w ∈ sv.B, G.Adj t w → w ∈ sv.D
                      · have hkt1 : k t ≤ 1 := by have := hktBoundIfNbrD hND; omega
                        have h2 : 2 ≤ credit t := by
                          calc 2 = h := hh2.symm
                            _ = ∑ _H ∈ sv.env.Hs, 1 := by simp [h]
                            _ ≤ ∑ H ∈ sv.env.Hs, alloc2 H t := sum_le_sum fun H hH => hAlloc2T_deg1 H hH t (hAllDom H hH) htT htB1
                        omega
                      · push Not at hND; obtain ⟨w0, hw0B, htw0, hw0NotD⟩ := hND
                        have hNoD : ∀ w ∈ sv.D, ¬ G.Adj t w := fun w hw htw => by
                          have hle1 : (nbrsIn G sv.B t).card ≤ 1 := by change degIn G sv.B t ≤ 1; omega
                          have hwEq : w = w0 := card_le_one.mp hle1
                            w ((mem_nbrsIn G).mpr ⟨sv.exh.hDsub hw, htw⟩) w0 ((mem_nbrsIn G).mpr ⟨hw0B, htw0⟩)
                          exact hw0NotD (hwEq ▸ hw)
                        have h4 : 4 ≤ credit t := by
                          calc 4 = 2 * h := by omega
                            _ = ∑ _H ∈ sv.env.Hs, 2 := by simp [h, Nat.mul_comm]
                            _ ≤ ∑ H ∈ sv.env.Hs, alloc2 H t := sum_le_sum fun H hH => hAlloc2T_unsh H hH t (hAllDom H hH) hNoD
                        omega
                · -- **Case 2: `deg_X(t) = 1`**!
                  have htX1 : degIn G sv.X0 t = 1 := by omega
                  by_cases hktPos : 1 ≤ k t
                  · -- **Subcase 2A: `1 ≤ k t`** (`transfer t u = 0` for all `u`!)
                    have hOut0 : ∑ u ∈ sv.T, transfer t u = 0 :=
                      sum_eq_zero fun u _ => by simp only [transfer]; split_ifs with hcond <;> omega
                    rw [hOut0, add_zero]
                    obtain ⟨H, hH, _, _, _, _, _, htB1, _, htOth1, hkt1, u, huB, huNbr, huX1, huNbrX1⟩ :=
                      hDeg1Data t htT htX1 hktPos
                    -- `t` requests the OTHER helper `H2 ∈ sv.env.Hs.erase H`!
                    have hErCard : (sv.env.Hs.erase H).card = 1 := by rw [card_erase_of_mem hH]; omega
                    obtain ⟨H2, hH2Eq⟩ := card_eq_one.mp hErCard
                    have hH2Er : H2 ∈ sv.env.Hs.erase H := hH2Eq.symm ▸ mem_singleton_self H2
                    have hH2 : H2 ∈ sv.env.Hs := mem_of_mem_erase hH2Er
                    have htDom2 : t ∈ reqDom H2 := mem_filter.mpr ⟨htD, htOth1 H2 hH2Er⟩
                    have htuAdj : G.Adj t u := ((mem_nbrsIn G).mp (huNbr.symm ▸ mem_singleton_self u)).2
                    by_cases huD : u ∈ sv.D
                    · -- `u ∈ sv.D`, and `deg_X(u) = 1`, so `u ∈ sv.T`!
                      have huT : u ∈ sv.T := mem_sdiff.mpr ⟨huD, fun huY => by
                        have h2X : 2 ≤ degIn G sv.X0 u := (mem_filter.mp huY).2.trans (degIn_mono G sv.exh.hCsub u)
                        omega⟩
                      have hcr1 : 1 ≤ credit t := (hAlloc2T_deg1 H2 hH2 t htDom2 htT htB1).trans
                        (single_le_sum (f := fun H' => alloc2 H' t) (fun _ _ => Nat.zero_le _) hH2)
                      -- Prove `transfer u t = 1`!
                      have huBge1 : 1 ≤ degIn G sv.B u := card_pos.mpr ⟨t, (mem_nbrsIn G).mpr ⟨htB, htuAdj.symm⟩⟩
                      have huBle2 := degB_le_two_of_saved G sv hd huB
                      have hku0 : k u = 0 := by
                        by_cases huB1 : degIn G sv.B u = 1
                        · exact hIsoEdgeNotBoth t htT u huT (G.ne_of_adj htuAdj) htuAdj htB1 huB1 htX1 huX1 hktPos
                        · by_contra hkuNe
                          obtain ⟨_, _, _, _, _, _, _, huB1', _⟩ := hDeg1Data u huT huX1 (by omega)
                          omega
                      have htrUT : transfer u t = 1 := by
                        simp only [transfer]
                        have hcond : G.Adj u t ∧ degIn G sv.X0 t = 1 ∧ degIn G sv.B t = 1 ∧ 1 ≤ k t ∧
                            degIn G sv.X0 u = 1 ∧ k u = 0 ∧
                            ((degIn G sv.B u = 2 ∧ ∀ y ∈ sv.Y, ¬ G.Adj u y) ∨ degIn G sv.B u = 1) := by
                          refine ⟨htuAdj.symm, htX1, htB1, hktPos, huX1, hku0, ?_⟩
                          by_cases huB1 : degIn G sv.B u = 1
                          · exact Or.inr huB1
                          · left; refine ⟨by omega, fun y hyY huy => ?_⟩
                            have h1 := huNbrX1 y (sv.exh.hDsub (mem_filter.mp hyY).1) huy
                            have h2 : 2 ≤ degIn G sv.X0 y := (mem_filter.mp hyY).2.trans (degIn_mono G sv.exh.hCsub y)
                            omega
                        simp [hcond]
                      have hIn1 : 1 ≤ ∑ v ∈ sv.T, transfer v t :=
                        htrUT ▸ single_le_sum (f := fun v => transfer v t) (fun _ _ => Nat.zero_le _) huT
                      omega
                    · -- `u ∉ sv.D`: `t` has NO neighbor in `sv.D`, so `r(H2, t)` is UNSHARED → `credit t ≥ 2`!
                      have hNoD : ∀ w ∈ sv.D, ¬ G.Adj t w := fun w hw htw =>
                        huD ((mem_singleton.mp (huNbr ▸ (mem_nbrsIn G).mpr ⟨sv.exh.hDsub hw, htw⟩)) ▸ hw)
                      have h2 : 2 ≤ credit t := (hAlloc2T_unsh H2 hH2 t htDom2 hNoD).trans
                        (single_le_sum (f := fun H' => alloc2 H' t) (fun _ _ => Nat.zero_le _) hH2)
                      omega
                  · -- **Subcase 2B: `k t = 0`**! Prove `∑ u ∈ sv.T, transfer t u ≤ credit t`!
                    have hkt0 : k t = 0 := by omega
                    rw [hkt0, Nat.mul_zero, zero_add]
                    have hOutLe : ∑ u ∈ sv.T, transfer t u ≤ credit t := by
                      by_cases hDeg2NoY : degIn G sv.B t = 2 ∧ ∀ y ∈ sv.Y, ¬ G.Adj t y
                      · -- Internal vertex (`deg_B = 2`, no `Y`-neighbor): BOTH helpers requested → `credit t ≥ 2`!
                        have hAllDom : ∀ H ∈ sv.env.Hs, t ∈ reqDom H := fun H hH => by
                          have hLe := single_le_sum (f := fun H' => degIn G (colorClassOn sv.U0 sv.env.c H') t - 1) (fun _ _ => Nat.zero_le _) hH
                          have h1 := hHitHs H hH; exact mem_filter.mpr ⟨htD, by omega⟩
                        have h2 : 2 ≤ credit t := by
                          calc 2 = h := hh2.symm
                            _ = ∑ _H ∈ sv.env.Hs, 1 := by simp [h]
                            _ ≤ ∑ H ∈ sv.env.Hs, alloc2 H t := sum_le_sum fun H hH => hAlloc2T_noY H hH t (hAllDom H hH) htT hDeg2NoY.2
                        have hOutLe2 : ∑ u ∈ sv.T, transfer t u ≤ 2 := by
                          calc ∑ u ∈ sv.T, transfer t u
                              ≤ ∑ u ∈ sv.T, (if G.Adj t u then 1 else 0) := sum_le_sum fun u _ => by
                                  by_cases hA : G.Adj t u
                                  · simp only [transfer, hA, ite_true]; split_ifs <;> omega
                                  · simp only [transfer, hA, false_and, ite_false]; omega
                            _ = (sv.T.filter (G.Adj t)).card := by simp [sum_boole]
                            _ ≤ degIn G sv.B t := card_le_card fun u hu =>
                                (mem_nbrsIn G).mpr ⟨sv.exh.hDsub (mem_sdiff.mp (mem_filter.mp hu).1).1, (mem_filter.mp hu).2⟩
                            _ = 2 := hDeg2NoY.1
                        omega
                      · by_cases htB1 : degIn G sv.B t = 1
                        · -- Degree-1 vertex (`deg_B = 1`): sends at most `1`, and ONLY if its unique neighbor `u` has `1 ≤ k u`!
                          by_cases hExU : ∃ u ∈ sv.T, transfer t u = 1
                          · obtain ⟨u, huT, htr1⟩ := hExU
                            have hcond : G.Adj t u ∧ degIn G sv.X0 u = 1 ∧ degIn G sv.B u = 1 ∧ 1 ≤ k u := by
                              simp only [transfer] at htr1; split_ifs at htr1 with hc; exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
                            have hOutLe1 : ∑ v ∈ sv.T, transfer t v ≤ 1 := by
                              calc ∑ v ∈ sv.T, transfer t v
                                  ≤ ∑ v ∈ sv.T, (if G.Adj t v then 1 else 0) := sum_le_sum fun v _ => by
                                      by_cases hA : G.Adj t v
                                      · simp only [transfer, hA, ite_true]; split_ifs <;> omega
                                      · simp only [transfer, hA, false_and, ite_false]; omega
                                _ = (sv.T.filter (G.Adj t)).card := by simp [sum_boole]
                                _ ≤ degIn G sv.B t := card_le_card fun v hv =>
                                    (mem_nbrsIn G).mpr ⟨sv.exh.hDsub (mem_sdiff.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
                                _ = 1 := htB1
                            -- Since `1 ≤ k u`, `u` is an endpoint of `rYu.K = {t, u}`, so `t` is ALSO an endpoint of `rYu.K`,
                            -- giving `deg_{H'}(t) = 1` for the other helper `H2`, hence `credit t ≥ 1`!
                            obtain ⟨Hu, hHu, yu, hyuR, hHyu, _, hpu', _, _, _, _, _, _, _, _⟩ := hDeg1Data u huT hcond.2.1 hcond.2.2.2
                            have hpu : G.Adj (repR yu hyuR).pEnd u := by simpa [pR, dite_eq_left hyuR] using hpu'
                            have hOddU : (repR yu hyuR).isOdd = true := hrepR_odd yu hyuR
                            obtain ⟨_, hKclB, _, _, hKendH, hKint2, _⟩ := oddStop_path_props G sv hd (repR yu hyuR) (hRprops yu hyuR).1 hOddU
                            have huInK : u ∈ (repR yu hyuR).K := by
                              have hOD := (repR yu hyuR).hOddData hOddU
                              have huNeYu : u ≠ yu := fun e => (mem_sdiff.mp huT).2 (e ▸ (mem_filter.mp hyuR).1)
                              have huO : u ∈ (sv.B ∪ contIns (repR yu hyuR).steps) \ deps yu (repR yu hyuR).steps :=
                                (mem_sdiff.mp (hOD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸
                                  mem_erase.mpr ⟨huNeYu, (mem_sdiff.mp huT).1⟩)).1
                              exact (mem_insert.mp (hOD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (mem_insert_self _ _) u (mem_insert_of_mem huO) hpu)).resolve_left
                                (G.ne_of_adj hpu).symm
                            have htInK : t ∈ (repR yu hyuR).K := hKclB u huInK t htB hcond.1.symm
                            have hptU : G.Adj (repR yu hyuR).pEnd t := by
                              by_contra hnot; have := hKint2 t htInK hnot; omega
                            have htOth1 := hHyu ▸ (hKendH t htInK hptU).2.2
                            have hErCard : (sv.env.Hs.erase Hu).card = 1 := by rw [card_erase_of_mem hHu]; omega
                            obtain ⟨H2, hH2Eq⟩ := card_eq_one.mp hErCard
                            have hH2Er : H2 ∈ sv.env.Hs.erase Hu := hH2Eq.symm ▸ mem_singleton_self H2
                            have htDom2 : t ∈ reqDom H2 := mem_filter.mpr ⟨htD, htOth1 H2 hH2Er⟩
                            have h1 : 1 ≤ credit t := (hAlloc2T_deg1 H2 (mem_of_mem_erase hH2Er) t htDom2 htT htB1).trans
                              (single_le_sum (f := fun H' => alloc2 H' t) (fun _ _ => Nat.zero_le _) (mem_of_mem_erase hH2Er))
                            omega
                          · have hOut0 : ∑ v ∈ sv.T, transfer t v = 0 := sum_eq_zero fun v hv => by
                              by_contra hne0
                              have htr1 : transfer t v = 1 := by simp only [transfer] at hne0 ⊢; split_ifs at hne0 ⊢ <;> omega
                              exact hExU ⟨v, hv, htr1⟩
                            omega
                        · have hOut0 : ∑ v ∈ sv.T, transfer t v = 0 := sum_eq_zero fun v _ => by
                            simp only [transfer]; split_ifs with hc
                            · rcases hc.2.2.2.2.2.2 with h1 | h2
                              · exact (hDeg2NoY h1).elim
                              · exact (htB1 h2).elim
                            · rfl
                          omega
                    omega
              -- Step 8c: Apply `FixedCounting.two_helpers` → `False`!
              rw [hh2] at hAgg2
              exact two_helpers sv.T k credit transfer sv.q sv.Z.card sv.Y.card R.card hYqz
                (by omega) hdem hpay

/-- Computable replay loop iterating `stepSavedTwo_fn` until a `PhaseExit` is reached. -/
def solveReplayTwo_loop (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2) :
    ℕ → SavedTwoData n r → PhaseExit n r
  | 0, sd => .equal sd.hs.c
  | fuel + 1, sd =>
    match stepSavedTwo_fn G s V A hB sd with
    | .exit ex => ex
    | .improve sd' => solveReplayTwo_loop s V A hB fuel sd'

/-- **Section 9.10 complete computable solver (`solveReplayTwo_fn`)**:
starting from any valid `hs : HelperState n r` (`b = 2, a ≥ 4`), closes the phase with 0 recursive calls! -/
def solveReplayTwo_fn (s : ℕ) (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (hs : HelperState n r) : PhaseExit n r :=
  match initSavedTwo_fn G s V A hB hs with
  | .inl ex => ex
  | .inr sd0 => solveReplayTwo_loop G s V A hB ((n + 1) ^ 2) sd0

theorem solveReplayTwo_fn_spec {V : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {hs : HelperState n r} (hval : hs.Valid G V A 2 s) (hd : ∀ x ∈ V, degIn G V x ≤ r) :
    (solveReplayTwo_fn G s V A hB hs).Valid G V A s := by
  have hinit := initSavedTwo_fn_spec G (hB := hB) hval hd
  unfold solveReplayTwo_fn
  cases hres : initSavedTwo_fn G s V A hB hs with
  | inl ex => rw [hres] at hinit; exact hinit
  | inr sd0 =>
    rw [hres] at hinit
    have hIdxLt : ∀ sd : SavedTwoData n r, sd.Valid G V A s →
        replayIndex n sd.m (sd.Y G).card < (n + 1) ^ 2 := by
      intro sd hsd
      obtain ⟨⟨sv, hSync⟩⟩ := sd.toSavedTwo hsd
      have hmLe : sd.m ≤ n := by
        have h1 := sv.exh.hq; have h2 : sv.B.card = 2 * s + 1 := sv.env.st.dcard
        have h3 : sv.B.card ≤ n := by simpa using card_le_univ sv.B
        unfold SavedTwoData.m; rw [← hSync.2.2.2.2.2.2.2.2.2.2]; omega
      unfold replayIndex
      have h1 := Nat.mul_le_mul_right (n + 1) hmLe
      rw [pow_two, Nat.succ_mul n (n + 1)]; omega
    have hLoop : ∀ (fuel : ℕ) (sd : SavedTwoData n r),
        sd.Valid G V A s →
        (n + 1) ^ 2 - replayIndex n sd.m (sd.Y G).card ≤ fuel →
        (solveReplayTwo_loop G s V A hB fuel sd).Valid G V A s := by
      intro fuel
      induction fuel with
      | zero =>
        intro sd hsd hfuel
        have hlt := hIdxLt sd hsd
        omega
      | succ fuel ih =>
        intro sd hsd hfuel
        have hst := stepSavedTwo_fn_spec G (hB := hB) hsd hd
        unfold solveReplayTwo_loop
        cases hstep : stepSavedTwo_fn G s V A hB sd with
        | exit ex => rw [hstep] at hst; exact hst
        | improve sd' =>
          rw [hstep] at hst
          have hlt' := hIdxLt sd' hst.1
          exact ih sd' hst.1 (by omega)
    exact hLoop ((n + 1) ^ 2) sd0 hinit (Nat.sub_le _ _)

end KKMS.FixedReplayTwo
