module

public import KKMS.FixedHelpers
public import KKMS.FixedCounting

@[expose] public section

/-! Section 9.8 (`sec:replay`, Lemma 9.9 `lem:replay`):
1. Bipartite-or-odd-cycle decomposition (`bipartite_or_oddCycle_insert`) & path-restricted vacancy
   shifts (`shiftVacancyToH_avoidX`, `exportMarkX_avoidH`).
2. Exact `b = 2` splice deletion schedule (`TwoItem`, `splicePair`, `TwoChain`, `exhaustTwo`,
   `SavedTwo`) and eq. (9.5) (`SavedTwo.capacity_bounds`).
3. Lemma 9.9 (`lem:replay`): schedule replay with disjoint isolated-edge replacements
   (`replayTwoChain`) and adoption / eq. (9.6) check (`testBipartiteReplay`). -/

namespace KKMS.FixedReplayCore

open SimpleGraph Finset FixedPhase LeafRouting AccessTree FixedOneInacc FixedBalance
  FixedChains FixedChainLoop FixedLocalEngine FixedLocalTest FixedHelpers FixedCounting

variable {n r s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-! ### 1. Bipartite-or-odd-cycle & path-shift helpers -/

lemma delChain_append {W I : Finset (Fin n)} {b : ℕ} {G0 G1 G2 : SimpleGraph (Fin n)}
    {D0 D1 D2 C0 C1 C2 : Finset (Fin n)} {recs1 recs2 : List (DelRec n)}
    (h1 : DelChainValid W I b G0 G1 D0 D1 C0 C1 recs1)
    (h2 : DelChainValid W I b G1 G2 D1 D2 C1 C2 recs2) :
    DelChainValid W I b G0 G2 D0 D2 C0 C2 (recs2 ++ recs1) := by
  induction recs2 generalizing G2 D2 C2 with
  | nil => obtain ⟨rfl, rfl, rfl⟩ := h2; exact h1
  | cons dr tl ih =>
    obtain ⟨hrec, rfl, rfl, rfl, htl⟩ := h2
    exact ⟨hrec, rfl, rfl, rfl, ih htl⟩

/-- Adding a vertex `x ∉ O` with `≤ 1` neighbor in bipartite `O` keeps `insert x O` bipartite. -/
lemma isBipartiteOn_insert_le_one {O : Finset (Fin n)} {x : Fin n}
    (hbip : IsBipartiteOn G O) (hdeg : degIn G O x ≤ 1) :
    IsBipartiteOn G (insert x O) := by
  obtain ⟨P, hPO, hPi, hQi⟩ := hbip
  by_cases hex : ∃ u ∈ O, G.Adj x u
  · obtain ⟨u, huO, hxu⟩ := hex
    have huniq : ∀ w ∈ O, G.Adj x w → w = u := fun w hw hxw =>
      card_le_one.mp hdeg w ((mem_nbrsIn G).mpr ⟨hw, hxw⟩) u ((mem_nbrsIn G).mpr ⟨huO, hxu⟩)
    by_cases huP : u ∈ P
    · refine ⟨P, Subset.trans hPO (subset_insert x O), hPi, ?_⟩
      intro a ha b hb hab
      obtain ⟨haI, haNotP⟩ := mem_sdiff.mp ha
      obtain ⟨hbI, hbNotP⟩ := mem_sdiff.mp hb
      rcases mem_insert.mp haI with rfl | haO <;> rcases mem_insert.mp hbI with rfl | hbO
      · exact G.loopless.irrefl _ hab
      · exact hbNotP (huniq b hbO hab ▸ huP)
      · exact haNotP (huniq a haO hab.symm ▸ huP)
      · exact hQi a (mem_sdiff.mpr ⟨haO, haNotP⟩) b (mem_sdiff.mpr ⟨hbO, hbNotP⟩) hab
    · refine ⟨insert x P, insert_subset_insert x hPO, ?_, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | haP <;> rcases mem_insert.mp hb with rfl | hbP
        · exact G.loopless.irrefl _ hab
        · exact huP (huniq b (hPO hbP) hab ▸ hbP)
        · exact huP (huniq a (hPO haP) hab.symm ▸ haP)
        · exact hPi a haP b hbP hab
      · intro a ha b hb hab
        obtain ⟨haI, haNot⟩ := mem_sdiff.mp ha
        obtain ⟨hbI, hbNot⟩ := mem_sdiff.mp hb
        have haO : a ∈ O := (mem_insert.mp haI).resolve_left (fun e => haNot (e ▸ mem_insert_self x P))
        have hbO : b ∈ O := (mem_insert.mp hbI).resolve_left (fun e => hbNot (e ▸ mem_insert_self x P))
        exact hQi a (mem_sdiff.mpr ⟨haO, fun h => haNot (mem_insert_of_mem h)⟩)
          b (mem_sdiff.mpr ⟨hbO, fun h => hbNot (mem_insert_of_mem h)⟩) hab
  · push Not at hex
    refine ⟨insert x P, insert_subset_insert x hPO, ?_, ?_⟩
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haP <;> rcases mem_insert.mp hb with rfl | hbP
      · exact G.loopless.irrefl _ hab
      · exact hex b (hPO hbP) hab
      · exact hex a (hPO haP) hab.symm
      · exact hPi a haP b hbP hab
    · intro a ha b hb hab
      obtain ⟨haI, haNot⟩ := mem_sdiff.mp ha
      obtain ⟨hbI, hbNot⟩ := mem_sdiff.mp hb
      have haO : a ∈ O := (mem_insert.mp haI).resolve_left (fun e => haNot (e ▸ mem_insert_self x P))
      have hbO : b ∈ O := (mem_insert.mp hbI).resolve_left (fun e => hbNot (e ▸ mem_insert_self x P))
      exact hQi a (mem_sdiff.mpr ⟨haO, fun h => haNot (mem_insert_of_mem h)⟩)
        b (mem_sdiff.mpr ⟨hbO, fun h => hbNot (mem_insert_of_mem h)⟩) hab

omit [DecidableRel G.Adj] in
lemma isBipartiteOn_subset {S T : Finset (Fin n)} (hST : S ⊆ T) (hbip : IsBipartiteOn G T) :
    IsBipartiteOn G S := by
  obtain ⟨P, _, hPi, hQi⟩ := hbip
  refine ⟨P ∩ S, inter_subset_right,
    fun x hx y hy => hPi x (mem_inter.mp hx).1 y (mem_inter.mp hy).1,
    fun x hx y hy => hQi x (mem_sdiff.mpr ⟨hST (mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩)⟩)
      y (mem_sdiff.mpr ⟨hST (mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hy).1⟩)⟩)⟩

omit [DecidableRel G.Adj] in
private lemma exists_simple_path_of_reach {O : Finset (Fin n)} {a b : Fin n}
    (hr : ReachIn G O a b) :
    ∃ ls : List (Fin n), ls.Nodup ∧ (∀ v ∈ ls, v ∈ O) ∧ ls.head? = some a ∧ ls.getLast? = some b ∧
      ∀ i (hi : i + 1 < ls.length), G.Adj ls[i] ls[i + 1] := by
  have hwalk : ∃ ls : List (Fin n), (∀ v ∈ ls, v ∈ O) ∧ ls.head? = some a ∧ ls.getLast? = some b ∧
      ∀ i (hi : i + 1 < ls.length), G.Adj ls[i] ls[i + 1] := by
    induction hr with
    | refl ha => exact ⟨[a], by simp [ha], rfl, rfl, fun i hi => by simp at hi⟩
    | @step x y hrx hyO hxy ih =>
      obtain ⟨ls, hmem, hhd, hlast, hadj⟩ := ih
      refine ⟨ls ++ [y], fun v hv => by
          rcases List.mem_append.mp hv with h1 | h2
          · exact hmem v h1
          · exact (List.mem_singleton.mp h2) ▸ hyO,
        by cases ls with
          | nil => simp at hhd
          | cons z tl => simpa using hhd,
        by simp, fun i hi => ?_⟩
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < ls.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact hadj i hlt
      · have hi_eq : i + 1 = ls.length := by omega
        have hlen_pos : 0 < ls.length := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hlast_eq : ls[i]'(by omega) = x := by
          have h1 : ls.getLast? = some (ls[ls.length - 1]'(by omega)) := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          have h2 := Option.some.inj (h1.symm.trans hlast)
          convert h2 using 2; omega
        have hy_eq : ([y] : List (Fin n))[i + 1 - ls.length]'(by simp; omega) = y := by
          have h0 : i + 1 - ls.length = 0 := by omega
          simp [h0]
        rw [hlast_eq, hy_eq]; exact hxy
  let P : ℕ → Prop := fun k => ∃ ls : List (Fin n), ls.length = k ∧
      (∀ v ∈ ls, v ∈ O) ∧ ls.head? = some a ∧ ls.getLast? = some b ∧
      ∀ i (hi : i + 1 < ls.length), G.Adj ls[i] ls[i + 1]
  have hexP : ∃ k, P k := by obtain ⟨ls, h1, h2, h3, h4⟩ := hwalk; exact ⟨ls.length, ls, rfl, h1, h2, h3, h4⟩
  classical
  let k0 := Nat.find hexP
  obtain ⟨ls0, hlen0, hmem0, hhd0, hlast0, hadj0⟩ := Nat.find_spec hexP
  refine ⟨ls0, ?_, hmem0, hhd0, hlast0, hadj0⟩
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hshort : ∀ (p q : ℕ) (hp : p < ls0.length) (hq : q < ls0.length), p < q → ls0[p] = ls0[q] → False := by
    intro p q hp hq hpq hpqEq
    let ls' := ls0.take p ++ ls0.drop q
    have hltLen : ls'.length < k0 := by
      have h1 : (ls0.take p).length = p := List.length_take_of_le (by omega)
      have h2 : (ls0.drop q).length = ls0.length - q := List.length_drop
      simp only [ls', List.length_append, h1, h2]; omega
    refine Nat.find_min hexP hltLen ⟨ls', rfl, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with h1 | h2
      · exact hmem0 v (List.mem_of_mem_take h1)
      · exact hmem0 v (List.mem_of_mem_drop h2)
    · cases p with
      | zero =>
        simp only [ls', List.take_zero, List.nil_append]
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega), List.getElem_drop]
        simp only [Nat.add_zero, ← hpqEq]
        cases ls0 with
        | nil => simp at hp
        | cons z tl => simpa using hhd0
      | succ p' =>
        cases ls0 with
        | nil => simp at hp
        | cons z tl => simpa [ls'] using hhd0
    · have hdropNe : ls0.drop q ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
      rw [show ls' = ls0.take p ++ ls0.drop q from rfl, List.getLast?_append_of_ne_nil _ hdropNe]
      have hgl : (ls0.drop q).getLast? = ls0.getLast? := by
        rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega),
          List.getElem_drop]
        congr 1; congr 1; simp; omega
      exact hgl.trans hlast0
    · intro idx hidx
      have htk : (ls0.take p).length = p := List.length_take_of_le (by omega)
      simp only [ls', List.length_append, htk, List.length_drop] at hidx
      by_cases h1 : idx + 1 < p
      · simp only [ls']
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take, List.getElem_take]
        exact hadj0 idx (by omega)
      · by_cases h2 : idx < p
        · simp only [ls']
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            List.getElem_take, List.getElem_drop]
          have h0 : idx + 1 - (ls0.take p).length = 0 := by omega
          simp only [h0, Nat.add_zero, ← hpqEq]
          convert hadj0 idx (by omega) using 2; omega
        · simp only [ls']
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_drop, List.getElem_drop]
          convert hadj0 (q + (idx - (ls0.take p).length)) (by omega) using 2; omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hshort i.1 j.1 i.2 j.2 hlt hij
  · exact hshort j.1 i.1 j.2 i.2 hgt hij.symm

set_option maxHeartbeats 1200000 in
/-- **Bipartite-or-odd-cycle decomposition**: adding a vertex `p ∉ O` to a bipartite max-degree-2
set `O` while keeping `Δ(insert p O) ≤ 2` EITHER preserves bipartiteness, OR produces a unique
2-regular odd cycle `Q = insert p K` where `K` is an even-order path component of `O` whose
endpoints `a ≠ b'` are the two neighbors of `p` in `O`. -/
theorem bipartite_or_oddCycle_insert {O : Finset (Fin n)} {p : Fin n}
    (hbip : IsBipartiteOn G O) (hpnot : p ∉ O)
    (hdeg : ∀ x ∈ insert p O, degIn G (insert p O) x ≤ 2) :
    IsBipartiteOn G (insert p O) ∨
    ∃ (K : Finset (Fin n)) (a b' : Fin n),
      K ⊆ O ∧ a ∈ K ∧ b' ∈ K ∧ a ≠ b' ∧
      nbrsIn G O p = {a, b'} ∧
      Even K.card ∧
      (∀ x ∈ K, ∀ y ∈ O, G.Adj x y → y ∈ K) ∧
      (∀ x ∈ K, ∀ y ∈ K, ReachIn G K x y) ∧
      (∀ x ∈ K, degIn G K x = if x = a ∨ x = b' then 1 else 2) ∧
      (∀ x ∈ insert p K, degIn G (insert p K) x = 2 ∧ degIn G (insert p O) x = 2) ∧
      (∀ x ∈ insert p K, ∀ y ∈ insert p O, G.Adj x y → y ∈ insert p K) := by
  by_cases hB : IsBipartiteOn G (insert p O)
  · exact Or.inl hB
  · right
    have hpdeg : degIn G O p ≤ 2 := by
      have h1 := hdeg p (mem_insert_self p O)
      have heq : nbrsIn G (insert p O) p = nbrsIn G O p := by
        ext z; simp only [mem_nbrsIn, mem_insert]
        exact ⟨fun ⟨h, hpz⟩ => ⟨h.resolve_left (fun e => G.ne_of_adj hpz e.symm), hpz⟩,
          fun ⟨hzO, hpz⟩ => ⟨Or.inr hzO, hpz⟩⟩
      unfold degIn at h1 ⊢; rwa [← heq]
    have hpdeg2 : degIn G O p = 2 := by
      by_contra hne
      exact hB (isBipartiteOn_insert_le_one G hbip (by omega))
    obtain ⟨a, b', habNe, hpnbr⟩ := card_eq_two.mp hpdeg2
    have haO : a ∈ O := ((mem_nbrsIn G).mp (hpnbr.symm ▸ mem_insert_self a {b'})).1
    have hpa : G.Adj p a := ((mem_nbrsIn G).mp (hpnbr.symm ▸ mem_insert_self a {b'})).2
    have hbO : b' ∈ O := ((mem_nbrsIn G).mp (hpnbr.symm ▸ mem_insert_of_mem (mem_singleton_self b'))).1
    have hpb : G.Adj p b' := ((mem_nbrsIn G).mp (hpnbr.symm ▸ mem_insert_of_mem (mem_singleton_self b'))).2
    obtain ⟨P, hPO, hPi, hQi⟩ := hbip
    have hopp : ∀ x ∈ O, ∀ y ∈ O, G.Adj x y → (x ∈ P ↔ y ∉ P) := fun x hx y hy hxy =>
      ⟨fun hxP hyP => hPi x hxP y hyP hxy,
       fun hyNot => by by_contra hxNot; exact hQi x (mem_sdiff.mpr ⟨hx, hxNot⟩) y (mem_sdiff.mpr ⟨hy, hyNot⟩) hxy⟩
    classical
    set K := O.filter (ReachIn G O a)
    have hKO : K ⊆ O := filter_subset _ _
    have hKclosed : ∀ x ∈ K, ∀ y ∈ O, G.Adj x y → y ∈ K := fun x hx y hy hxy =>
      mem_filter.mpr ⟨hy, ReachIn.step (mem_filter.mp hx).2 hy hxy⟩
    have haK : a ∈ K := mem_filter.mpr ⟨haO, ReachIn.refl haO⟩
    have hNotSameBip : ∀ P' ⊆ O, IsIndep G P' → IsIndep G (O \ P') → ¬ (a ∈ P' ↔ b' ∈ P') := by
      intro P' hP'O hP'i hQ'i hsame
      apply hB
      by_cases haP' : a ∈ P'
      · have hbP' : b' ∈ P' := hsame.mp haP'
        refine ⟨P', Subset.trans hP'O (subset_insert p O), hP'i, ?_⟩
        intro x hx y hy hxy
        obtain ⟨hxI, hxNot⟩ := mem_sdiff.mp hx
        obtain ⟨hyI, hyNot⟩ := mem_sdiff.mp hy
        rcases mem_insert.mp hxI with rfl | hxO <;> rcases mem_insert.mp hyI with rfl | hyO
        · exact G.loopless.irrefl _ hxy
        · have hyAB : y ∈ ({a, b'} : Finset (Fin n)) := hpnbr ▸ (mem_nbrsIn G).mpr ⟨hyO, hxy⟩
          rcases mem_insert.mp hyAB with rfl | h2; exact hyNot haP'; exact hyNot ((mem_singleton.mp h2) ▸ hbP')
        · have hxAB : x ∈ ({a, b'} : Finset (Fin n)) := hpnbr ▸ (mem_nbrsIn G).mpr ⟨hxO, hxy.symm⟩
          rcases mem_insert.mp hxAB with rfl | h2; exact hxNot haP'; exact hxNot ((mem_singleton.mp h2) ▸ hbP')
        · exact hQ'i x (mem_sdiff.mpr ⟨hxO, hxNot⟩) y (mem_sdiff.mpr ⟨hyO, hyNot⟩) hxy
      · have hbNotP' : b' ∉ P' := fun h => haP' (hsame.mpr h)
        refine ⟨insert p P', insert_subset_insert p hP'O, ?_, ?_⟩
        · intro x hx y hy hxy
          rcases mem_insert.mp hx with rfl | hxP' <;> rcases mem_insert.mp hy with rfl | hyP'
          · exact G.loopless.irrefl _ hxy
          · have hyAB : y ∈ ({a, b'} : Finset (Fin n)) := hpnbr ▸ (mem_nbrsIn G).mpr ⟨hP'O hyP', hxy⟩
            rcases mem_insert.mp hyAB with rfl | h2; exact haP' hyP'; exact hbNotP' ((mem_singleton.mp h2) ▸ hyP')
          · have hxAB : x ∈ ({a, b'} : Finset (Fin n)) := hpnbr ▸ (mem_nbrsIn G).mpr ⟨hP'O hxP', hxy.symm⟩
            rcases mem_insert.mp hxAB with rfl | h2; exact haP' hxP'; exact hbNotP' ((mem_singleton.mp h2) ▸ hxP')
          · exact hP'i x hxP' y hyP' hxy
        · intro x hx y hy hxy
          obtain ⟨hxI, hxNot⟩ := mem_sdiff.mp hx
          obtain ⟨hyI, hyNot⟩ := mem_sdiff.mp hy
          have hxO : x ∈ O := (mem_insert.mp hxI).resolve_left (fun e => hxNot (e ▸ mem_insert_self p P'))
          have hyO : y ∈ O := (mem_insert.mp hyI).resolve_left (fun e => hyNot (e ▸ mem_insert_self p P'))
          exact hQ'i x (mem_sdiff.mpr ⟨hxO, fun h => hxNot (mem_insert_of_mem h)⟩)
            y (mem_sdiff.mpr ⟨hyO, fun h => hyNot (mem_insert_of_mem h)⟩) hxy
    have hbK : b' ∈ K := by
      by_contra hbNotK
      by_cases hsame : a ∈ P ↔ b' ∈ P
      · exact hNotSameBip P hPO hPi hQi hsame
      · let P' := (P \ K) ∪ (K \ P)
        refine hNotSameBip P' (union_subset (Subset.trans sdiff_subset hPO) (Subset.trans sdiff_subset hKO)) ?_ ?_ ?_
        · intro x hx y hy hxy
          rcases mem_union.mp hx with hx1 | hx2 <;> rcases mem_union.mp hy with hy1 | hy2
          · exact hPi x (mem_sdiff.mp hx1).1 y (mem_sdiff.mp hy1).1 hxy
          · exact (mem_sdiff.mp hx1).2 (hKclosed y (mem_sdiff.mp hy2).1 x (hPO (mem_sdiff.mp hx1).1) hxy.symm)
          · exact (mem_sdiff.mp hy1).2 (hKclosed x (mem_sdiff.mp hx2).1 y (hPO (mem_sdiff.mp hy1).1) hxy)
          · exact hQi x (mem_sdiff.mpr ⟨hKO (mem_sdiff.mp hx2).1, (mem_sdiff.mp hx2).2⟩)
              y (mem_sdiff.mpr ⟨hKO (mem_sdiff.mp hy2).1, (mem_sdiff.mp hy2).2⟩) hxy
        · intro x hx y hy hxy
          obtain ⟨hxO, hxNot⟩ := mem_sdiff.mp hx
          obtain ⟨hyO, hyNot⟩ := mem_sdiff.mp hy
          by_cases hxK : x ∈ K
          · have hyK : y ∈ K := hKclosed x hxK y hyO hxy
            have hxP : x ∈ P := by by_contra h; exact hxNot (mem_union_right _ (mem_sdiff.mpr ⟨hxK, h⟩))
            have hyP : y ∈ P := by by_contra h; exact hyNot (mem_union_right _ (mem_sdiff.mpr ⟨hyK, h⟩))
            exact hPi x hxP y hyP hxy
          · have hyNotK : y ∉ K := fun hyK => hxK (hKclosed y hyK x hxO hxy.symm)
            have hxNotP : x ∉ P := fun h => hxNot (mem_union_left _ (mem_sdiff.mpr ⟨h, hxK⟩))
            have hyNotP : y ∉ P := fun h => hyNot (mem_union_left _ (mem_sdiff.mpr ⟨h, hyNotK⟩))
            exact hQi x (mem_sdiff.mpr ⟨hxO, hxNotP⟩) y (mem_sdiff.mpr ⟨hyO, hyNotP⟩) hxy
        · simp only [P', mem_union, mem_sdiff, haK, hbNotK, not_true_eq_false, and_false, false_or,
            not_false_eq_true, and_true, false_and, or_false]
          tauto
    have haOppB : a ∈ P ↔ b' ∉ P := by
      have := hNotSameBip P hPO hPi hQi; tauto
    have hdegO_le1 : ∀ u ∈ ({a, b'} : Finset (Fin n)), degIn G O u ≤ 1 := fun u hu => by
      have huO : u ∈ O := by rcases mem_insert.mp hu with rfl | h; exact haO; exact (mem_singleton.mp h) ▸ hbO
      have hpu : G.Adj u p := by
        rcases mem_insert.mp hu with rfl | h; exact hpa.symm; exact (mem_singleton.mp h) ▸ hpb.symm
      have hsub : insert p (nbrsIn G O u) ⊆ nbrsIn G (insert p O) u := by
        intro z hz; rcases mem_insert.mp hz with hzp | hzO
        · rw [hzp]; exact (mem_nbrsIn G).mpr ⟨mem_insert_self p O, hpu⟩
        · exact (mem_nbrsIn G).mpr ⟨mem_insert_of_mem ((mem_nbrsIn G).mp hzO).1, ((mem_nbrsIn G).mp hzO).2⟩
      have hpnotN : p ∉ nbrsIn G O u := fun h => hpnot ((mem_nbrsIn G).mp h).1
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem hpnotN] at h1
      have h2 := hdeg u (mem_insert_of_mem huO)
      unfold degIn at h2 ⊢; omega
    obtain ⟨ls, hnodup, hlsO, hhd, hlast, hadj⟩ := exists_simple_path_of_reach G (mem_filter.mp hbK).2
    have hlen2 : 2 ≤ ls.length := by
      cases ls with
      | nil => simp at hhd
      | cons x tl =>
        cases tl with
        | nil => simp at hhd hlast; exact (habNe (hhd.symm.trans hlast)).elim
        | cons _ _ => simp
    have hls0 : ls[0]'(by omega) = a := by
      cases ls with | nil => simp at hhd | cons z tl => simpa using hhd
    have hlsEnd : ls[ls.length - 1]'(by omega) = b' := by
      have h1 : ls.getLast? = some (ls[ls.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      exact Option.some.inj (h1.symm.trans hlast)
    have hlsDegIn : ∀ i (hi : i < ls.length),
        (if i = 0 ∨ i = ls.length - 1 then 1 else 2) ≤ degIn G ls.toFinset ls[i] := by
      intro i hi
      by_cases hi0 : i = 0
      · subst i; rw [ite_eq_left (Or.inl rfl)]
        exact card_pos.mpr ⟨ls[1]'(by omega), (mem_nbrsIn G).mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hadj 0 (by omega)⟩⟩
      · by_cases hiE : i = ls.length - 1
        · rw [ite_eq_left (Or.inr hiE)]
          have hstep : G.Adj (ls[i - 1]'(by omega)) ls[i] := by convert hadj (i - 1) (by omega) using 2; omega
          exact card_pos.mpr ⟨ls[i - 1]'(by omega), (mem_nbrsIn G).mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hstep.symm⟩⟩
        · rw [ite_eq_right (by tauto)]
          have hprev : G.Adj (ls[i - 1]'(by omega)) ls[i] := by convert hadj (i - 1) (by omega) using 2; omega
          have hnext := hadj i (by omega)
          have hne : ls[i - 1]'(by omega) ≠ ls[i + 1]'(by omega) := fun e => by
            have := (List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) e
            have := congrArg Fin.val this; dsimp only at this; omega
          have hpair : ({ls[i - 1]'(by omega), ls[i + 1]'(by omega)} : Finset (Fin n)) ⊆ nbrsIn G ls.toFinset ls[i] :=
            insert_subset ((mem_nbrsIn G).mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hprev.symm⟩)
              (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hnext⟩))
          have h1 := card_le_card hpair; rwa [card_pair hne] at h1
    have hlsClosed : ∀ x ∈ ls.toFinset, ∀ y ∈ O, G.Adj x y → y ∈ ls.toFinset := by
      intro x hx y hyO hxy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
      by_contra hynot
      have hsub : insert y (nbrsIn G ls.toFinset ls[i]) ⊆ nbrsIn G O ls[i] := by
        intro z hz; rcases mem_insert.mp hz with rfl | hzL
        · exact (mem_nbrsIn G).mpr ⟨hyO, hxy⟩
        · exact (mem_nbrsIn G).mpr ⟨hlsO z (List.mem_toFinset.mp ((mem_nbrsIn G).mp hzL).1), ((mem_nbrsIn G).mp hzL).2⟩
      have hynotN : y ∉ nbrsIn G ls.toFinset ls[i] := fun h => hynot ((mem_nbrsIn G).mp h).1
      have h1 := card_le_card hsub; rw [card_insert_of_notMem hynotN] at h1
      have hlo := hlsDegIn i hi
      by_cases hi0 : i = 0
      · subst i; rw [ite_eq_left (Or.inl rfl)] at hlo
        have hhi := hdegO_le1 a (mem_insert_self a _); rw [← hls0] at hhi; unfold degIn at hlo hhi; omega
      · by_cases hiE : i = ls.length - 1
        · rw [ite_eq_left (Or.inr hiE)] at hlo
          have hhi := hdegO_le1 b' (mem_insert_of_mem (mem_singleton_self b'))
          have hbi : ls[i] = b' := by convert hlsEnd using 2
          rw [← hbi] at hhi; unfold degIn at hlo hhi; omega
        · rw [ite_eq_right (by tauto)] at hlo
          have hhi : degIn G O ls[i] ≤ 2 := (degIn_mono G (subset_insert p O) _).trans (hdeg _ (mem_insert_of_mem (hlsO _ (List.getElem_mem hi))))
          unfold degIn at hlo hhi; omega
    have hKeq : K = ls.toFinset := by
      apply Subset.antisymm
      · intro x hx
        have hstay : ∀ u v, ReachIn G O u v → u ∈ ls.toFinset → v ∈ ls.toFinset := by
          intro u v hr; induction hr with
          | refl _ => exact id
          | @step w z _ hzO hwz ih => intro hu; exact hlsClosed w (ih hu) z hzO hwz
        exact hstay a x (mem_filter.mp hx).2 (List.mem_toFinset.mpr (hls0 ▸ List.getElem_mem (by omega)))
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
        have hreach : ∀ j (hj : j < ls.length), ReachIn G O a ls[j] := by
          intro j; induction j with
          | zero => intro _; rw [hls0]; exact ReachIn.refl haO
          | succ j ih => intro hj; exact ReachIn.step (ih (by omega)) (hlsO _ (List.getElem_mem hj)) (hadj j hj)
        exact mem_filter.mpr ⟨hlsO _ (List.getElem_mem hi), hreach i hi⟩
    have hpar : ∀ i (hi : i < ls.length), ls[i] ∈ P ↔ (if i % 2 = 0 then a ∈ P else a ∉ P) := by
      intro i; induction i with
      | zero => intro _; simp [hls0]
      | succ i ih =>
        intro hi
        have hstep := hopp ls[i] (hlsO _ (List.getElem_mem (by omega))) ls[i + 1] (hlsO _ (List.getElem_mem hi)) (hadj i hi)
        have hprev := ih (by omega)
        by_cases hmod : i % 2 = 0
        · have hmod' : (i + 1) % 2 ≠ 0 := by omega
          rw [ite_eq_left hmod] at hprev; rw [ite_eq_right hmod']; tauto
        · have hmod' : (i + 1) % 2 = 0 := by omega
          rw [ite_eq_right hmod] at hprev; rw [ite_eq_left hmod']; tauto
    have hKeven : Even K.card := by
      rw [hKeq, List.toFinset_card_of_nodup hnodup]
      have hend := hpar (ls.length - 1) (by omega)
      rw [hlsEnd] at hend
      have hodd : (ls.length - 1) % 2 ≠ 0 := by
        intro hev; rw [ite_eq_left hev] at hend; tauto
      exact ⟨ls.length / 2, by omega⟩
    have hKconn : ∀ x ∈ K, ∀ y ∈ K, ReachIn G K x y := by
      have hreachA : ∀ i (hi : i < ls.length), ReachIn G K a ls[i] := by
        intro i; induction i with
        | zero => intro _; rw [hls0]; exact ReachIn.refl haK
        | succ i ih =>
          intro hi
          exact ReachIn.step (ih (by omega)) (hKeq ▸ List.mem_toFinset.mpr (List.getElem_mem hi)) (hadj i hi)
      have hRtrans : ∀ {u v w : Fin n}, ReachIn G K u v → ReachIn G K v w → ReachIn G K u w := by
        intro u v w h1 h2; induction h2 with
        | refl _ => exact h1
        | step _ hz hadj ih => exact ReachIn.step ih hz hadj
      have hRsymm : ∀ {u v : Fin n}, ReachIn G K u v → ReachIn G K v u := by
        intro u v hr; induction hr with
        | refl h => exact ReachIn.refl h
        | @step x y hrx hy hxy ih =>
          have hx : x ∈ K := by cases hrx with | refl h => exact h | step _ h _ => exact h
          exact hRtrans (ReachIn.step (ReachIn.refl hy) hx hxy.symm) ih
      intro x hx y hy
      obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hKeq ▸ hx))
      obtain ⟨iy, hiy, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hKeq ▸ hy))
      exact hRtrans (hRsymm (hreachA ix hix)) (hreachA iy hiy)
    have hKdeg : ∀ x ∈ K, degIn G K x = if x = a ∨ x = b' then 1 else 2 := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hKeq ▸ hx))
      have hlo := hlsDegIn i hi
      rw [← hKeq] at hlo
      have h0iff : i = 0 ↔ ls[i] = a := by
        constructor
        · rintro rfl; exact hls0
        · intro heq; rw [← hls0] at heq
          have := (List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨0, by omega⟩) heq
          exact congrArg Fin.val this
      have hEiff : i = ls.length - 1 ↔ ls[i] = b' := by
        constructor
        · intro h; convert hlsEnd using 2
        · intro heq; rw [← hlsEnd] at heq
          have := (List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨ls.length - 1, by omega⟩) heq
          exact congrArg Fin.val this
      by_cases hcond : ls[i] = a ∨ ls[i] = b'
      · rw [ite_eq_left hcond]
        have hcond' : i = 0 ∨ i = ls.length - 1 := by rcases hcond with h | h; exact Or.inl (h0iff.mpr h); exact Or.inr (hEiff.mpr h)
        rw [ite_eq_left hcond'] at hlo
        have hhi : degIn G K ls[i] ≤ 1 := (degIn_mono G hKO _).trans (hdegO_le1 ls[i] (by rcases hcond with h | h <;> simp [h]))
        omega
      · rw [ite_eq_right hcond]
        have hcond' : ¬ (i = 0 ∨ i = ls.length - 1) := by intro h; rcases h with h | h; exact hcond (Or.inl (h0iff.mp h)); exact hcond (Or.inr (hEiff.mp h))
        rw [ite_eq_right hcond'] at hlo
        have hhi : degIn G K ls[i] ≤ 2 := (degIn_mono G (Subset.trans hKO (subset_insert p O)) _).trans (hdeg _ (mem_insert_of_mem (hKO hx)))
        omega
    have hQdeg : ∀ x ∈ insert p K, degIn G (insert p K) x = 2 ∧ degIn G (insert p O) x = 2 := by
      intro x hx
      rcases mem_insert.mp hx with hxp | hxK
      · rw [hxp]
        have heq1 : nbrsIn G (insert p K) p = {a, b'} := by
          ext z; simp only [mem_nbrsIn, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hzp | hzK, hpz⟩
            · exact (G.loopless.irrefl _ (hzp ▸ hpz)).elim
            · have := hpnbr ▸ (mem_nbrsIn G).mpr ⟨hKO hzK, hpz⟩; simpa using this
          · rintro (rfl | rfl); exact ⟨Or.inr haK, hpa⟩; exact ⟨Or.inr hbK, hpb⟩
        have heq2 : nbrsIn G (insert p O) p = {a, b'} := by
          ext z; simp only [mem_nbrsIn, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hzp | hzO, hpz⟩
            · exact (G.loopless.irrefl _ (hzp ▸ hpz)).elim
            · have := hpnbr ▸ (mem_nbrsIn G).mpr ⟨hzO, hpz⟩; simpa using this
          · rintro (rfl | rfl); exact ⟨Or.inr haO, hpa⟩; exact ⟨Or.inr hbO, hpb⟩
        unfold degIn; rw [heq1, heq2, card_pair habNe]; exact ⟨rfl, rfl⟩
      · have hle : degIn G (insert p O) x ≤ 2 := hdeg x (mem_insert_of_mem (hKO hxK))
        have hmono : degIn G (insert p K) x ≤ degIn G (insert p O) x := degIn_mono G (insert_subset_insert p hKO) x
        have hge : 2 ≤ degIn G (insert p K) x := by
          by_cases hab : x = a ∨ x = b'
          · have hpx : G.Adj x p := by rcases hab with rfl | rfl; exact hpa.symm; exact hpb.symm
            have hsub : insert p (nbrsIn G K x) ⊆ nbrsIn G (insert p K) x := by
              intro z hz; rcases mem_insert.mp hz with hzp | hzK
              · rw [hzp]; exact (mem_nbrsIn G).mpr ⟨mem_insert_self p K, hpx⟩
              · exact (mem_nbrsIn G).mpr ⟨mem_insert_of_mem ((mem_nbrsIn G).mp hzK).1, ((mem_nbrsIn G).mp hzK).2⟩
            have hpnotK : p ∉ nbrsIn G K x := fun h => hpnot (hKO ((mem_nbrsIn G).mp h).1)
            have h1 := card_le_card hsub; rw [card_insert_of_notMem hpnotK] at h1
            have h2 := hKdeg x hxK; rw [ite_eq_left hab] at h2; unfold degIn at h2 ⊢; omega
          · have h2 := hKdeg x hxK; rw [ite_eq_right hab] at h2
            exact h2 ▸ degIn_mono G (subset_insert p K) x
        omega
    have hQclosed : ∀ x ∈ insert p K, ∀ y ∈ insert p O, G.Adj x y → y ∈ insert p K := by
      intro x hx y hy hxy
      rcases mem_insert.mp hy with hyp | hyO
      · rw [hyp]; exact mem_insert_self p K
      · rcases mem_insert.mp hx with hxp | hxK
        · rw [hxp] at hxy
          have hyAB : y ∈ ({a, b'} : Finset (Fin n)) := hpnbr ▸ (mem_nbrsIn G).mpr ⟨hyO, hxy⟩
          rcases mem_insert.mp hyAB with rfl | h2
          · exact mem_insert_of_mem haK
          · exact mem_insert_of_mem ((mem_singleton.mp h2) ▸ hbK)
        · exact mem_insert_of_mem (hKclosed x hxK y hyO hxy)
    exact ⟨K, a, b', hKO, haK, hbK, habNe, hpnbr, hKeven, hKclosed, hKconn, hKdeg, hQdeg, hQclosed⟩

def treePath (t : Tree r) (S : Fin r) : ℕ → Fin r → Finset (Fin r)
  | 0, z => {z}
  | fuel + 1, z => if z = S then {S} else insert z (treePath t S fuel (t.parent z))

private lemma treePath_spec {A : Finset (Fin r)} {S : Fin r} {E : Fin r → Fin r → Prop} {t : Tree r}
    (ht : Valid A S E t) (fuel : ℕ) (z : Fin r) (hzA : z ∈ A) (hfuel : t.rank z ≤ fuel) :
    z ∈ treePath t S fuel z ∧ S ∈ treePath t S fuel z ∧ treePath t S fuel z ⊆ A ∧
    (∀ w ∈ (treePath t S fuel z).erase S, t.parent w ∈ treePath t S fuel z ∧ E w (t.parent w) ∧ t.rank (t.parent w) < t.rank w) ∧
    (∀ w ∈ (treePath t S fuel z).erase z, w ∈ internal A S t) ∧
    (∀ w ∈ treePath t S fuel z, t.rank w ≤ t.rank z) := by
  induction fuel generalizing z with
  | zero =>
    have hzS : z = S := by
      by_contra hne
      have := root_rank_lt ht z (mem_erase.mpr ⟨hne, hzA⟩); omega
    subst z; simp [treePath, ht.1]
  | succ fuel ih =>
    unfold treePath
    by_cases hzS : z = S
    · subst z; rw [ite_eq_left rfl]; simp [ht.1]
    · rw [ite_eq_right hzS]
      obtain ⟨hpA, hEz, hlt⟩ := ht.2 z (mem_erase.mpr ⟨hzS, hzA⟩)
      obtain ⟨hpIn, hSIn, hsub, hpar, hint, hrk⟩ := ih (t.parent z) hpA (by omega)
      refine ⟨mem_insert_self z _, mem_insert_of_mem hSIn, insert_subset hzA hsub, ?_, ?_, ?_⟩
      · intro w hw
        obtain ⟨hwS, hwIns⟩ := mem_erase.mp hw
        rcases mem_insert.mp hwIns with rfl | hwP
        · exact ⟨mem_insert_of_mem hpIn, hEz, hlt⟩
        · obtain ⟨h1, h2, h3⟩ := hpar w (mem_erase.mpr ⟨hwS, hwP⟩)
          exact ⟨mem_insert_of_mem h1, h2, h3⟩
      · intro w hw
        have hwP : w ∈ treePath t S fuel (t.parent z) := (mem_insert.mp (mem_erase.mp hw).2).resolve_left (mem_erase.mp hw).1
        by_cases hwp : w = t.parent z
        · exact hwp ▸ mem_image.mpr ⟨z, mem_erase.mpr ⟨hzS, hzA⟩, rfl⟩
        · exact hint w (mem_erase.mpr ⟨hwp, hwP⟩)
      · intro w hw
        rcases mem_insert.mp hw with rfl | hwP
        · exact le_rfl
        · exact (hrk w hwP).trans (by omega)

/-- **Path-restricted vacancy shift avoiding `X`** (Section 9.9): shifts the vacancy from `env.S`
to `H ∈ env.Hs` in `(c1, B1)` (obtained by changing only `H` while keeping `H`-movables), leaving
`X` completely untouched and keeping the shrunken `H` inside `colorClassOn (V \ B1) c1 H`. -/
theorem shiftVacancyToH_avoidX {V B1 : Finset (Fin n)} {A : Finset (Fin r)} {H : Fin r}
    {c1 : Fin n → Fin r} (env : HelperEnv G V A 2 s) (hH : H ∈ env.Hs)
    (hcolA : ∀ x ∈ V \ B1, c1 x ∈ A) (hprop : IsProperOn G (V \ B1) r c1)
    (hshort : (colorClassOn (V \ B1) c1 env.S).card + 1 = s)
    (hfull : ∀ k ∈ A.erase env.S, (colorClassOn (V \ B1) c1 k).card = s)
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn (V \ B1) c1 k = colorClassOn (V \ env.D) env.c k)
    (hMovKeep : movable G (V \ env.D) env.c A H ⊆ colorClassOn (V \ B1) c1 H) :
    ∃ c2 : Fin n → Fin r,
      (∀ x ∈ V \ B1, c2 x ∈ A) ∧ IsProperOn G (V \ B1) r c2 ∧
      (colorClassOn (V \ B1) c2 H).card + 1 = s ∧
      colorClassOn (V \ B1) c2 H ⊆ colorClassOn (V \ B1) c1 H ∧
      colorClassOn (V \ B1) c2 env.X = colorClassOn (V \ env.D) env.c env.X ∧
      ∀ k ∈ A.erase H, (colorClassOn (V \ B1) c2 k).card = s := by
  set U0 := V \ env.D
  set U1 := V \ B1
  obtain ⟨tX, htX, hXleaf⟩ := env.hAllTerm env.X (mem_insert_self env.X env.Hs)
  have hHA : H ∈ A := mem_of_mem_erase (env.hHs hH)
  have hHneS : H ≠ env.S := (mem_erase.mp (env.hHs hH)).1
  have hXneH : env.X ≠ H := fun e => env.hXnotHs (e ▸ hH)
  set Ppath := treePath tX env.S (tX.rank H) H
  obtain ⟨hHP, hSP, hPsubA, hPpar, hPint, hPrk⟩ := treePath_spec htX (tX.rank H) H hHA le_rfl
  have hXnotP : env.X ∉ Ppath := fun hxP => hXleaf (hPint env.X (mem_erase.mpr ⟨hXneH, hxP⟩))
  have htP1 : Valid Ppath env.S (AccessTree.edge G U1 c1) tX := by
    refine ⟨hSP, fun w hw => ?_⟩
    obtain ⟨hpIn, hE0, hlt⟩ := hPpar w hw
    refine ⟨hpIn, ?_, hlt⟩
    obtain ⟨u, hne, huw0, humiss0⟩ := (AccessTree.edge_iff G U0 env.c w (tX.parent w)).mp hE0
    have hpNeH : tX.parent w ≠ H := fun e => by
      have hle := hPrk w (mem_of_mem_erase hw); rw [e] at hlt; omega
    have hpEq : colorClassOn U1 c1 (tX.parent w) = colorClassOn U0 env.c (tX.parent w) :=
      hOtherEq (tX.parent w) (mem_erase.mpr ⟨hpNeH, hPsubA hpIn⟩)
    apply (AccessTree.edge_iff G U1 c1 w (tX.parent w)).mpr
    refine ⟨u, hne, ?_, fun y hy => humiss0 y (hpEq ▸ hy)⟩
    by_cases hwH : w = H
    · subst w; exact hMovKeep (mem_filter.mpr ⟨huw0, tX.parent H, hPsubA hpIn, hne.symm, humiss0⟩)
    · rw [hOtherEq w (mem_erase.mpr ⟨hwH, hPsubA (mem_of_mem_erase hw)⟩)]; exact huw0
  set Usub := U1.filter (fun x => c1 x ∈ Ppath)
  have hClassSub : ∀ k ∈ Ppath, colorClassOn Usub c1 k = colorClassOn U1 c1 k := fun k hk => by
    ext x; simp only [colorClassOn, Usub, mem_filter]
    exact ⟨fun ⟨⟨hx, _⟩, hcx⟩ => ⟨hx, hcx⟩, fun ⟨hx, hcx⟩ => ⟨⟨hx, hcx ▸ hk⟩, hcx⟩⟩
  have htPsub : Valid Ppath env.S (AccessTree.edge G Usub c1) tX := by
    refine ⟨htP1.1, fun w hw => ?_⟩
    obtain ⟨hp, hE, hlt⟩ := htP1.2 w hw
    refine ⟨hp, ?_, hlt⟩
    obtain ⟨u, hne, hu, hmiss⟩ := (AccessTree.edge_iff G U1 c1 w (tX.parent w)).mp hE
    exact (AccessTree.edge_iff G Usub c1 w (tX.parent w)).mpr
      ⟨u, hne, (hClassSub w (mem_of_mem_erase hw)).symm ▸ hu, fun y hy => hmiss y (hClassSub (tX.parent w) hp ▸ hy)⟩
  obtain ⟨cSub, _, _, _, hcSubA, hcSubP, hcSubShort, hcSubFull, ⟨_, _, hcSubHeq, _⟩, _⟩ :=
    shiftAlongTree (s := s) G (fun x hx => (mem_filter.mp hx).2)
      (fun x hx y hy => hprop x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (by rw [hClassSub env.S hSP]; exact hshort)
      (fun k hk => by rw [hClassSub k (mem_of_mem_erase hk)]; exact hfull k (mem_erase.mpr ⟨(mem_erase.mp hk).1, hPsubA (mem_of_mem_erase hk)⟩))
      htPsub (mem_erase.mpr ⟨hHneS, hHP⟩)
  let c2 : Fin n → Fin r := fun x => if x ∈ Usub then cSub x else c1 x
  have hc2Class : ∀ k ∈ A, colorClassOn U1 c2 k =
      if k ∈ Ppath then colorClassOn Usub cSub k else colorClassOn U1 c1 k := fun k _ => by
    ext x
    by_cases hkP : k ∈ Ppath
    · rw [ite_eq_left hkP]; simp only [colorClassOn, mem_filter, c2]
      by_cases hxS : x ∈ Usub
      · simp [hxS, (mem_filter.mp hxS).1]
      · rw [ite_eq_right hxS]
        exact iff_of_false (fun ⟨hx1, hcx⟩ => hxS (mem_filter.mpr ⟨hx1, hcx ▸ hkP⟩)) (fun ⟨h, _⟩ => hxS h)
    · rw [ite_eq_right hkP]; simp only [colorClassOn, mem_filter, c2]
      by_cases hxS : x ∈ Usub
      · rw [ite_eq_left hxS]
        exact iff_of_false (fun ⟨_, hcx⟩ => hkP (hcx ▸ hcSubA x hxS))
          (fun ⟨_, hcx⟩ => hkP (hcx ▸ (mem_filter.mp hxS).2))
      · rw [ite_eq_right hxS]
  refine ⟨c2, fun x hx => by
      by_cases hxS : x ∈ Usub
      · simp only [c2, ite_eq_left hxS]; exact hPsubA (hcSubA x hxS)
      · simp only [c2, ite_eq_right hxS]; exact hcolA x hx,
    fun x hx y hy hxy => by
      by_cases hxS : x ∈ Usub <;> by_cases hyS : y ∈ Usub
      · simp only [c2, ite_eq_left hxS, ite_eq_left hyS]; exact hcSubP x hxS y hyS hxy
      · simp only [c2, ite_eq_left hxS, ite_eq_right hyS]
        exact fun e => hyS (mem_filter.mpr ⟨hy, e ▸ hcSubA x hxS⟩)
      · simp only [c2, ite_eq_right hxS, ite_eq_left hyS]
        exact fun e => hxS (mem_filter.mpr ⟨hx, e.symm ▸ hcSubA y hyS⟩)
      · simp only [c2, ite_eq_right hxS, ite_eq_right hyS]; exact hprop x hx y hy hxy,
    by rw [hc2Class H hHA, ite_eq_left hHP]; exact hcSubShort,
    by rw [hc2Class H hHA, ite_eq_left hHP, hcSubHeq, hClassSub H hHP]; exact erase_subset _ _,
    by rw [hc2Class env.X (mem_of_mem_erase env.hX), ite_eq_right hXnotP]
       exact hOtherEq env.X (mem_erase.mpr ⟨hXneH, mem_of_mem_erase env.hX⟩),
    fun k hk => by
      rw [hc2Class k (mem_of_mem_erase hk)]
      by_cases hkP : k ∈ Ppath
      · rw [ite_eq_left hkP]; exact hcSubFull k (mem_erase.mpr ⟨(mem_erase.mp hk).1, hkP⟩)
      · rw [ite_eq_right hkP]
        exact hfull k (mem_erase.mpr ⟨fun e => hkP (e ▸ hSP), mem_of_mem_erase hk⟩)⟩

/-- **Export an original mark `m ∈ M` from `X` avoiding `H`** (Section 9.9):
uses `tH` (where `H` is a leaf) so the path `X → Q → ... → S` never touches `H`, exporting an
original witness `m ∈ movable G (V \ env.D) env.c A X` out of `X` into `Q`! -/
theorem exportMarkX_avoidH {V B1 : Finset (Fin n)} {A : Finset (Fin r)} {H : Fin r}
    {c1 : Fin n → Fin r} (env : HelperEnv G V A 2 s) (hH : H ∈ env.Hs)
    (hcolA : ∀ x ∈ V \ B1, c1 x ∈ A) (hprop : IsProperOn G (V \ B1) r c1)
    (hshort : (colorClassOn (V \ B1) c1 env.S).card + 1 = s)
    (hfull : ∀ k ∈ A.erase env.S, (colorClassOn (V \ B1) c1 k).card = s)
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn (V \ B1) c1 k = colorClassOn (V \ env.D) env.c k) :
    ∃ (m : Fin n) (c2 : Fin n → Fin r),
      m ∈ movable G (V \ env.D) env.c A env.X ∧
      (∀ x ∈ V \ B1, c2 x ∈ A) ∧ IsProperOn G (V \ B1) r c2 ∧
      colorClassOn (V \ B1) c2 env.X = (colorClassOn (V \ env.D) env.c env.X).erase m ∧
      (colorClassOn (V \ B1) c2 env.X).card + 1 = s ∧
      colorClassOn (V \ B1) c2 H = colorClassOn (V \ B1) c1 H ∧
      ∀ k ∈ A.erase env.X, (colorClassOn (V \ B1) c2 k).card = s := by
  set U0 := V \ env.D
  set U1 := V \ B1
  obtain ⟨tH, htH, hHleaf⟩ := env.hAllTerm H (mem_insert_of_mem hH)
  have hXA : env.X ∈ A := mem_of_mem_erase env.hX
  have hHneX : H ≠ env.X := fun e => env.hXnotHs (e.symm ▸ hH)
  obtain ⟨hQA, hEXQ, hQlt⟩ := htH.2 env.X env.hX
  set Q := tH.parent env.X
  obtain ⟨m, hXQne, hmX0, hmmissQ0⟩ := (AccessTree.edge_iff G U0 env.c env.X Q).mp hEXQ
  have hmMov : m ∈ movable G U0 env.c A env.X :=
    mem_filter.mpr ⟨hmX0, Q, hQA, hXQne.symm, hmmissQ0⟩
  set Ppath := treePath tH env.S (tH.rank Q) Q
  obtain ⟨hQP, hSP, hPsubA, hPpar, hPint, hPrk⟩ := treePath_spec htH (tH.rank Q) Q hQA le_rfl
  have hXnotP : env.X ∉ Ppath := fun hXP => by have := hPrk env.X hXP; omega
  have hHnotP : H ∉ Ppath := fun hHP => by
    by_cases hHQ : H = Q
    · exact hHleaf (hHQ ▸ mem_image.mpr ⟨env.X, env.hX, rfl⟩)
    · exact hHleaf (hPint H (mem_erase.mpr ⟨hHQ, hHP⟩))
  have hPeq : ∀ k ∈ Ppath, colorClassOn U1 c1 k = colorClassOn U0 env.c k := fun k hk =>
    hOtherEq k (mem_erase.mpr ⟨fun e => hHnotP (e ▸ hk), hPsubA hk⟩)
  have hXeq1 : colorClassOn U1 c1 env.X = colorClassOn U0 env.c env.X :=
    hOtherEq env.X (mem_erase.mpr ⟨hHneX.symm, hXA⟩)
  -- First obtain `cMid` on `U1` with `Q` short (subset of `colorClassOn U0 env.c Q`), `X` and `H` untouched!
  have hexMid : ∃ cMid : Fin n → Fin r,
      (∀ x ∈ U1, cMid x ∈ A) ∧ IsProperOn G U1 r cMid ∧
      (colorClassOn U1 cMid Q).card + 1 = s ∧
      colorClassOn U1 cMid Q ⊆ colorClassOn U0 env.c Q ∧
      colorClassOn U1 cMid env.X = colorClassOn U0 env.c env.X ∧
      colorClassOn U1 cMid H = colorClassOn U1 c1 H ∧
      ∀ k ∈ A.erase Q, (colorClassOn U1 cMid k).card = s := by
    by_cases hQS : Q = env.S
    · have hQeqS : colorClassOn U1 c1 Q = colorClassOn U0 env.c Q := hPeq Q hQP
      exact ⟨c1, hcolA, hprop, hQS ▸ hshort, hQeqS ▸ Subset.rfl, hXeq1, rfl, hQS ▸ hfull⟩
    · set Usub := U1.filter (fun x => c1 x ∈ Ppath)
      have hClassSub : ∀ k ∈ Ppath, colorClassOn Usub c1 k = colorClassOn U1 c1 k := fun k hk => by
        ext x; simp only [colorClassOn, Usub, mem_filter]
        exact ⟨fun ⟨⟨hx, _⟩, hcx⟩ => ⟨hx, hcx⟩, fun ⟨hx, hcx⟩ => ⟨⟨hx, hcx ▸ hk⟩, hcx⟩⟩
      have htPsub : Valid Ppath env.S (AccessTree.edge G Usub c1) tH := by
        refine ⟨hSP, fun w hw => ?_⟩
        obtain ⟨hp, hE0, hlt⟩ := hPpar w hw
        refine ⟨hp, ?_, hlt⟩
        obtain ⟨u, hne, hu0, hmiss0⟩ := (AccessTree.edge_iff G U0 env.c w (tH.parent w)).mp hE0
        exact (AccessTree.edge_iff G Usub c1 w (tH.parent w)).mpr
          ⟨u, hne, (hClassSub w (mem_of_mem_erase hw)).symm ▸ (hPeq w (mem_of_mem_erase hw)).symm ▸ hu0,
            fun y hy => hmiss0 y (hPeq (tH.parent w) hp ▸ hClassSub (tH.parent w) hp ▸ hy)⟩
      obtain ⟨cSub, _, _, _, hcSubA, hcSubP, hcSubShort, hcSubFull, ⟨_, _, hcSubQeq, _⟩, _⟩ :=
        shiftAlongTree (s := s) G (fun x hx => (mem_filter.mp hx).2)
          (fun x hx y hy => hprop x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
          (by rw [hClassSub env.S hSP]; exact hshort)
          (fun k hk => by rw [hClassSub k (mem_of_mem_erase hk)]; exact hfull k (mem_erase.mpr ⟨(mem_erase.mp hk).1, hPsubA (mem_of_mem_erase hk)⟩))
          htPsub (mem_erase.mpr ⟨hQS, hQP⟩)
      let cMid : Fin n → Fin r := fun x => if x ∈ Usub then cSub x else c1 x
      have hcMidClass : ∀ k ∈ A, colorClassOn U1 cMid k =
          if k ∈ Ppath then colorClassOn Usub cSub k else colorClassOn U1 c1 k := fun k _ => by
        ext x
        by_cases hkP : k ∈ Ppath
        · rw [ite_eq_left hkP]; simp only [colorClassOn, mem_filter, cMid]
          by_cases hxS : x ∈ Usub
          · simp [hxS, (mem_filter.mp hxS).1]
          · rw [ite_eq_right hxS]
            exact iff_of_false (fun ⟨hx1, hcx⟩ => hxS (mem_filter.mpr ⟨hx1, hcx ▸ hkP⟩)) (fun ⟨h, _⟩ => hxS h)
        · rw [ite_eq_right hkP]; simp only [colorClassOn, mem_filter, cMid]
          by_cases hxS : x ∈ Usub
          · rw [ite_eq_left hxS]
            exact iff_of_false (fun ⟨_, hcx⟩ => hkP (hcx ▸ hcSubA x hxS))
              (fun ⟨_, hcx⟩ => hkP (hcx ▸ (mem_filter.mp hxS).2))
          · rw [ite_eq_right hxS]
      refine ⟨cMid, fun x hx => by
          by_cases hxS : x ∈ Usub
          · simp only [cMid, ite_eq_left hxS]; exact hPsubA (hcSubA x hxS)
          · simp only [cMid, ite_eq_right hxS]; exact hcolA x hx,
        fun x hx y hy hxy => by
          by_cases hxS : x ∈ Usub <;> by_cases hyS : y ∈ Usub
          · simp only [cMid, ite_eq_left hxS, ite_eq_left hyS]; exact hcSubP x hxS y hyS hxy
          · simp only [cMid, ite_eq_left hxS, ite_eq_right hyS]
            exact fun e => hyS (mem_filter.mpr ⟨hy, e ▸ hcSubA x hxS⟩)
          · simp only [cMid, ite_eq_right hxS, ite_eq_left hyS]
            exact fun e => hxS (mem_filter.mpr ⟨hx, e.symm ▸ hcSubA y hyS⟩)
          · simp only [cMid, ite_eq_right hxS, ite_eq_right hyS]; exact hprop x hx y hy hxy,
        by rw [hcMidClass Q hQA, ite_eq_left hQP]; exact hcSubShort,
        by rw [hcMidClass Q hQA, ite_eq_left hQP, hcSubQeq, hClassSub Q hQP, hPeq Q hQP]; exact erase_subset _ _,
        by rw [hcMidClass env.X hXA, ite_eq_right hXnotP, hXeq1],
        by rw [hcMidClass H (mem_of_mem_erase (env.hHs hH)), ite_eq_right hHnotP],
        fun k hk => by
          rw [hcMidClass k (mem_of_mem_erase hk)]
          by_cases hkP : k ∈ Ppath
          · rw [ite_eq_left hkP]; exact hcSubFull k (mem_erase.mpr ⟨(mem_erase.mp hk).1, hkP⟩)
          · rw [ite_eq_right hkP]
            exact hfull k (mem_erase.mpr ⟨fun e => hkP (e ▸ hSP), mem_of_mem_erase hk⟩)⟩
  obtain ⟨cMid, hcMidA, hcMidP, hcMidQshort, hcMidQsub, hcMidX, hcMidH, hcMidFull⟩ := hexMid
  have hmU1 : m ∈ U1 := (mem_filter.mp (show m ∈ colorClassOn U1 cMid env.X from hcMidX.symm ▸ hmX0)).1
  have hmMidCol : cMid m = env.X := (mem_filter.mp (show m ∈ colorClassOn U1 cMid env.X from hcMidX.symm ▸ hmX0)).2
  let c2 : Fin n → Fin r := Function.update cMid m Q
  have hQneH : Q ≠ H := fun e => hHnotP (e ▸ hQP)
  have hc2X : colorClassOn U1 c2 env.X = (colorClassOn U0 env.c env.X).erase m := by
    rw [← hcMidX]; ext z; simp only [colorClassOn, mem_filter, mem_erase, c2]
    by_cases hzm : z = m
    · subst z; simp [hXQne.symm]
    · rw [Function.update_of_ne hzm]; simp [hzm]
  have hc2Q : colorClassOn U1 c2 Q = insert m (colorClassOn U1 cMid Q) := by
    ext z; simp only [colorClassOn, mem_filter, mem_insert, c2]
    by_cases hzm : z = m
    · subst z; simp [hmU1]
    · rw [Function.update_of_ne hzm]; simp [hzm]
  have hc2Other : ∀ k, k ≠ env.X → k ≠ Q → colorClassOn U1 c2 k = colorClassOn U1 cMid k := fun k hkX hkQ => by
    ext z; simp only [colorClassOn, mem_filter, c2]
    by_cases hzm : z = m
    · subst z; simp [Ne.symm hkQ, hmMidCol, Ne.symm hkX]
    · rw [Function.update_of_ne hzm]
  have hmNotQ : m ∉ colorClassOn U1 cMid Q := fun h => hXQne (hmMidCol.symm.trans (mem_filter.mp h).2)
  refine ⟨m, c2, hmMov,
    fun x hx => by by_cases hxm : x = m; subst x; simp [c2, hQA]; simp [c2, Function.update_of_ne hxm, hcMidA x hx],
    fun x hx y hy hxy => by
      by_cases hxm : x = m
      · subst x; have hym : y ≠ m := (G.ne_of_adj hxy).symm
        simp only [c2, Function.update_self, Function.update_of_ne hym]
        exact fun e => hmmissQ0 y (hcMidQsub (mem_filter.mpr ⟨hy, e.symm⟩)) hxy
      · by_cases hym : y = m
        · subst y; simp only [c2, Function.update_of_ne hxm, Function.update_self]
          exact fun e => hmmissQ0 x (hcMidQsub (mem_filter.mpr ⟨hx, e⟩)) hxy.symm
        · simp only [c2, Function.update_of_ne hxm, Function.update_of_ne hym]; exact hcMidP x hx y hy hxy,
    hc2X,
    by rw [hc2X, card_erase_of_mem hmX0]
       have h1 : (colorClassOn U0 env.c env.X).card = s := env.st.full env.X env.hX
       have hpos : 1 ≤ (colorClassOn U0 env.c env.X).card := card_pos.mpr ⟨m, hmX0⟩; omega,
    by rw [hc2Other H hHneX hQneH.symm, hcMidH],
    fun k hk => by
      by_cases hkQ : k = Q
      · subst k; rw [hc2Q, card_insert_of_notMem hmNotQ]; omega
      · rw [hc2Other k (mem_erase.mp hk).1 hkQ]
        exact hcMidFull k (mem_erase.mpr ⟨hkQ, mem_of_mem_erase hk⟩)⟩

/-! ### 2. Exact `b = 2` splice deletion schedule (`TwoItem`, `splicePair`, `TwoChain`, `SavedTwo`) -/

/-- One scheduled pair-and-center deletion for `b = 2`. -/
structure TwoItem (n : ℕ) where
  u1 : Fin n
  u2 : Fin n
  c : Fin n

/-- Exact `b = 2` splice rule: join the unique ports of `u1, u2` in `D'` if both exist, else leave `G` unchanged. -/
def splicePair (D' : Finset (Fin n)) (u1 u2 : Fin n) : SimpleGraph (Fin n) :=
  match (nbrsIn G D' u1).sort (· ≤ ·), (nbrsIn G D' u2).sort (· ≤ ·) with
  | p1 :: _, p2 :: _ => FixedLocalEngine.addEdge G p1 p2
  | _, _ => G

instance instDecidableRelSplicePair (D' : Finset (Fin n)) (u1 u2 : Fin n) :
    DecidableRel (splicePair G D' u1 u2).Adj := by
  unfold splicePair
  split <;> infer_instance

/-- Exact adjacency characterization of `splicePair` when `u1, u2` each have `≤ 1` neighbor in `D'`. -/
lemma splicePair_spec {D' : Finset (Fin n)} {u1 u2 : Fin n}
    (hd1 : degIn G D' u1 ≤ 1) (hd2 : degIn G D' u2 ≤ 1) :
    ((∃ p1 ∈ D', ∃ p2 ∈ D', G.Adj u1 p1 ∧ G.Adj u2 p2 ∧ splicePair G D' u1 u2 = FixedLocalEngine.addEdge G p1 p2) ∨
     ((∀ p ∈ D', ¬ G.Adj u1 p) ∨ (∀ p ∈ D', ¬ G.Adj u2 p)) ∧ splicePair G D' u1 u2 = G) ∧
    (∀ x y, (splicePair G D' u1 u2).Adj x y ↔
      G.Adj x y ∨ (x ≠ y ∧ x ∈ D' ∧ y ∈ D' ∧ ((G.Adj u1 x ∧ G.Adj u2 y) ∨ (G.Adj u1 y ∧ G.Adj u2 x)))) := by
  unfold splicePair
  cases h1 : (nbrsIn G D' u1).sort (· ≤ ·) with
  | nil =>
    have hno1 : ∀ p ∈ D', ¬ G.Adj u1 p := fun p hp hadj => by
      have hm : p ∈ (nbrsIn G D' u1).sort (· ≤ ·) := (mem_sort _).mpr ((mem_nbrsIn G).mpr ⟨hp, hadj⟩)
      rw [h1] at hm; cases hm
    refine ⟨Or.inr ⟨Or.inl hno1, rfl⟩, fun x y => ?_⟩
    exact ⟨Or.inl, fun h => h.elim id fun ⟨_, hx, hy, h'⟩ => h'.elim (fun ⟨h1, _⟩ => (hno1 x hx h1).elim) (fun ⟨h1, _⟩ => (hno1 y hy h1).elim)⟩
  | cons p1 tl1 =>
    have hp1mem : p1 ∈ nbrsIn G D' u1 := (mem_sort _).mp (h1 ▸ List.mem_cons_self)
    obtain ⟨hp1D', hu1p1⟩ := (mem_nbrsIn G).mp hp1mem
    have hp1uniq : ∀ x ∈ D', G.Adj u1 x → x = p1 := fun x hx hadj =>
      card_le_one.mp hd1 x ((mem_nbrsIn G).mpr ⟨hx, hadj⟩) p1 hp1mem
    cases h2 : (nbrsIn G D' u2).sort (· ≤ ·) with
    | nil =>
      have hno2 : ∀ p ∈ D', ¬ G.Adj u2 p := fun p hp hadj => by
        have hm : p ∈ (nbrsIn G D' u2).sort (· ≤ ·) := (mem_sort _).mpr ((mem_nbrsIn G).mpr ⟨hp, hadj⟩)
        rw [h2] at hm; cases hm
      refine ⟨Or.inr ⟨Or.inr hno2, rfl⟩, fun x y => ?_⟩
      exact ⟨Or.inl, fun h => h.elim id fun ⟨_, hx, hy, h'⟩ => h'.elim (fun ⟨_, h2⟩ => (hno2 y hy h2).elim) (fun ⟨_, h2⟩ => (hno2 x hx h2).elim)⟩
    | cons p2 tl2 =>
      have hp2mem : p2 ∈ nbrsIn G D' u2 := (mem_sort _).mp (h2 ▸ List.mem_cons_self)
      obtain ⟨hp2D', hu2p2⟩ := (mem_nbrsIn G).mp hp2mem
      have hp2uniq : ∀ x ∈ D', G.Adj u2 x → x = p2 := fun x hx hadj =>
        card_le_one.mp hd2 x ((mem_nbrsIn G).mpr ⟨hx, hadj⟩) p2 hp2mem
      refine ⟨Or.inl ⟨p1, hp1D', p2, hp2D', hu1p1, hu2p2, rfl⟩, fun x y => ?_⟩
      simp only [FixedLocalEngine.addEdge]
      constructor
      · rintro (h | ⟨hne, ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩⟩)
        · exact Or.inl h
        · rw [hx1, hy2]; exact Or.inr ⟨hx1 ▸ hy2 ▸ hne, hp1D', hp2D', Or.inl ⟨hu1p1, hu2p2⟩⟩
        · rw [hx2, hy1]; exact Or.inr ⟨hx2 ▸ hy1 ▸ hne, hp2D', hp1D', Or.inr ⟨hu1p1, hu2p2⟩⟩
      · rintro (h | ⟨hne, hxD', hyD', ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hne, Or.inl ⟨hp1uniq x hxD' h1', hp2uniq y hyD' h2'⟩⟩
        · exact Or.inr ⟨hne, Or.inr ⟨hp2uniq x hxD' h2', hp1uniq y hyD' h1'⟩⟩

/-- Instance-free propositional specification of the exact `b = 2` splice step. -/
def IsSplicePair (G0 G1 : SimpleGraph (Fin n)) (D' : Finset (Fin n)) (u1 u2 : Fin n) : Prop :=
  ∀ x y, G1.Adj x y ↔
    G0.Adj x y ∨ (x ≠ y ∧ x ∈ D' ∧ y ∈ D' ∧ ((G0.Adj u1 x ∧ G0.Adj u2 y) ∨ (G0.Adj u1 y ∧ G0.Adj u2 x)))

lemma isSplicePair_eq_splicePair {G0 G1 : SimpleGraph (Fin n)} [DecidableRel G0.Adj]
    {D' : Finset (Fin n)} {u1 u2 : Fin n} (hd1 : degIn G0 D' u1 ≤ 1) (hd2 : degIn G0 D' u2 ≤ 1)
    (h : IsSplicePair G0 G1 D' u1 u2) : G1 = splicePair G0 D' u1 u2 := by
  ext x y; rw [h x y, (splicePair_spec G0 hd1 hd2).2 x y]

/-- Local invariants for a `b = 2` side `(G, D, C, M)`. -/
structure TwoState (G0 : SimpleGraph (Fin n)) [DecidableRel G0.Adj]
    (D C M : Finset (Fin n)) (q : ℕ) : Prop where
  hDC : Disjoint D C
  hMC : M ⊆ C
  hDcard : D.card = 2 * q + 1
  hCcard : C.card = q
  hDdeg : ∀ y ∈ D, degIn G0 D y ≤ 2
  hCdeg : ∀ c ∈ C \ M, degIn G0 D c ≤ 3
  hTot : ∀ y ∈ D, degIn G0 D y + degIn G0 C y ≤ 3
  hCind : IsIndep G0 C
  hBip : IsBipartiteOn G0 D

lemma twoState_of_phase {V B : Finset (Fin n)} {A : Finset (Fin r)} {S X : Fin r}
    {c : Fin n → Fin r} (st : PhaseState G V A S 2 s c B) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hX : X ∈ A.erase S) (hbip : IsBipartiteOn G B) :
    TwoState G B (colorClassOn (V \ B) c X) (movable G (V \ B) c A X) s := by
  have hAS : A ≠ {S} := fun e => by have h1 := mem_erase.mp hX; rw [e] at h1; exact h1.1 (mem_singleton.mp h1.2)
  have hls := phaseToLocalState G st hd (mem_of_mem_erase hX) ⟨fun _ => hbip, fun h => by omega⟩
  dsimp only at hls; rw [ite_eq_right hAS] at hls
  refine ⟨hls.hDC, hls.hMC, st.dcard, st.full X hX, hls.hDdeg, hls.hCdeg, fun y hy => ?_, hls.hCind, hbip⟩
  have h1 := hls.hTot y (mem_sdiff.mpr ⟨hy, notMem_empty y⟩)
  have h0 : degIn G ∅ y = 0 := by simp [degIn, nbrsIn]
  omega

/-- Single exact `b = 2` splice step preserves `TwoState` and produces a valid `DelRecValid ∅ ∅ 2`. -/
lemma twoStep_spec {D C M : Finset (Fin n)} {q : ℕ} {it : TwoItem n}
    (st : TwoState G D C M (q + 1))
    (hu1 : it.u1 ∈ D) (hu2 : it.u2 ∈ D) (hne : it.u1 ≠ it.u2)
    (hc : it.c ∈ C \ M) (h12 : G.Adj it.u1 it.u2)
    (h1c : G.Adj it.u1 it.c) (h2c : G.Adj it.u2 it.c)
    (hs1 : ∀ c' ∈ C.erase it.c, ¬ G.Adj it.u1 c')
    (hs2 : ∀ c' ∈ C.erase it.c, ¬ G.Adj it.u2 c') :
    let D' := D \ {it.u1, it.u2}
    let C' := C.erase it.c
    let G' := splicePair G D' it.u1 it.u2
    TwoState G' D' C' M q ∧
    DelRecValid ∅ ∅ 2 ⟨{it.u1, it.u2}, it.c, G, G', D, C, ‹_›⟩ ∧
    (∀ x y, (x ∉ D' ∨ y ∉ D') → (G'.Adj x y ↔ G.Adj x y)) ∧
    (∀ x ∈ D', ∀ y ∈ D', G'.Adj x y → ReachIn G D x y) := by
  set T : Finset (Fin n) := {it.u1, it.u2}
  set D' := D \ T
  set C' := C.erase it.c
  set G' := splicePair G D' it.u1 it.u2
  have hTD : T ⊆ D := insert_subset hu1 (singleton_subset_iff.mpr hu2)
  have hTcard : T.card = 2 := card_pair hne
  have hcC : it.c ∈ C := (mem_sdiff.mp hc).1
  have hcNotM : it.c ∉ M := (mem_sdiff.mp hc).2
  have hd1 : degIn G D' it.u1 ≤ 1 := by
    have hsp : degIn G D' it.u1 + degIn G T it.u1 = degIn G D it.u1 := degIn_sdiff G hTD it.u1
    have h1 : 1 ≤ degIn G T it.u1 := card_pos.mpr ⟨it.u2, (mem_nbrsIn G).mpr ⟨mem_insert_of_mem (mem_singleton_self _), h12⟩⟩
    have h2 := st.hDdeg it.u1 hu1; omega
  have hd2 : degIn G D' it.u2 ≤ 1 := by
    have hsp : degIn G D' it.u2 + degIn G T it.u2 = degIn G D it.u2 := degIn_sdiff G hTD it.u2
    have h1 : 1 ≤ degIn G T it.u2 := card_pos.mpr ⟨it.u1, (mem_nbrsIn G).mpr ⟨mem_insert_self _ _, h12.symm⟩⟩
    have h2 := st.hDdeg it.u2 hu2; omega
  obtain ⟨hspCase, hspIff⟩ := splicePair_spec G hd1 hd2
  have hOut : ∀ x y, (x ∉ D' ∨ y ∉ D') → (G'.Adj x y ↔ G.Adj x y) := fun x y hout => by
    rw [hspIff]; constructor
    · rintro (h | ⟨_, hx, hy, _⟩); exact h; exact (hout.elim (fun h => h hx) (fun h => h hy)).elim
    · exact Or.inl
  have hReach : ∀ x ∈ D', ∀ y ∈ D', G'.Adj x y → ReachIn G D x y := fun x hx y hy hxy => by
    rcases (hspIff x y).mp hxy with h | ⟨_, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ReachIn.step (ReachIn.refl (sdiff_subset hx)) (sdiff_subset hy) h
    · exact ReachIn.step (ReachIn.step (ReachIn.step (ReachIn.refl (sdiff_subset hx)) hu1 h1.symm) hu2 h12) (sdiff_subset hy) h2
    · exact ReachIn.step (ReachIn.step (ReachIn.step (ReachIn.refl (sdiff_subset hx)) hu2 h2.symm) hu1 h12.symm) (sdiff_subset hy) h1
  have hD'card : D'.card = 2 * q + 1 := by rw [card_sdiff_of_subset hTD, st.hDcard, hTcard]; omega
  have hC'card : C'.card = q := by rw [card_erase_of_mem hcC, st.hCcard]; omega
  have hMC' : M ⊆ C' := fun m hm => mem_erase.mpr ⟨fun e => hcNotM (e ▸ hm), st.hMC hm⟩
  have hDegLe : ∀ y ∈ D', degIn G' D' y ≤ degIn G D y := fun y hy => by
    rcases hspCase with ⟨p1, hp1, p2, hp2, h1p1, h2p2, hGeq⟩ | ⟨_, hGeq⟩
    · have hnbrEq : nbrsIn G' D' y = nbrsIn (FixedLocalEngine.addEdge G p1 p2) D' y := by
        ext z; simp only [mem_nbrsIn]; exact and_congr_right fun _ => by rw [show G' = FixedLocalEngine.addEdge G p1 p2 from hGeq]
      have hle : degIn G' D' y ≤ degIn G D' y + if y = p1 ∨ y = p2 then 1 else 0 := by
        unfold degIn; rw [hnbrEq]; exact FixedLocalEngine.degIn_addEdge_le G D' p1 p2 y
      have hsp : degIn G D' y + degIn G T y = degIn G D y := degIn_sdiff G hTD y
      by_cases h1 : y = p1
      · subst y; rw [ite_eq_left (Or.inl rfl)] at hle
        have : 1 ≤ degIn G T p1 := card_pos.mpr ⟨it.u1, (mem_nbrsIn G).mpr ⟨mem_insert_self _ _, h1p1.symm⟩⟩
        omega
      · by_cases h2 : y = p2
        · subst y; rw [ite_eq_left (Or.inr rfl)] at hle
          have : 1 ≤ degIn G T p2 := card_pos.mpr ⟨it.u2, (mem_nbrsIn G).mpr ⟨mem_insert_of_mem (mem_singleton_self _), h2p2.symm⟩⟩
          omega
        · rw [ite_eq_right (by tauto)] at hle; omega
    · have hnbrEq : nbrsIn G' D' y = nbrsIn G D' y := by
        ext z; simp only [mem_nbrsIn]; exact and_congr_right fun _ => by rw [show G' = G from hGeq]
      unfold degIn; rw [hnbrEq]; exact degIn_mono G sdiff_subset y
  have hBip' : IsBipartiteOn G' D' := by
    rcases hspCase with ⟨p1, hp1, p2, hp2, h1p1, h2p2, hGeq⟩ | ⟨_, hGeq⟩
    · show IsBipartiteOn (splicePair G D' it.u1 it.u2) D'
      rw [hGeq]
      simpa [D', T] using (isBipartiteOn_addEdge_of_path3 G st.hBip (sdiff_subset hp1) hu1 hu2 (sdiff_subset hp2) h1p1.symm h12 h2p2).2
    · show IsBipartiteOn (splicePair G D' it.u1 it.u2) D'
      rw [hGeq]; exact isBipartiteOn_subset G sdiff_subset st.hBip
  have hC'nbr : ∀ y ∈ D', nbrsIn G' C' y = nbrsIn G C' y := fun y _ => by
    ext z; simp only [mem_nbrsIn]
    exact and_congr_right fun hz => hOut y z (Or.inr fun h => Finset.disjoint_left.mp st.hDC (sdiff_subset h) (mem_of_mem_erase hz))
  have hSt' : TwoState G' D' C' M q := by
    refine ⟨Disjoint.mono sdiff_subset (erase_subset _ _) st.hDC, hMC', hD'card, hC'card,
      fun y hy => (hDegLe y hy).trans (st.hDdeg y (sdiff_subset hy)),
      fun c' hc' => ?_,
      fun y hy => ?_,
      fun x hx y hy hxy => st.hCind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
        ((hOut x y (Or.inl fun h => Finset.disjoint_left.mp st.hDC (sdiff_subset h) (mem_of_mem_erase hx))).mp hxy),
      hBip'⟩
    · have hc'notD' : c' ∉ D' := fun h => Finset.disjoint_left.mp st.hDC (sdiff_subset h) (mem_of_mem_erase (mem_sdiff.mp hc').1)
      have heq : nbrsIn G' D' c' = nbrsIn G D' c' := by
        ext z; simp only [mem_nbrsIn]; exact and_congr_right fun _ => hOut c' z (Or.inl hc'notD')
      unfold degIn; rw [heq]
      exact (degIn_mono G sdiff_subset c').trans (st.hCdeg c' (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hc').1, (mem_sdiff.mp hc').2⟩))
    · have h1 := hDegLe y hy
      have h2 : degIn G' C' y ≤ degIn G C y := by unfold degIn; rw [hC'nbr y hy]; exact degIn_mono G (erase_subset _ _) y
      have h3 := st.hTot y (sdiff_subset hy); omega
  have hPortUniq : ∀ x ∈ insert it.c T, ∀ p1 ∈ D' ∪ C' ∪ ∅, ∀ p2 ∈ D' ∪ C' ∪ ∅, G.Adj x p1 → G.Adj x p2 → p1 = p2 := by
    intro x hx p1 hp1 p2 hp2 h1 h2
    simp only [union_empty] at hp1 hp2
    rcases mem_insert.mp hx with rfl | hxT
    · have hp1D' : p1 ∈ D' := (mem_union.mp hp1).resolve_right fun h => st.hCind it.c hcC p1 (mem_of_mem_erase h) h1
      have hp2D' : p2 ∈ D' := (mem_union.mp hp2).resolve_right fun h => st.hCind it.c hcC p2 (mem_of_mem_erase h) h2
      have hdegC : degIn G D' it.c ≤ 1 := by
        have hsp : degIn G D' it.c + degIn G T it.c = degIn G D it.c := degIn_sdiff G hTD it.c
        have hTnb : nbrsIn G T it.c = T := by
          ext z; simp only [mem_nbrsIn, T, mem_insert, mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h.elim (fun e => e ▸ h1c.symm) (fun e => e ▸ h2c.symm)⟩⟩
        have h2' : degIn G T it.c = 2 := by unfold degIn; rw [hTnb, hTcard]
        have h3 := st.hCdeg it.c hc; omega
      exact card_le_one.mp hdegC p1 ((mem_nbrsIn G).mpr ⟨hp1D', h1⟩) p2 ((mem_nbrsIn G).mpr ⟨hp2D', h2⟩)
    · rcases mem_insert.mp hxT with rfl | hx2
      · have hp1D' : p1 ∈ D' := (mem_union.mp hp1).resolve_right fun h => hs1 p1 h h1
        have hp2D' : p2 ∈ D' := (mem_union.mp hp2).resolve_right fun h => hs1 p2 h h2
        exact card_le_one.mp hd1 p1 ((mem_nbrsIn G).mpr ⟨hp1D', h1⟩) p2 ((mem_nbrsIn G).mpr ⟨hp2D', h2⟩)
      · have hxe : x = it.u2 := mem_singleton.mp hx2; subst hxe
        have hp1D' : p1 ∈ D' := (mem_union.mp hp1).resolve_right fun h => hs2 p1 h h1
        have hp2D' : p2 ∈ D' := (mem_union.mp hp2).resolve_right fun h => hs2 p2 h h2
        exact card_le_one.mp hd2 p1 ((mem_nbrsIn G).mpr ⟨hp1D', h1⟩) p2 ((mem_nbrsIn G).mpr ⟨hp2D', h2⟩)
  have hRec : DelRecValid ∅ ∅ 2 ⟨T, it.c, G, G', D, C, ‹_›⟩ := by
    refine ⟨st.hDC, disjoint_empty_right D, disjoint_empty_right C, by simpa using hTD, hTcard, hcC,
      fun v hv => by rcases mem_insert.mp hv with rfl | hv2; exact h1c; rw [mem_singleton.mp hv2]; exact h2c,
      fun v hv c' hc' => by rcases mem_insert.mp hv with rfl | hv2; exact hs1 c' hc'; rw [mem_singleton.mp hv2]; exact hs2 c' hc',
      fun x hx y hy hxy => by
        rcases mem_insert.mp hx with rfl | hxT <;> rcases mem_insert.mp hy with rfl | hyT
        · exact (hxy rfl).elim
        · rcases mem_insert.mp hyT with rfl | hy2; exact h1c.symm; rw [mem_singleton.mp hy2]; exact h2c.symm
        · rcases mem_insert.mp hxT with rfl | hx2; exact h1c; rw [mem_singleton.mp hx2]; exact h2c
        · rcases mem_insert.mp hxT with rfl | hx2 <;> rcases mem_insert.mp hyT with rfl | hy2
          · exact (hxy rfl).elim
          · rw [mem_singleton.mp hy2]; exact h12
          · rw [mem_singleton.mp hx2]; exact h12.symm
          · rw [mem_singleton.mp hx2, mem_singleton.mp hy2] at hxy; exact (hxy rfl).elim,
      hPortUniq,
      fun x _ y _ h => (hspIff x y).mpr (Or.inl h),
      fun x _ c' hc' => hOut x c' (Or.inr fun h => Finset.disjoint_left.mp st.hDC (sdiff_subset h) (mem_of_mem_erase hc')),
      ?_, fun h3 => by omega⟩
    rcases hspCase with ⟨p1, hp1, p2, hp2, h1p1, h2p2, hGeq⟩ | ⟨hmiss, _⟩
    · right
      have hp12 : p1 ≠ p2 :=
        (isBipartiteOn_addEdge_of_path3 G st.hBip (sdiff_subset hp1) hu1 hu2 (sdiff_subset hp2) h1p1.symm h12 h2p2).1
      refine ⟨it.u1, mem_insert_of_mem (mem_insert_self _ _), it.u2, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
        p1, mem_union_left _ (mem_union_left _ hp1), p2, mem_union_left _ (mem_union_left _ hp2), h1p1, h2p2, ?_⟩
      show (splicePair G D' it.u1 it.u2).Adj p1 p2
      rw [hGeq]; exact addEdge_adj_self G hp12
    · left
      rcases hmiss with hno1 | hno2
      · refine ⟨it.u1, mem_insert_of_mem (mem_insert_self _ _), fun p hp hadj => ?_⟩
        simp only [union_empty] at hp
        rcases mem_union.mp hp with hpD' | hpC'; exact hno1 p hpD' hadj; exact hs1 p hpC' hadj
      · refine ⟨it.u2, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), fun p hp hadj => ?_⟩
        simp only [union_empty] at hp
        rcases mem_union.mp hp with hpD' | hpC'; exact hno2 p hpD' hadj; exact hs2 p hpC' hadj
  exact ⟨hSt', hRec, hOut, hReach⟩

/-- Chronological `b = 2` deletion chain (head item is deleted first), instance-free! -/
inductive TwoChain (M : Finset (Fin n)) :
    SimpleGraph (Fin n) → SimpleGraph (Fin n) → Finset (Fin n) → Finset (Fin n) →
    Finset (Fin n) → Finset (Fin n) → List (TwoItem n) → Prop where
  | nil (G0 : SimpleGraph (Fin n)) (D0 C0 : Finset (Fin n)) :
      TwoChain M G0 G0 D0 D0 C0 C0 []
  | cons (G0 G1 G2 : SimpleGraph (Fin n))
      (D0 D2 C0 C2 : Finset (Fin n)) (it : TwoItem n) (tl : List (TwoItem n)) :
      it.u1 ∈ D0 → it.u2 ∈ D0 → it.u1 ≠ it.u2 →
      it.c ∈ C0 \ M →
      G0.Adj it.u1 it.u2 → G0.Adj it.u1 it.c → G0.Adj it.u2 it.c →
      (∀ c' ∈ C0.erase it.c, ¬ G0.Adj it.u1 c') →
      (∀ c' ∈ C0.erase it.c, ¬ G0.Adj it.u2 c') →
      IsSplicePair G0 G1 (D0 \ {it.u1, it.u2}) it.u1 it.u2 →
      TwoChain M G1 G2 (D0 \ {it.u1, it.u2}) D2 (C0.erase it.c) C2 tl →
      TwoChain M G0 G2 D0 D2 C0 C2 (it :: tl)

lemma twoChain_append {M : Finset (Fin n)} {G0 G1 G2 : SimpleGraph (Fin n)}
    {D0 D1 D2 C0 C1 C2 : Finset (Fin n)} {s1 s2 : List (TwoItem n)}
    (h1 : TwoChain M G0 G1 D0 D1 C0 C1 s1) (h2 : TwoChain M G1 G2 D1 D2 C1 C2 s2) :
    TwoChain M G0 G2 D0 D2 C0 C2 (s1 ++ s2) := by
  induction h1 with
  | nil => exact h2
  | cons G0 G1' G2' D0 D2' C0 C2' it tl h1 h2' hne hc h12 h1c h2c hs1 hs2 hGeq _ ih =>
    exact TwoChain.cons G0 G1' G2 D0 D2 C0 C2 it (tl ++ s2) h1 h2' hne hc h12 h1c h2c hs1 hs2 hGeq (ih h2)

/-- Convert any chronological `TwoChain` into a `DelChainValid ∅ ∅ 2` + `TwoState` + exact invariants! -/
lemma twoChain_props {M : Finset (Fin n)} {G0 Gfin : SimpleGraph (Fin n)} [inst0 : DecidableRel G0.Adj]
    {D0 Dfin C0 Cfin : Finset (Fin n)} {q0 : ℕ} {sched : List (TwoItem n)}
    (hch : TwoChain M G0 Gfin D0 Dfin C0 Cfin sched) (hst : TwoState G0 D0 C0 M q0) :
    ∃ (q : ℕ) (recs : List (DelRec n)) (_ : DecidableRel Gfin.Adj),
      q + sched.length = q0 ∧ recs.length = sched.length ∧
      TwoState Gfin Dfin Cfin M q ∧
      DelChainValid ∅ ∅ 2 G0 Gfin D0 Dfin C0 Cfin recs ∧
      Dfin ⊆ D0 ∧ Cfin ⊆ C0 ∧
      (∀ y ∈ Dfin, ∀ c' ∈ Cfin, Gfin.Adj y c' ↔ G0.Adj y c') ∧
      (∀ y ∈ D0 \ Dfin, ∀ c' ∈ Cfin, ¬ G0.Adj y c') ∧
      (∀ x ∈ Dfin, ∀ y ∈ Dfin, Gfin.Adj x y → ReachIn G0 D0 x y) := by
  induction hch generalizing q0 inst0 with
  | nil G0 D0 C0 =>
    exact ⟨q0, [], inst0, by simp, rfl, hst, ⟨rfl, rfl, rfl⟩, Subset.rfl, Subset.rfl,
      fun _ _ _ _ => Iff.rfl, fun y hy => (notMem_empty y (Finset.sdiff_self D0 ▸ hy)).elim,
      fun x hx y hy hxy => ReachIn.step (ReachIn.refl hx) hy hxy⟩
  | @cons G0 G1 G2 D0 D2 C0 C2 it tl hu1 hu2 hne hc h12 h1c h2c hs1 hs2 hGsp htl ih =>
    have hqPos : 1 ≤ q0 := by
      have : 1 ≤ C0.card := card_pos.mpr ⟨it.c, (mem_sdiff.mp hc).1⟩
      have := hst.hCcard; omega
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hqPos
    have hd1 : degIn G0 (D0 \ {it.u1, it.u2}) it.u1 ≤ 1 := by
      have hsp := degIn_sdiff G0 (insert_subset hu1 (singleton_subset_iff.mpr hu2)) it.u1
      have h1 : 1 ≤ degIn G0 ({it.u1, it.u2} : Finset (Fin n)) it.u1 :=
        card_pos.mpr ⟨it.u2, (mem_nbrsIn G0).mpr ⟨mem_insert_of_mem (mem_singleton_self _), h12⟩⟩
      have h2 := hst.hDdeg it.u1 hu1; omega
    have hd2 : degIn G0 (D0 \ {it.u1, it.u2}) it.u2 ≤ 1 := by
      have hsp := degIn_sdiff G0 (insert_subset hu1 (singleton_subset_iff.mpr hu2)) it.u2
      have h1 : 1 ≤ degIn G0 ({it.u1, it.u2} : Finset (Fin n)) it.u2 :=
        card_pos.mpr ⟨it.u1, (mem_nbrsIn G0).mpr ⟨mem_insert_self _ _, h12.symm⟩⟩
      have h2 := hst.hDdeg it.u2 hu2; omega
    have hGeq : G1 = splicePair G0 (D0 \ {it.u1, it.u2}) it.u1 it.u2 :=
      isSplicePair_eq_splicePair hd1 hd2 hGsp
    subst hGeq
    obtain ⟨hst1, hrec1, hOut1, hReach1⟩ := twoStep_spec G0 hst hu1 hu2 hne hc h12 h1c h2c hs1 hs2
    obtain ⟨q, recsTl, instFin, hqEq, hlenEq, hstFin, hchainTl, hDsub, hCsub, hAdjC, hDelNoC, hReachTl⟩ := ih hst1
    have hrecChain : DelChainValid ∅ ∅ 2 G0 (splicePair G0 (D0 \ {it.u1, it.u2}) it.u1 it.u2)
        D0 (D0 \ {it.u1, it.u2}) C0 (C0.erase it.c) [⟨{it.u1, it.u2}, it.c, G0, splicePair G0 (D0 \ {it.u1, it.u2}) it.u1 it.u2, D0, C0, inst0⟩] :=
      ⟨hrec1, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
    refine ⟨q, recsTl ++ [⟨{it.u1, it.u2}, it.c, G0, splicePair G0 (D0 \ {it.u1, it.u2}) it.u1 it.u2, D0, C0, inst0⟩],
      instFin, by simp; omega, by simp [hlenEq], hstFin,
      delChain_append hrecChain hchainTl,
      Subset.trans hDsub sdiff_subset, Subset.trans hCsub (erase_subset _ _),
      fun y hy c' hc' => (hAdjC y hy c' hc').trans
        (hOut1 y c' (Or.inr fun h => Finset.disjoint_left.mp hst.hDC (sdiff_subset h) (mem_of_mem_erase (hCsub hc')))),
      fun y hy c' hc' => by
        obtain ⟨hyD0, hyNot2⟩ := mem_sdiff.mp hy
        by_cases hyT : y ∈ ({it.u1, it.u2} : Finset (Fin n))
        · rcases mem_insert.mp hyT with rfl | hy2
          · exact hs1 c' (hCsub hc')
          · rw [mem_singleton.mp hy2]; exact hs2 c' (hCsub hc')
        · have hyD1 : y ∈ D0 \ {it.u1, it.u2} := mem_sdiff.mpr ⟨hyD0, hyT⟩
          intro hadj
          exact hDelNoC y (mem_sdiff.mpr ⟨hyD1, hyNot2⟩) c' hc'
            ((hOut1 y c' (Or.inr fun h => Finset.disjoint_left.mp hst.hDC (sdiff_subset h) (mem_of_mem_erase (hCsub hc')))).mpr hadj),
      fun x hx y hy hxy => ?_⟩
    have hLift : ∀ u v, ReachIn (splicePair G0 (D0 \ {it.u1, it.u2}) it.u1 it.u2) (D0 \ {it.u1, it.u2}) u v →
        ReachIn G0 D0 u v := by
      intro u v hr
      induction hr with
      | refl hx' => exact ReachIn.refl (sdiff_subset hx')
      | @step a b hxa hb1 hab ih' =>
        have ha1 : a ∈ D0 \ {it.u1, it.u2} := by
          cases hxa with
          | refl h => exact h
          | step _ h _ => exact h
        have hRtrans : ∀ {u1 v1 w1 : Fin n}, ReachIn G0 D0 u1 v1 → ReachIn G0 D0 v1 w1 → ReachIn G0 D0 u1 w1 := by
          intro u1 v1 w1 h1 h2
          induction h2 with
          | refl _ => exact h1
          | step _ hmem hadj ih'' => exact ReachIn.step ih'' hmem hadj
        exact hRtrans ih' (hReach1 a ha1 b hb1 hab)
    exact hLift x y (hReachTl x hx y hy hxy)

/-- Exhausted `b = 2` state with an exact `TwoChain` schedule! -/
structure TwoExhaust (G0 : SimpleGraph (Fin n)) [DecidableRel G0.Adj]
    (B X0 M : Finset (Fin n)) (s : ℕ) : Type where
  Gcur : SimpleGraph (Fin n)
  instGcur : DecidableRel Gcur.Adj
  Dcur : Finset (Fin n)
  Ccur : Finset (Fin n)
  q : ℕ
  sched : List (TwoItem n)
  hchain : TwoChain M G0 Gcur B Dcur X0 Ccur sched
  hq : q + sched.length = s
  hst : @TwoState n Gcur instGcur Dcur Ccur M q
  hDsub : Dcur ⊆ B
  hCsub : Ccur ⊆ X0
  hAdjC : ∀ y ∈ Dcur, ∀ c' ∈ Ccur, Gcur.Adj y c' ↔ G0.Adj y c'
  hDelNoC : ∀ y ∈ B \ Dcur, ∀ c' ∈ Ccur, ¬ G0.Adj y c'
  hAllHit : ∀ y ∈ Dcur, ∃ c' ∈ Ccur, G0.Adj y c'
  hNoMarkSolo : ∀ m ∈ M, ∀ y ∈ Dcur, ¬ (G0.Adj y m ∧ ∀ c' ∈ Ccur.erase m, ¬ G0.Adj y c')
  hUnmSolos : ∀ c' ∈ Ccur \ M, (Dcur.filter fun y => G0.Adj y c' ∧ ∀ c'' ∈ Ccur.erase c', ¬ G0.Adj y c'').card ≤ 1

attribute [instance] TwoExhaust.instGcur

set_option maxHeartbeats 1800000 in
/-- Exhaust `TwoChain` starting from an already-partially-reduced `(Gstart, Dstart, Cstart)` reached via
`sched0` from `(G, B, X0)`: either returns a valid `PhaseExit` (`calls = 0`) OR returns a `TwoExhaust`
extending `sched0`! -/
theorem exhaustTwoFrom {V B Dstart Cstart : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {S X : Fin r} {t : Tree r} {c : Fin n → Fin r}
    {Gstart : SimpleGraph (Fin n)} [DecidableRel Gstart.Adj] {qStart : ℕ} {sched0 : List (TwoItem n)}
    (st : PhaseState G V A S 2 s c B) (hX : X ∈ A.erase S)
    (ht : Valid A S (AccessTree.edge G (V \ B) c) t) (hXleaf : X ∉ internal A S t)
    (hbip0 : IsBipartiteOn G B) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hch0 : TwoChain (movable G (V \ B) c A X) G Gstart B Dstart (colorClassOn (V \ B) c X) Cstart sched0)
    (hq0 : qStart + sched0.length = s) :
    (∃ (ex : PhaseExit n r) (calls : ℕ), ex.Valid G V A s ∧ calls = 0) ∨
    Nonempty { exh : TwoExhaust G B (colorClassOn (V \ B) c X) (movable G (V \ B) c A X) s //
      sched0.length ≤ exh.sched.length ∧ (exh.sched.length = sched0.length → exh.Dcur = Dstart ∧ exh.Ccur = Cstart) } := by
  set U := V \ B
  set X0 := colorClassOn U c X
  set M := movable G U c A X
  have hAS : A ≠ {S} := fun e => by have h1 := mem_erase.mp hX; rw [e] at h1; exact h1.1 (mem_singleton.mp h1.2)
  have hSt0 : TwoState G B X0 M s := twoState_of_phase G st hd hX hbip0
  have hMsubIf : (if A = {S} then ∅ else M) = M := ite_eq_right hAS
  suffices h : ∀ (q : ℕ) (Gcur : SimpleGraph (Fin n))
      (Dcur Ccur : Finset (Fin n)) (sched : List (TwoItem n)),
      TwoChain M G Gcur B Dcur X0 Ccur sched → q + sched.length = s →
      (∃ (ex : PhaseExit n r) (calls : ℕ), ex.Valid G V A s ∧ calls = 0) ∨
      Nonempty { exh : TwoExhaust G B X0 M s //
        sched.length ≤ exh.sched.length ∧ (exh.sched.length = sched.length → exh.Dcur = Dcur ∧ exh.Ccur = Ccur) } from
    h qStart Gstart Dstart Cstart sched0 hch0 hq0
  intro q
  induction q with
  | zero =>
    intro Gcur Dcur Ccur sched hch hq
    obtain ⟨q', recs, instCur, hq', hlen', hstCur, hdel, hDsub, hCsub, _, _, _⟩ := twoChain_props hch hSt0
    have hq0' : q' = 0 := by omega
    subst hq0'
    obtain ⟨v, hvDcur⟩ : Dcur.Nonempty := card_pos.mp (by rw [hstCur.hDcard]; omega)
    have hCempty : Ccur = ∅ := card_eq_zero.mp hstCur.hCcard
    have hDerc : (Dcur.erase v).card = 2 * 0 := by rw [card_erase_of_mem hvDcur, hstCur.hDcard]
    have hg : IsEqualOn Gcur (Dcur.erase v) 2 (balanceTwo Gcur (Dcur.erase v) 0) :=
      balanceTwo_spec Gcur hDerc (isBipartiteOn_subset Gcur (erase_subset _ _) hstCur.hBip)
        (fun x hx => (degIn_mono Gcur (erase_subset _ _) x).trans (hstCur.hDdeg x (mem_of_mem_erase hx)))
    exact Or.inl ⟨_, 0, localExit_miss_fn_spec G (hB := hB) st (Or.inr ⟨hX, ht, hXleaf⟩)
      hdel (by omega) hstCur.hDcard (by rw [hstCur.hCcard, hlen', st.full X hX]; omega)
      (hMsubIf ▸ hstCur.hMC) hvDcur (fun c' hc' => by simp [hCempty] at hc') hstCur.hCind hg, rfl⟩
  | succ q ih =>
    intro Gcur Dcur Ccur sched hch hq
    obtain ⟨q', recs, instCur, hq', hlen', hstCur, hdel, hDsub, hCsub, hAdjC, hDelNoC, _⟩ := twoChain_props hch hSt0
    have hqEq : q' = q + 1 := by omega
    subst hqEq
    -- 1. Missing center in `Ccur`?
    by_cases hmiss : ∃ v ∈ Dcur, ∀ c' ∈ Ccur, ¬ Gcur.Adj v c'
    · obtain ⟨v, hvDcur, hvmiss⟩ := hmiss
      have hDerc : (Dcur.erase v).card = 2 * (q + 1) := by rw [card_erase_of_mem hvDcur, hstCur.hDcard]; omega
      have hg : IsEqualOn Gcur (Dcur.erase v) 2 (balanceTwo Gcur (Dcur.erase v) (q + 1)) :=
        balanceTwo_spec Gcur hDerc (isBipartiteOn_subset Gcur (erase_subset _ _) hstCur.hBip)
          (fun x hx => (degIn_mono Gcur (erase_subset _ _) x).trans (hstCur.hDdeg x (mem_of_mem_erase hx)))
      exact Or.inl ⟨_, 0, localExit_miss_fn_spec G (hB := hB) st (Or.inr ⟨hX, ht, hXleaf⟩)
        hdel (by omega) hstCur.hDcard (by rw [hstCur.hCcard, hlen', st.full X hX]; omega)
        (hMsubIf ▸ hstCur.hMC) hvDcur hvmiss hstCur.hCind hg, rfl⟩
    · push Not at hmiss
      -- 2. Solo at a mark `m ∈ M`?
      by_cases hms : ∃ v ∈ Dcur, ∃ m ∈ M, Gcur.Adj v m ∧ ∀ c' ∈ Ccur.erase m, ¬ Gcur.Adj v c'
      · obtain ⟨v, hvDcur, m, hmM, _, hvonly⟩ := hms
        have hDerc : (Dcur.erase v).card = 2 * (q + 1) := by rw [card_erase_of_mem hvDcur, hstCur.hDcard]; omega
        have hg : IsEqualOn Gcur (Dcur.erase v) 2 (balanceTwo Gcur (Dcur.erase v) (q + 1)) :=
          balanceTwo_spec Gcur hDerc (isBipartiteOn_subset Gcur (erase_subset _ _) hstCur.hBip)
            (fun x hx => (degIn_mono Gcur (erase_subset _ _) x).trans (hstCur.hDdeg x (mem_of_mem_erase hx)))
        exact Or.inl ⟨_, 0, localExit_markSolo_fn_spec G (hB := hB) st (Or.inr ⟨hX, ht, hXleaf⟩)
          hdel (by omega) hstCur.hDcard (by rw [hstCur.hCcard, hlen', st.full X hX]; omega)
          (by rw [hMsubIf]; exact hstCur.hMC) hvDcur (by rw [hMsubIf]; exact hmM) hvonly hstCur.hCind hg, rfl⟩
      · push Not at hms
        -- 3. Adjacent pair of solos at an unmarked `c0 ∈ Ccur \ M` → splice & recurse!
        by_cases hadjPair : ∃ c0 ∈ Ccur \ M, ∃ u1 ∈ Dcur, ∃ u2 ∈ Dcur,
            u1 ≠ u2 ∧ Gcur.Adj u1 u2 ∧ Gcur.Adj u1 c0 ∧ Gcur.Adj u2 c0 ∧
            (∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj u1 c') ∧ (∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj u2 c')
        · obtain ⟨c0, hc0, u1, hu1, u2, hu2, hne, h12, h1c, h2c, hs1, hs2⟩ := hadjPair
          let it : TwoItem n := ⟨u1, u2, c0⟩
          have hd1 : degIn Gcur (Dcur \ {u1, u2}) u1 ≤ 1 := by
            have hsp := degIn_sdiff Gcur (insert_subset hu1 (singleton_subset_iff.mpr hu2)) u1
            have h1 : 1 ≤ degIn Gcur ({u1, u2} : Finset (Fin n)) u1 :=
              card_pos.mpr ⟨u2, (mem_nbrsIn Gcur).mpr ⟨mem_insert_of_mem (mem_singleton_self _), h12⟩⟩
            have h2 := hstCur.hDdeg u1 hu1; omega
          have hd2 : degIn Gcur (Dcur \ {u1, u2}) u2 ≤ 1 := by
            have hsp := degIn_sdiff Gcur (insert_subset hu1 (singleton_subset_iff.mpr hu2)) u2
            have h1 : 1 ≤ degIn Gcur ({u1, u2} : Finset (Fin n)) u2 :=
              card_pos.mpr ⟨u1, (mem_nbrsIn Gcur).mpr ⟨mem_insert_self _ _, h12.symm⟩⟩
            have h2 := hstCur.hDdeg u2 hu2; omega
          have hStep : TwoChain M Gcur (splicePair Gcur (Dcur \ {u1, u2}) u1 u2)
              Dcur (Dcur \ {u1, u2}) Ccur (Ccur.erase c0) [it] :=
            TwoChain.cons Gcur _ _ Dcur _ Ccur _ it [] hu1 hu2 hne hc0 h12 h1c h2c hs1 hs2
              (splicePair_spec Gcur hd1 hd2).2 (TwoChain.nil _ _ _)
          rcases ih (splicePair Gcur (Dcur \ {u1, u2}) u1 u2) (Dcur \ {u1, u2}) (Ccur.erase c0) (sched ++ [it])
              (twoChain_append hch hStep) (by simp; omega) with hex | ⟨⟨exh, hle, _⟩⟩
          · exact Or.inl hex
          · right; exact ⟨⟨exh, by simp at hle; omega, fun heq => by simp at hle; omega⟩⟩
        · push Not at hadjPair
          -- 4. Any unmarked `c0 ∈ Ccur \ M` with `≥ 2` solos → independent → `KKMS.lem_solos` → `localExit_twoSoloReplace`!
          by_cases htwoSol : ∃ c0 ∈ Ccur \ M,
              2 ≤ (Dcur.filter fun y => Gcur.Adj y c0 ∧ ∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj y c').card
          · obtain ⟨c0, hc0, hSolGe⟩ := htwoSol
            set Solos := Dcur.filter fun y => Gcur.Adj y c0 ∧ ∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj y c'
            have hc0C : c0 ∈ Ccur := (mem_sdiff.mp hc0).1
            have hc0NotD : c0 ∉ Dcur := Finset.disjoint_right.mp hstCur.hDC hc0C
            have hSolInd : IsIndep Gcur Solos := fun v hv w hw hvw => by
              obtain ⟨c', hc', hwc'⟩ := hadjPair c0 hc0 v (mem_filter.mp hv).1 w (mem_filter.mp hw).1
                (Gcur.ne_of_adj hvw) hvw (mem_filter.mp hv).2.1 (mem_filter.mp hw).2.1 (mem_filter.mp hv).2.2
              exact (mem_filter.mp hw).2.2 c' hc' hwc'
            have hSolSub : Solos ⊆ nbrsIn Gcur Dcur c0 := fun y hy =>
              (mem_nbrsIn Gcur).mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1.symm⟩
            have hSolLe3 : Solos.card ≤ 3 := (card_le_card hSolSub).trans (hstCur.hCdeg c0 hc0)
            have hSolCard : Solos.card = 2 ∨ Solos.card = 3 := by omega
            have hTwoCase : Solos.card = 2 → ∀ z ∈ nbrsIn Gcur Dcur c0, z ∉ Solos → degIn Gcur Dcur z ≤ 1 := by
              intro _ z hz hzNot
              obtain ⟨hzD, hcz⟩ := (mem_nbrsIn Gcur).mp hz
              have hCge2 : 2 ≤ degIn Gcur Ccur z := by
                have hex : ∃ c' ∈ Ccur.erase c0, Gcur.Adj z c' := by
                  by_contra hno; push Not at hno
                  exact hzNot (mem_filter.mpr ⟨hzD, hcz.symm, hno⟩)
                obtain ⟨c', hc', hzc'⟩ := hex
                have hpair : ({c0, c'} : Finset (Fin n)) ⊆ nbrsIn Gcur Ccur z :=
                  insert_subset ((mem_nbrsIn Gcur).mpr ⟨hc0C, hcz.symm⟩)
                    (singleton_subset_iff.mpr ((mem_nbrsIn Gcur).mpr ⟨mem_of_mem_erase hc', hzc'⟩))
                have := card_le_card hpair; rwa [card_pair (mem_erase.mp hc').1.symm] at this
              have ht' := hstCur.hTot z hzD; omega
            obtain ⟨v, hvSol, w, hwSol, hvwne, P, hPsub, hPcard, hPi, hQi⟩ :=
              KKMS.lem_solos Gcur hstCur.hDcard hstCur.hBip hstCur.hDdeg hc0NotD
                (hstCur.hCdeg c0 hc0) hSolSub hSolInd hSolCard hTwoCase
            set D'' := insert c0 ((Dcur.erase v).erase w)
            let g' : Fin n → Fin 2 := fun x => if x ∈ P then ⟨0, by omega⟩ else ⟨1, by omega⟩
            have hD''card : D''.card = 2 * (q + 1) := by
              rw [card_insert_of_notMem (fun h => hc0NotD (mem_of_mem_erase (mem_of_mem_erase h))),
                card_erase_of_mem (mem_erase.mpr ⟨hvwne.symm, (mem_filter.mp hwSol).1⟩),
                card_erase_of_mem (mem_filter.mp hvSol).1, hstCur.hDcard]; omega
            have hg' : IsEqualOn Gcur D'' 2 g' := by
              refine ⟨fun x hx y hy hxy => ?_, ?_⟩
              · by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
                · exact (hPi x hxP y hyP hxy).elim
                · simp [g', hxP, hyP]
                · simp [g', hxP, hyP]
                · exact (hQi x (mem_sdiff.mpr ⟨hx, hxP⟩) y (mem_sdiff.mpr ⟨hy, hyP⟩) hxy).elim
              · have hc0' : colorClassOn D'' g' ⟨0, by omega⟩ = P := by
                  ext x; simp only [colorClassOn, mem_filter, g']
                  by_cases hxP : x ∈ P
                  · simp [hxP, hPsub hxP]
                  · simp [hxP]
                have hc1' : colorClassOn D'' g' ⟨1, by omega⟩ = D'' \ P := by
                  ext x; simp only [colorClassOn, mem_filter, mem_sdiff, g']
                  by_cases hxP : x ∈ P <;> simp [hxP]
                intro i j; fin_cases i <;> fin_cases j <;>
                  simp only [hc0', hc1', hPcard, card_sdiff_of_subset hPsub, hD''card] <;> omega
            exact Or.inl ⟨_, 0, localExit_twoSoloReplace_fn_spec G (hB := hB) st (Or.inr ⟨hX, ht, hXleaf⟩)
              hdel (by omega) hstCur.hDcard (by rw [hstCur.hCcard, hlen', st.full X hX]; omega)
              (hMsubIf ▸ hstCur.hMC) (mem_filter.mp hvSol).1 (mem_filter.mp hwSol).1
              (hMsubIf ▸ hc0) hvwne (hSolInd v hvSol w hwSol) (mem_filter.mp hvSol).2.2
              (mem_filter.mp hwSol).2.2 hstCur.hCind hg', rfl⟩
          · -- 5. Exhausted!
            push Not at htwoSol
            right
            refine ⟨⟨⟨Gcur, instCur, Dcur, Ccur, q + 1, sched, hch, hq, hstCur, hDsub, hCsub, hAdjC, hDelNoC,
              fun y hy => let ⟨c', hc', hadj⟩ := hmiss y hy; ⟨c', hc', (hAdjC y hy c' hc').mp hadj⟩,
              fun m hm y hy ⟨hym, honly⟩ => by
                obtain ⟨c', hc', hyc'⟩ := hms y hy m hm ((hAdjC y hy m (hstCur.hMC hm)).mpr hym)
                exact honly c' hc' ((hAdjC y hy c' (mem_of_mem_erase hc')).mp hyc'),
              fun c0 hc0 => by
                have hlt := htwoSol c0 hc0
                have heq : (Dcur.filter fun y => G.Adj y c0 ∧ ∀ c' ∈ Ccur.erase c0, ¬ G.Adj y c') =
                    (Dcur.filter fun y => Gcur.Adj y c0 ∧ ∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj y c') := by
                  ext y; simp only [mem_filter]
                  exact and_congr_right fun hy => and_congr (hAdjC y hy c0 (mem_sdiff.mp hc0).1).symm
                    (forall_congr' fun c' => forall_congr' fun hc' => not_congr (hAdjC y hy c' (mem_of_mem_erase hc')).symm)
                rw [heq]; omega⟩, le_rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- Saved `b = 2` state bundling `HelperEnv` and its exhausted `TwoExhaust`. -/
structure SavedTwo (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (A : Finset (Fin r)) (s : ℕ) : Type where
  env : HelperEnv G V A 2 s
  exh : TwoExhaust G env.D (colorClassOn (V \ env.D) env.c env.X)
    (movable G (V \ env.D) env.c A env.X) s

namespace SavedTwo

variable {V : Finset (Fin n)} {A : Finset (Fin r)} (sv : SavedTwo G V A s)

def B : Finset (Fin n) := sv.env.D
def U0 : Finset (Fin n) := V \ sv.env.D
def X0 : Finset (Fin n) := colorClassOn (V \ sv.env.D) sv.env.c sv.env.X
def M : Finset (Fin n) := movable G (V \ sv.env.D) sv.env.c A sv.env.X
def D : Finset (Fin n) := sv.exh.Dcur
def C : Finset (Fin n) := sv.exh.Ccur
def m : ℕ := sv.exh.sched.length
def q : ℕ := sv.exh.q
def Y : Finset (Fin n) := sv.D.filter fun y => 2 ≤ degIn G sv.C y
def T : Finset (Fin n) := sv.D \ sv.Y
def UH : Finset (Fin n) := sv.env.Hs.biUnion fun H => usableClass sv.U0 sv.env.c sv.env.omitW H

lemma t_degC_eq_one {t : Fin n} (ht : t ∈ sv.T) : degIn G sv.C t = 1 := by
  obtain ⟨htD, htNotY⟩ := mem_sdiff.mp ht
  have hlt : degIn G sv.C t < 2 := by
    by_contra hge; exact htNotY (mem_filter.mpr ⟨htD, Nat.not_lt.mp hge⟩)
  obtain ⟨c', hc', htc'⟩ := sv.exh.hAllHit t htD
  have hpos : 1 ≤ degIn G sv.C t := card_pos.mpr ⟨c', (mem_nbrsIn G).mpr ⟨hc', htc'⟩⟩
  omega

/-- Unique surviving center `cT t ∈ C` of a solo survivor `t ∈ T`. -/
def cT (t : Fin n) : Fin n :=
  match (nbrsIn G sv.C t).sort (· ≤ ·) with
  | c :: _ => c
  | [] => t

lemma cT_spec {t : Fin n} (ht : t ∈ sv.T) :
    sv.cT G t ∈ sv.C \ sv.M ∧ nbrsIn G sv.C t = {sv.cT G t} ∧ G.Adj t (sv.cT G t) := by
  have h1 := sv.t_degC_eq_one G ht
  obtain ⟨c0, hc0⟩ := card_eq_one.mp h1
  have hsort : (nbrsIn G sv.C t).sort (· ≤ ·) = [c0] := by rw [hc0]; simp
  have hctEq : sv.cT G t = c0 := by unfold cT; rw [hsort]
  rw [hctEq]
  have hmem := (mem_nbrsIn G).mp (hc0.symm ▸ mem_singleton_self c0)
  have hnotM : c0 ∉ sv.M := fun hm => sv.exh.hNoMarkSolo c0 hm t (mem_sdiff.mp ht).1
    ⟨hmem.2, fun c' hc' hadj => (mem_erase.mp hc').1 (mem_singleton.mp (hc0 ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', hadj⟩))⟩
  exact ⟨mem_sdiff.mpr ⟨hmem.1, hnotM⟩, hc0, hmem.2⟩

lemma cT_injOn : Set.InjOn (sv.cT G) (sv.T : Set (Fin n)) := by
  intro t1 ht1 t2 ht2 heq
  obtain ⟨hc1, hnbr1, hadj1⟩ := sv.cT_spec G ht1
  obtain ⟨_, hnbr2, hadj2⟩ := sv.cT_spec G ht2
  have hle1 := sv.exh.hUnmSolos (sv.cT G t1) hc1
  have ht1in : t1 ∈ sv.D.filter (fun y => G.Adj y (sv.cT G t1) ∧ ∀ c'' ∈ sv.C.erase (sv.cT G t1), ¬ G.Adj y c'') :=
    mem_filter.mpr ⟨(mem_sdiff.mp ht1).1, hadj1, fun c'' hc'' hadj =>
      (mem_erase.mp hc'').1 (mem_singleton.mp (hnbr1 ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc'', hadj⟩))⟩
  have ht2in : t2 ∈ sv.D.filter (fun y => G.Adj y (sv.cT G t1) ∧ ∀ c'' ∈ sv.C.erase (sv.cT G t1), ¬ G.Adj y c'') :=
    mem_filter.mpr ⟨(mem_sdiff.mp ht2).1, heq ▸ hadj2, fun c'' hc'' hadj =>
      (mem_erase.mp hc'').1 (mem_singleton.mp ((heq ▸ hnbr2) ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc'', hadj⟩))⟩
  exact card_le_one.mp hle1 t1 ht1in t2 ht2in

def U : Finset (Fin n) := sv.T.image (sv.cT G)
def Z : Finset (Fin n) := sv.C \ sv.U
def sigma : ℕ := ∑ c ∈ sv.U, (3 - degIn G sv.B c)

lemma degB_eq_degD_of_mem_C {c : Fin n} (hc : c ∈ sv.C) : degIn G sv.B c = degIn G sv.D c := by
  unfold degIn; congr 1; ext y; simp only [mem_nbrsIn]
  constructor
  · rintro ⟨hyB, hcy⟩
    refine ⟨?_, hcy⟩
    by_contra hyNotD
    exact sv.exh.hDelNoC y (mem_sdiff.mpr ⟨hyB, hyNotD⟩) c hc hcy.symm
  · rintro ⟨hyD, hcy⟩; exact ⟨sv.exh.hDsub hyD, hcy⟩

lemma U_sub_C_diff_M : sv.U ⊆ sv.C \ sv.M := fun c hc => by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hc; exact (sv.cT_spec G ht).1

lemma degB_le_three_of_mem_U {c : Fin n} (hc : c ∈ sv.U) : degIn G sv.B c ≤ 3 := by
  rw [sv.degB_eq_degD_of_mem_C G (mem_sdiff.mp (sv.U_sub_C_diff_M G hc)).1]
  have h1 := sv.exh.hst.hCdeg c (sv.U_sub_C_diff_M G hc)
  have heq' : nbrsIn sv.exh.Gcur sv.D c = nbrsIn G sv.D c := by
    ext y; simp only [mem_nbrsIn]
    exact and_congr_right fun hy => by
      rw [sv.exh.Gcur.adj_comm, G.adj_comm]
      exact sv.exh.hAdjC y hy c (mem_sdiff.mp (sv.U_sub_C_diff_M G hc)).1
  change (nbrsIn sv.exh.Gcur sv.D c).card ≤ 3 at h1
  unfold degIn; rwa [heq'] at h1

/-- **Eq. (9.5) (`eq:capacitytwo`) & helper excess bound**:
all three capacity bounds + `T.card + Z.card = q` + `Y.card = q + Z.card + 1`! -/
theorem capacity_bounds (hd : ∀ x ∈ V, degIn G V x ≤ r) :
    let h := sv.env.Hs.card
    sv.U.card = sv.T.card ∧
    sv.T.card + sv.Z.card = sv.q ∧
    sv.Y.card = sv.q + sv.Z.card + 1 ∧
    1 ≤ sv.q ∧
    crossEdges G sv.UH sv.Z + sv.sigma + 2 ≤ h * sv.Z.card ∧
    crossEdges G sv.UH sv.U ≤ h * sv.T.card + sv.sigma ∧
    crossEdges G sv.UH sv.C + 2 ≤ h * sv.q ∧
    (∀ c ∈ sv.U, ∑ H ∈ sv.env.Hs, (degIn G (colorClassOn sv.U0 sv.env.c H) c - 1) ≤ 3 - degIn G sv.B c) := by
  set h := sv.env.Hs.card
  have hUcard : sv.U.card = sv.T.card := card_image_of_injOn (sv.cT_injOn G)
  have hUsubC : sv.U ⊆ sv.C := Subset.trans (sv.U_sub_C_diff_M G) sdiff_subset
  have hTZ : sv.T.card + sv.Z.card = sv.q := by
    rw [← hUcard]; change sv.U.card + (sv.C \ sv.U).card = sv.q
    rw [card_sdiff_of_subset hUsubC]
    have hle := card_le_card hUsubC
    have hCq : sv.C.card = sv.q := sv.exh.hst.hCcard
    omega
  have hYsubD : sv.Y ⊆ sv.D := filter_subset _ _
  have hYT : sv.Y.card + sv.T.card = 2 * sv.q + 1 := by
    change sv.Y.card + (sv.D \ sv.Y).card = 2 * sv.q + 1
    rw [card_sdiff_of_subset hYsubD]
    have hle := card_le_card hYsubD
    have hDq : sv.D.card = 2 * sv.q + 1 := sv.exh.hst.hDcard
    omega
  have hYeq : sv.Y.card = sv.q + sv.Z.card + 1 := by omega
  have hq1 : 1 ≤ sv.q := by
    have hDcard : sv.D.card = 2 * sv.q + 1 := sv.exh.hst.hDcard
    obtain ⟨y, hy⟩ : sv.D.Nonempty := card_pos.mp (by omega)
    obtain ⟨c', hc', _⟩ := sv.exh.hAllHit y hy
    have hpos : 1 ≤ sv.C.card := card_pos.mpr ⟨c', hc'⟩
    have hCq : sv.C.card = sv.q := sv.exh.hst.hCcard
    omega
  have hDegSumUH : ∀ x ∈ sv.X0, degIn G sv.B x + degIn G sv.UH x ≤ h + 4 := fun x hx => by
    have hdb := (sv.env.degree_bounds G hd).1 x hx
    have hEq : ∑ H ∈ sv.env.Hs, degIn G (usableClass sv.U0 sv.env.c sv.env.omitW H) x = degIn G sv.UH x := by
      unfold UH degIn nbrsIn
      have hf : (sv.env.Hs.biUnion fun H => usableClass sv.U0 sv.env.c sv.env.omitW H).filter (G.Adj x) =
          sv.env.Hs.biUnion fun H => (usableClass sv.U0 sv.env.c sv.env.omitW H).filter (G.Adj x) := by
        ext u; simp only [mem_filter, mem_biUnion]
        exact ⟨fun ⟨⟨H, hH, hu⟩, ha⟩ => ⟨H, hH, hu, ha⟩, fun ⟨H, hH, hu, ha⟩ => ⟨⟨H, hH, hu⟩, ha⟩⟩
      rw [hf, card_biUnion]
      intro H1 _ H2 _ hne
      refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
      have h1 := (mem_filter.mp (usableClass_subset sv.U0 sv.env.c sv.env.omitW H1 (mem_filter.mp hu1).1)).2
      have h2 := (mem_filter.mp (usableClass_subset sv.U0 sv.env.c sv.env.omitW H2 (mem_filter.mp hu2).1)).2
      exact hne (h1.symm.trans h2)
    have hdb' : degIn G sv.B x + degIn G sv.UH x ≤ 2 + h + 2 := by rw [← hEq]; exact hdb
    omega
  -- Count `crossEdges G sv.B sv.Z = crossEdges G sv.D sv.Z ≥ 4 * sv.Z.card + 2 + sv.sigma`!
  have hDC_ge : 2 * sv.Y.card + sv.T.card ≤ crossEdges G sv.D sv.C := by
    have hsplit : crossEdges G sv.D sv.C = crossEdges G sv.Y sv.C + crossEdges G sv.T sv.C := by
      have hdisj : Disjoint sv.Y sv.T := disjoint_sdiff_self_right
      rw [← crossEdges_union_left G hdisj]
      congr 1; exact (union_sdiff_of_subset hYsubD).symm
    rw [hsplit]
    have hYge : 2 * sv.Y.card ≤ crossEdges G sv.Y sv.C := by
      unfold crossEdges; calc 2 * sv.Y.card = ∑ _y ∈ sv.Y, 2 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun y hy => (mem_filter.mp hy).2
    have hTge : sv.T.card ≤ crossEdges G sv.T sv.C := by
      unfold crossEdges; calc sv.T.card = ∑ _t ∈ sv.T, 1 := by simp
        _ ≤ _ := sum_le_sum fun t ht => by rw [sv.t_degC_eq_one G ht]
    omega
  have hCD_split : crossEdges G sv.D sv.C = crossEdges G sv.D sv.U + crossEdges G sv.D sv.Z := by
    have hdisj : Disjoint sv.U sv.Z := disjoint_sdiff_self_right
    rw [crossEdges_comm G sv.D sv.C, crossEdges_comm G sv.D sv.U, crossEdges_comm G sv.D sv.Z,
      ← crossEdges_union_left G hdisj, show sv.U ∪ sv.Z = sv.C from union_sdiff_of_subset hUsubC]
  have hDU_sigma : crossEdges G sv.D sv.U + sv.sigma = 3 * sv.T.card := by
    rw [crossEdges_comm]; unfold crossEdges sigma
    rw [← sum_add_distrib]
    calc ∑ c ∈ sv.U, (degIn G sv.D c + (3 - degIn G sv.B c))
        = ∑ _c ∈ sv.U, 3 := sum_congr rfl fun c hc => by
            rw [← sv.degB_eq_degD_of_mem_C G (hUsubC hc)]
            have := sv.degB_le_three_of_mem_U G hc; omega
      _ = 3 * sv.T.card := by simp [hUcard, Nat.mul_comm]
  have hBZ_ge : 4 * sv.Z.card + 2 + sv.sigma ≤ crossEdges G sv.B sv.Z := by
    have hEq : crossEdges G sv.B sv.Z = crossEdges G sv.D sv.Z := by
      rw [crossEdges_comm, crossEdges_comm G sv.D sv.Z]; unfold crossEdges
      exact sum_congr rfl fun c hc => sv.degB_eq_degD_of_mem_C G (mem_sdiff.mp hc).1
    rw [hEq]; omega
  have hEZ : crossEdges G sv.UH sv.Z + sv.sigma + 2 ≤ h * sv.Z.card := by
    have hsum : crossEdges G sv.B sv.Z + crossEdges G sv.UH sv.Z ≤ (h + 4) * sv.Z.card := by
      rw [crossEdges_comm G sv.B sv.Z, crossEdges_comm G sv.UH sv.Z]
      unfold crossEdges; rw [← sum_add_distrib]
      calc _ ≤ ∑ _c ∈ sv.Z, (h + 4) := sum_le_sum fun c hc => hDegSumUH c (sv.exh.hCsub (mem_sdiff.mp hc).1)
        _ = (h + 4) * sv.Z.card := by simp [Nat.mul_comm]
    have hmul : (h + 4) * sv.Z.card = h * sv.Z.card + 4 * sv.Z.card := by ring
    omega
  have hU_immov_bound : ∀ c ∈ sv.U,
      degIn G sv.B c + ∑ H ∈ sv.env.Hs, degIn G (colorClassOn sv.U0 sv.env.c H) c ≤ h + 3 := fun c hc => by
    have hcCM := sv.U_sub_C_diff_M G hc
    have hdb := (sv.env.degree_bounds G hd).2 c (mem_sdiff.mpr ⟨sv.exh.hCsub (mem_sdiff.mp hcCM).1, (mem_sdiff.mp hcCM).2⟩)
    change degIn G sv.B c + ∑ H ∈ sv.env.Hs, degIn G (colorClassOn sv.U0 sv.env.c H) c ≤ 2 + h + 1 at hdb
    omega
  have hEU : crossEdges G sv.UH sv.U ≤ h * sv.T.card + sv.sigma := by
    rw [crossEdges_comm]; unfold crossEdges sigma
    have hpw : ∀ c ∈ sv.U, degIn G sv.UH c ≤ h + (3 - degIn G sv.B c) := fun c hc => by
      have h1 := hU_immov_bound c hc
      have h2 : degIn G sv.UH c ≤ ∑ H ∈ sv.env.Hs, degIn G (colorClassOn sv.U0 sv.env.c H) c := by
        have hEq : degIn G sv.UH c = ∑ H ∈ sv.env.Hs, degIn G (usableClass sv.U0 sv.env.c sv.env.omitW H) c := by
          unfold UH degIn nbrsIn
          have hf : (sv.env.Hs.biUnion fun H => usableClass sv.U0 sv.env.c sv.env.omitW H).filter (G.Adj c) =
              sv.env.Hs.biUnion fun H => (usableClass sv.U0 sv.env.c sv.env.omitW H).filter (G.Adj c) := by
            ext u; simp only [mem_filter, mem_biUnion]
            exact ⟨fun ⟨⟨H, hH, hu⟩, ha⟩ => ⟨H, hH, hu, ha⟩, fun ⟨H, hH, hu, ha⟩ => ⟨⟨H, hH, hu⟩, ha⟩⟩
          rw [hf, card_biUnion]
          intro H1 _ H2 _ hne
          refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
          have ha := (mem_filter.mp (usableClass_subset sv.U0 sv.env.c sv.env.omitW H1 (mem_filter.mp hu1).1)).2
          have hb := (mem_filter.mp (usableClass_subset sv.U0 sv.env.c sv.env.omitW H2 (mem_filter.mp hu2).1)).2
          exact hne (ha.symm.trans hb)
        rw [hEq]; exact sum_le_sum fun H _ => degIn_mono G (usableClass_subset sv.U0 sv.env.c sv.env.omitW H) c
      have h3 := sv.degB_le_three_of_mem_U G hc
      omega
    calc ∑ c ∈ sv.U, degIn G sv.UH c ≤ ∑ c ∈ sv.U, (h + (3 - degIn G sv.B c)) := sum_le_sum hpw
      _ = h * sv.T.card + ∑ c ∈ sv.U, (3 - degIn G sv.B c) := by rw [sum_add_distrib]; simp [hUcard, Nat.mul_comm]
  have hEC : crossEdges G sv.UH sv.C + 2 ≤ h * sv.q := by
    have hsp : crossEdges G sv.UH sv.C = crossEdges G sv.UH sv.U + crossEdges G sv.UH sv.Z := by
      have hdisj : Disjoint sv.U sv.Z := disjoint_sdiff_self_right
      rw [crossEdges_comm G sv.UH sv.C, crossEdges_comm G sv.UH sv.U, crossEdges_comm G sv.UH sv.Z,
        ← crossEdges_union_left G hdisj, show sv.U ∪ sv.Z = sv.C from union_sdiff_of_subset hUsubC]
    rw [hsp, ← hTZ, Nat.mul_add]; omega
  have hHexcess : ∀ c ∈ sv.U, ∑ H ∈ sv.env.Hs, (degIn G (colorClassOn sv.U0 sv.env.c H) c - 1) ≤ 3 - degIn G sv.B c := by
    intro c hc
    have hcCM := sv.U_sub_C_diff_M G hc
    have hcX0 : c ∈ sv.X0 := sv.exh.hCsub (mem_sdiff.mp hcCM).1
    have hcImmov : c ∉ sv.M := (mem_sdiff.mp hcCM).2
    have hhit : ∀ H ∈ sv.env.Hs, 1 ≤ degIn G (colorClassOn sv.U0 sv.env.c H) c := fun H hH => by
      by_contra h0
      have hmiss : ∀ w ∈ colorClassOn sv.U0 sv.env.c H, ¬ G.Adj c w := fun w hw hcw => by
        have : 1 ≤ degIn G (colorClassOn sv.U0 sv.env.c H) c := card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hw, hcw⟩⟩
        omega
      exact hcImmov (mem_filter.mpr ⟨hcX0, H, mem_of_mem_erase (sv.env.hHs hH),
        fun e => sv.env.hXnotHs (e ▸ hH), hmiss⟩)
    have hsum1 : (∑ H ∈ sv.env.Hs, (degIn G (colorClassOn sv.U0 sv.env.c H) c - 1)) + h =
        ∑ H ∈ sv.env.Hs, degIn G (colorClassOn sv.U0 sv.env.c H) c := by
      have : h = ∑ _H ∈ sv.env.Hs, 1 := by simp [h]
      rw [this, ← sum_add_distrib]
      exact sum_congr rfl fun H hH => by have := hhit H hH; omega
    have h1 := hU_immov_bound c hc
    have h3 := sv.degB_le_three_of_mem_U G hc
    omega
  exact ⟨hUcard, hTZ, hYeq, hq1, hEZ, hEU, hEC, hHexcess⟩

end SavedTwo

/-! ### 3. Lemma 9.9 (`lem:replay`): Replaying a saved `TwoChain` with isolated-edge replacements -/

/-- Vertices deleted by a `TwoItem` list. -/
def schedVerts (ls : List (TwoItem n)) : Finset (Fin n) :=
  ls.foldr (fun it acc => insert it.u1 (insert it.u2 acc)) ∅

lemma mem_schedVerts {ls : List (TwoItem n)} {x : Fin n} :
    x ∈ schedVerts ls ↔ ∃ it ∈ ls, x = it.u1 ∨ x = it.u2 := by
  induction ls with
  | nil => simp [schedVerts]
  | cons it tl ih =>
    simp only [schedVerts, List.foldr_cons, mem_insert, List.mem_cons]
    constructor
    · rintro (rfl | rfl | hx)
      · exact ⟨it, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨it, Or.inl rfl, Or.inr rfl⟩
      · obtain ⟨it', hit', h⟩ := ih.mp hx; exact ⟨it', Or.inr hit', h⟩
    · rintro ⟨it', rfl | htl, h⟩
      · rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (ih.mpr ⟨it', htl, h⟩))

lemma twoChain_verts_in_D0 {M : Finset (Fin n)} {G0 Gcur : SimpleGraph (Fin n)}
    {D0 Dcur C0 Ccur : Finset (Fin n)} {sched : List (TwoItem n)}
    (hch : TwoChain M G0 Gcur D0 Dcur C0 Ccur sched) :
    schedVerts sched ⊆ D0 ∧ Dcur = D0 \ schedVerts sched := by
  induction hch with
  | nil => simp [schedVerts]
  | @cons G0 G1 G2 D0 D2 C0 C2 it tl hu1 hu2 _ _ _ _ _ _ _ _ htl ih =>
    obtain ⟨hsub, hDeq⟩ := ih
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [schedVerts, List.foldr_cons, mem_insert] at hx
      rcases hx with rfl | rfl | htlx
      · exact hu1
      · exact hu2
      · exact sdiff_subset (hsub htlx)
    · rw [hDeq]; ext x; simp only [schedVerts, List.foldr_cons, mem_sdiff, mem_insert, mem_singleton]
      tauto

set_option maxHeartbeats 1200000 in
omit [DecidableRel G.Adj] in
/-- Inductive step-by-step replay with exact `G_i`/`G'_i` agreement on `D_i ∩ D'_i` (Lemma 9.9). -/
lemma replayStepInd {M M1 : Finset (Fin n)} {G0 Gcur G'0 : SimpleGraph (Fin n)}
    [inst0 : DecidableRel G0.Adj] [inst'0 : DecidableRel G'0.Adj]
    {D0 Dcur D'0 C0 Ccur : Finset (Fin n)} {q0 : ℕ} {sched sched' : List (TwoItem n)}
    (hch : TwoChain M G0 Gcur D0 Dcur C0 Ccur sched)
    (hlen : sched'.length = sched.length)
    (hst0 : TwoState G0 D0 C0 M q0) (hst'0 : TwoState G'0 D'0 C0 M1 q0)
    (hAgree : ∀ x ∈ D0 ∩ D'0, ∀ y ∈ D0 ∩ D'0, G'0.Adj x y ↔ G0.Adj x y)
    (hCagree : ∀ x ∈ D'0, ∀ c ∈ C0, G'0.Adj x c ↔ G.Adj x c)
    (hCagree0 : ∀ x ∈ D0, ∀ c ∈ C0, G0.Adj x c ↔ G.Adj x c)
    (hRep : ∀ (i : ℕ) (hi : i < sched.length),
      let it := sched[i]
      let it' := sched'[i]'(by omega)
      it'.c = it.c ∧
      ((it' = it ∧ it.u1 ∈ D'0 ∧ it.u2 ∈ D'0) ∨
       (it'.u1 ∈ D'0 ∧ it'.u2 ∈ D'0 ∧ it'.u1 ≠ it'.u2 ∧ G'0.Adj it'.u1 it'.u2 ∧
        nbrsIn G'0 D'0 it'.u1 = {it'.u2} ∧ nbrsIn G'0 D'0 it'.u2 = {it'.u1} ∧
        (∀ c' ∈ C0, G.Adj it'.u1 c' ↔ c' = it.c) ∧ (∀ c' ∈ C0, G.Adj it'.u2 c' ↔ c' = it.c) ∧
        (nbrsIn G0 D0 it.u1 ⊆ {it.u2} ∨ nbrsIn G0 D0 it.u2 ⊆ {it.u1}) ∧
        (∀ j (hj : j < sched'.length), j ≠ i →
          it'.u1 ≠ sched'[j].u1 ∧ it'.u1 ≠ sched'[j].u2 ∧ it'.u2 ≠ sched'[j].u1 ∧ it'.u2 ≠ sched'[j].u2)))) :
    (∃ (G'mid : SimpleGraph (Fin n)) (_ : DecidableRel G'mid.Adj) (D'mid C'mid : Finset (Fin n))
        (pref : List (TwoItem n)) (v m : Fin n) (qMid : ℕ),
      TwoChain M1 G'0 G'mid D'0 D'mid C0 C'mid pref ∧
      qMid + pref.length = q0 ∧ TwoState G'mid D'mid C'mid M1 qMid ∧
      v ∈ D'mid ∧ m ∈ M1 ∧ G'mid.Adj v m ∧ ∀ c' ∈ C'mid.erase m, ¬ G'mid.Adj v c') ∨
    ∃ (G'fin : SimpleGraph (Fin n)) (_ : DecidableRel G'fin.Adj) (D'fin : Finset (Fin n)) (qFin : ℕ),
      TwoChain M1 G'0 G'fin D'0 D'fin C0 Ccur sched' ∧
      qFin + sched'.length = q0 ∧ TwoState G'fin D'fin Ccur M1 qFin ∧
      D'fin = D'0 \ schedVerts sched' ∧
      (∀ x ∈ Dcur ∩ D'fin, ∀ y ∈ Dcur ∩ D'fin, G'fin.Adj x y ↔ Gcur.Adj x y) := by
  induction hch generalizing G'0 D'0 q0 sched' inst0 inst'0 with
  | nil G0 D0 C0 =>
    cases sched' with
    | nil =>
      right; exact ⟨G'0, inst'0, D'0, q0, TwoChain.nil G'0 D'0 C0, by simp, hst'0, by simp [schedVerts], hAgree⟩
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
      -- First check `it'.u1, it'.u2 ∈ D'0`, `it'.u1 ≠ it'.u2`, `G'0.Adj it'.u1 it'.u2`, and solo at `it.c`!
      have hStepFacts : it'.u1 ∈ D'0 ∧ it'.u2 ∈ D'0 ∧ it'.u1 ≠ it'.u2 ∧ G'0.Adj it'.u1 it'.u2 ∧
          G'0.Adj it'.u1 it.c ∧ G'0.Adj it'.u2 it.c ∧
          (∀ c' ∈ C0.erase it.c, ¬ G'0.Adj it'.u1 c') ∧ (∀ c' ∈ C0.erase it.c, ¬ G'0.Adj it'.u2 c') := by
        rcases hCase0 with ⟨rfl, h1D', h2D'⟩ | ⟨h1D', h2D', hne', h12', _, _, hs1', hs2', _, _⟩
        · refine ⟨h1D', h2D', hne, (hAgree _ (mem_inter.mpr ⟨hu1, h1D'⟩) _ (mem_inter.mpr ⟨hu2, h2D'⟩)).mpr h12,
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
      -- If `it.c ∈ M1`, return the `markSolo` prefix exit immediately!
      by_cases hcM1 : it.c ∈ M1
      · left
        exact ⟨G'0, ‹_›, D'0, C0, [], it'.u1, it.c, q0, TwoChain.nil G'0 D'0 C0, by simp, hst'0,
          h1D', hcM1, h1c', hs1'⟩
      · -- Otherwise `it.c ∈ C0 \ M1`: advance both chains by 1 step!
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
        have hc'Mem : it'.c ∈ C0 \ M1 := hcEq ▸ mem_sdiff.mpr ⟨hcC0, hcM1⟩
        obtain ⟨hst'1, _, hOut'1, _⟩ := twoStep_spec G'0 hst'0 h1D' h2D' hne' hc'Mem h12'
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
        -- Prove exact `G'1`/`G1` agreement on `D1 ∩ D'1`!
        have hAgree1 : ∀ x ∈ D1 ∩ D'1, ∀ y ∈ D1 ∩ D'1, G'1.Adj x y ↔ G1.Adj x y := by
          intro x hx y hy
          obtain ⟨hx1, hx'1⟩ := mem_inter.mp hx
          obtain ⟨hy1, hy'1⟩ := mem_inter.mp hy
          rcases hCase0 with ⟨hitEq, h1D'', h2D''⟩ | ⟨_, _, _, _, hIso1, hIso2, _, _, hOldPen, _⟩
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
              · rintro (h | ⟨_, hx'D, hy'D, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
                · exact h
                · have : x = it'.u2 := mem_singleton.mp (hIso1 ▸ (mem_nbrsIn G'0).mpr ⟨sdiff_subset hx'D, h1⟩)
                  exact ((mem_sdiff.mp hx'D).2 (this ▸ mem_insert_of_mem (mem_singleton_self _))).elim
                · have : y = it'.u2 := mem_singleton.mp (hIso1 ▸ (mem_nbrsIn G'0).mpr ⟨sdiff_subset hy'D, h1⟩)
                  exact ((mem_sdiff.mp hy'D).2 (this ▸ mem_insert_of_mem (mem_singleton_self _))).elim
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
        -- Verify `hRep` passes cleanly to `tl` and `tl'`!
        have hRepTl : ∀ (i : ℕ) (hi : i < tl.length),
            let jt := tl[i]
            let jt' := tl'[i]'(by omega)
            jt'.c = jt.c ∧
            ((jt' = jt ∧ jt.u1 ∈ D'1 ∧ jt.u2 ∈ D'1) ∨
             (jt'.u1 ∈ D'1 ∧ jt'.u2 ∈ D'1 ∧ jt'.u1 ≠ jt'.u2 ∧ G'1.Adj jt'.u1 jt'.u2 ∧
              nbrsIn G'1 D'1 jt'.u1 = {jt'.u2} ∧ nbrsIn G'1 D'1 jt'.u2 = {jt'.u1} ∧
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
          rcases hjCase with ⟨hjEq, hj1D'0, hj2D'0⟩ | ⟨hj1D'0, hj2D'0, hjne', hj12', hjIso1, hjIso2, hjs1, hjs2, hjOld, hjDisj⟩
          · left
            have hNotT' : jt.u1 ∉ ({it'.u1, it'.u2} : Finset (Fin n)) ∧ jt.u2 ∉ ({it'.u1, it'.u2} : Finset (Fin n)) := by
              rcases hCase0 with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h0Disj⟩
              · exact ⟨(mem_sdiff.mp hjt1D1).2, (mem_sdiff.mp hjt2D1).2⟩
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
            have hIsoKeep : ∀ a b, a ∈ D'1 → b ∈ D'1 → nbrsIn G'0 D'0 a = {b} → nbrsIn G'1 D'1 a = {b} := by
              intro a b haD'1 hbD'1 haIso
              ext z; simp only [mem_nbrsIn, mem_singleton]
              constructor
              · rintro ⟨hzD'1, haz⟩
                rcases (hsp' a z).mp haz with h0 | ⟨_, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
                · exact mem_singleton.mp (haIso ▸ (mem_nbrsIn G'0).mpr ⟨sdiff_subset hzD'1, h0⟩)
                · have : it'.u1 = b := mem_singleton.mp (haIso ▸ (mem_nbrsIn G'0).mpr ⟨h1D', h1.symm⟩)
                  exact ((mem_sdiff.mp hbD'1).2 (this ▸ mem_insert_self _ _)).elim
                · have : it'.u2 = b := mem_singleton.mp (haIso ▸ (mem_nbrsIn G'0).mpr ⟨h2D', h2.symm⟩)
                  exact ((mem_sdiff.mp hbD'1).2 (this ▸ mem_insert_of_mem (mem_singleton_self _))).elim
              · intro hz; rw [hz]
                exact ⟨hbD'1, (hsp' a b).mpr (Or.inl ((mem_nbrsIn G'0).mp (haIso.symm ▸ mem_singleton_self b)).2)⟩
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
              hIsoKeep jt'.u1 jt'.u2 hj1D'1 hj2D'1 hjIso1,
              hIsoKeep jt'.u2 jt'.u1 hj2D'1 hj1D'1 hjIso2,
              fun c' hc' => hjs1 c' (mem_of_mem_erase hc'),
              fun c' hc' => hjs2 c' (mem_of_mem_erase hc'),
              hjOld.elim (fun h => Or.inl (hOldKeep jt.u1 jt.u2 hjt1D1 hjt2D1 h))
                (fun h => Or.inr (hOldKeep jt.u2 jt.u1 hjt2D1 hjt1D1 h)),
              fun j hj hji => by
                have h := hjDisj (j + 1) (by simp; omega) (by omega)
                simpa using h⟩
        have hst'1C1 : TwoState G'1 D'1 C1 M1 q' := by
          change TwoState G'1 D'1 (C0.erase it.c) M1 q'; exact hcEq ▸ hst'1
        rcases ih hlenTl hst1 hst'1C1 hAgree1 hCagree1 hCagree01 hRepTl with
            ⟨G'mid, instMid, D'mid, C'mid, pref, v, m, qMid, hchMid, hqMid, hstMid, hvMid, hmM1, hvm, hvonly⟩ |
            ⟨G'fin, instFin, D'fin, qFin, hchFin, hqFin, hstFin, hD'finEq, hAgreeFin⟩
        · left
          refine ⟨G'mid, instMid, D'mid, C'mid, it' :: pref, v, m, qMid,
            TwoChain.cons G'0 G'1 G'mid D'0 D'mid C0 C'mid it' pref h1D' h2D' hne' hc'Mem h12'
              (hcEq ▸ h1c') (hcEq ▸ h2c') (hcEq ▸ hs1') (hcEq ▸ hs2') hsp' (hcEq ▸ hchMid),
            by simp; omega, hstMid, hvMid, hmM1, hvm, hvonly⟩
        · right
          refine ⟨G'fin, instFin, D'fin, qFin,
            TwoChain.cons G'0 G'1 G'fin D'0 D'fin C0 C2 it' tl' h1D' h2D' hne' hc'Mem h12'
              (hcEq ▸ h1c') (hcEq ▸ h2c') (hcEq ▸ hs1') (hcEq ▸ hs2') hsp' (hcEq ▸ hchFin),
            by simp; omega, hstFin, ?_, hAgreeFin⟩
          rw [hD'finEq]; ext x; simp only [D'1, schedVerts, List.foldr_cons, mem_sdiff, mem_insert, mem_singleton]; tauto

private lemma savedTwo_mk_fields {V B1 : Finset (Fin n)} {A : Finset (Fin r)}
    {c1 : Fin n → Fin r} {X : Fin r} (env1 : HelperEnv G V A 2 s)
    (hc1 : env1.c = c1) (hB1 : env1.D = B1) (hX1 : env1.X = X)
    (exh1 : TwoExhaust G B1 (colorClassOn (V \ B1) c1 X) (movable G (V \ B1) c1 A X) s) :
    ∃ sv1 : SavedTwo G V A s, sv1.m = exh1.sched.length ∧ sv1.D = exh1.Dcur ∧ sv1.C = exh1.Ccur ∧
      sv1.Y = exh1.Dcur.filter (fun v => 2 ≤ degIn G exh1.Ccur v) := by
  cases env1 with
  | mk S c D X' Hs omitW Osets st hStruct hX hHs hXnotHs hHge hOmitFixed hOsetsCard hOsetsDisj hOsetsSub hOsetsHit mode hAllTerm =>
    dsimp only at hc1 hB1 hX1; subst hc1; subst hB1; subst hX1
    exact ⟨⟨⟨S, c, D, X', Hs, omitW, Osets, st, hStruct, hX, hHs, hXnotHs, hHge, hOmitFixed, hOsetsCard, hOsetsDisj, hOsetsSub, hOsetsHit, mode, hAllTerm⟩, exh1⟩, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1800000 in
/-- **Lemma 9.9 (`lem:replay`) + adoption & eq. (9.6) test (`testBipartiteReplay`)**:
Given a new legal bipartite state `(c1, B1)` obtained by modifying ONLY one helper `H ∈ sv.env.Hs`
(retaining all `H`-movables) together with a valid replacement schedule `sched'` of length `sv.m`:
EITHER returns a valid `PhaseExit` (`calls = 0`),
OR returns a new `SavedTwo` with strictly larger `replayIndex n m Y.card`,
OR proves NO improvement (`sv.m = m'` and `sv.Y.card ≤ Y1.card`) AND every `v ∈ B1 \ schedVerts sched'`
hits `sv.C`. -/
theorem testBipartiteReplay {V B1 : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {H : Fin r} {c1 : Fin n → Fin r}
    (sv : SavedTwo G V A s) (hd : ∀ x ∈ V, degIn G V x ≤ r) (hH : H ∈ sv.env.Hs)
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
        nbrsIn G B1 it'.u1 = {it'.u2} ∧ nbrsIn G B1 it'.u2 = {it'.u1} ∧
        (∀ c' ∈ sv.X0, G.Adj it'.u1 c' ↔ c' = it.c) ∧ (∀ c' ∈ sv.X0, G.Adj it'.u2 c' ↔ c' = it.c) ∧
        (nbrsIn G sv.B it.u1 ⊆ {it.u2} ∨ nbrsIn G sv.B it.u2 ⊆ {it.u1}) ∧
        (∀ j (hj : j < sched'.length), j ≠ i →
          it'.u1 ≠ sched'[j].u1 ∧ it'.u1 ≠ sched'[j].u2 ∧ it'.u2 ≠ sched'[j].u1 ∧ it'.u2 ≠ sched'[j].u2)))) :
    (∃ (ex : PhaseExit n r) (calls : ℕ), ex.Valid G V A s ∧ calls = 0) ∨
    (∃ sv' : SavedTwo G V A s,
      replayIndex n sv.m sv.Y.card < replayIndex n sv'.m sv'.Y.card) ∨
    (let D1 := B1 \ schedVerts sched'
     (∀ v ∈ D1, 1 ≤ degIn G sv.C v) ∧
     sv.Y.card ≤ (D1.filter fun v => 2 ≤ degIn G sv.C v).card) := by
  have hStruct1 : (2 = 2 → IsBipartiteOn G B1) ∧ (3 ≤ 2 → IsClean G B1 2) :=
    ⟨fun _ => hbip1, fun h => by omega⟩
  rcases updateHelperEnv G (hB := hB) sv.env hd hH st1 hStruct1 hOtherEq hMovKeep (fun h => by omega) with
      ⟨ex, _, hExV, _⟩ | ⟨⟨env1, hS1, hc1, hB1, hX1, _, _⟩⟩
  · exact Or.inl ⟨ex, 0, hExV, rfl⟩
  · have hXneH : sv.env.X ≠ H := fun e => sv.env.hXnotHs (e ▸ hH)
    have hXeq : colorClassOn (V \ B1) c1 sv.env.X = sv.X0 :=
      hOtherEq sv.env.X (mem_erase.mpr ⟨hXneH, mem_of_mem_erase sv.env.hX⟩)
    set M1 := movable G (V \ B1) c1 A sv.env.X
    have hSt0 : TwoState G sv.B sv.X0 sv.M s :=
      twoState_of_phase G sv.env.st hd sv.env.hX (sv.env.hStruct.1 rfl)
    have hSt1 : TwoState G B1 sv.X0 M1 s := by
      have := twoState_of_phase G st1 hd sv.env.hX hbip1
      rwa [hXeq] at this
    obtain ⟨tX1, htX1, hXleaf1⟩ := env1.hAllTerm env1.X (mem_insert_self _ _)
    rw [hS1, hc1, hB1] at htX1
    rw [hS1, hX1] at hXleaf1
    have hAS : A ≠ {sv.env.S} := fun e => by
      have h1 := (mem_erase.mp sv.env.hX).1
      have h2 : sv.env.X ∈ ({sv.env.S} : Finset (Fin r)) := e ▸ (mem_erase.mp sv.env.hX).2
      exact h1 (mem_singleton.mp h2)
    rcases replayStepInd G sv.exh.hchain hlen hSt0 hSt1
        (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) hRep with
        ⟨G'mid, instMid, D'mid, C'mid, pref, v, m, qMid, hchMid, hqMid, hstMid, hvMid, hmM1, _, hvonly⟩ |
        ⟨G'fin, instFin, D'fin, qFin, hchFin, hqFin, hstFin, hD'finEq, _⟩
    · obtain ⟨q', recs, _, hq', hlen', hstCur, hdel, _, _, _, _, _⟩ := twoChain_props hchMid hSt1
      have hqEq : q' = qMid := by omega
      subst hqEq
      have hDerc : (D'mid.erase v).card = 2 * q' := by rw [card_erase_of_mem hvMid, hstCur.hDcard]; omega
      have hg : IsEqualOn G'mid (D'mid.erase v) 2 (balanceTwo G'mid (D'mid.erase v) q') :=
        balanceTwo_spec G'mid hDerc (isBipartiteOn_subset G'mid (erase_subset _ _) hstCur.hBip)
          (fun x hx => (degIn_mono G'mid (erase_subset _ _) x).trans (hstCur.hDdeg x (mem_of_mem_erase hx)))
      have hMif : (if A = {sv.env.S} then ∅ else M1) = M1 := ite_eq_right hAS
      have hdel' : DelChainValid ∅ ∅ 2 G G'mid B1 D'mid (colorClassOn (V \ B1) c1 sv.env.X) C'mid recs := by
        rwa [hXeq]
      exact Or.inl ⟨_, 0, localExit_markSolo_fn_spec G (hB := hB) st1 (Or.inr ⟨sv.env.hX, htX1, hXleaf1⟩)
        hdel' (by omega) hstCur.hDcard (by rw [hstCur.hCcard, hlen', st1.full sv.env.X sv.env.hX]; omega)
        (hMif ▸ hstCur.hMC) hvMid (hMif ▸ hmM1) hvonly hstCur.hCind hg, rfl⟩
    · have hchFin' : TwoChain M1 G G'fin B1 D'fin (colorClassOn (V \ B1) c1 sv.env.X) sv.C sched' := by
        rwa [hXeq]
      rcases exhaustTwoFrom G (hB := hB) st1 sv.env.hX htX1 hXleaf1 hbip1 hd hchFin' hqFin with
          hex | ⟨⟨exh1, hlenGe, hEqSame⟩⟩
      · exact Or.inl hex
      · obtain ⟨sv1, hms1, hD1sv, hC1sv, hY1sv⟩ := savedTwo_mk_fields G env1 hc1 hB1 hX1 exh1
        have hm1LeN : sv1.m ≤ n := by
          have h1 : sv1.m ≤ s := by have := exh1.hq; omega
          have h2 : s ≤ n := by
            have := sv.env.st.full sv.env.X sv.env.hX
            have := card_le_univ (colorClassOn (V \ sv.env.D) sv.env.c sv.env.X); simp at this; omega
          omega
        have hYleN : sv.Y.card ≤ n := by simpa using card_le_univ sv.Y
        by_cases hImp : sv.m < sv1.m ∨ (sv.m = sv1.m ∧ sv1.Y.card < sv.Y.card)
        · exact Or.inr (Or.inl ⟨sv1, (replay_progress hm1LeN hYleN hImp).1⟩)
        · right; right
          have hmsEq : exh1.sched.length = sched'.length := by
            have h1 : sv.m = sv.exh.sched.length := rfl
            omega
          obtain ⟨hD1eq, hC1eq⟩ := hEqSame hmsEq
          have hD1eq' : exh1.Dcur = B1 \ schedVerts sched' := hD1eq.trans hD'finEq
          have hY1eq : sv1.Y = (B1 \ schedVerts sched').filter (fun v => 2 ≤ degIn G sv.C v) := by
            rw [hY1sv, hD1eq', hC1eq]
          refine ⟨fun v hv => ?_, ?_⟩
          · obtain ⟨c', hc', hvc'⟩ := exh1.hAllHit v (hD1eq'.symm ▸ hv)
            exact card_pos.mpr ⟨c', (mem_nbrsIn G).mpr ⟨hC1eq ▸ hc', hvc'⟩⟩
          · have h1 : sv.m = sv1.m := by
              have : sv.m = sv.exh.sched.length := rfl; omega
            rw [← hY1eq]
            by_contra hlt; exact hImp (Or.inr ⟨h1, Nat.lt_of_not_ge hlt⟩)


/-! ### 4. Computable Section 9.8 layer (`oddCycleK_fn`, `shiftVacancyToH_avoidX_fn`,
`exportMarkX_avoidH_fn`, `TwoExhaustData`, `SavedTwoData`, `exhaustTwoFrom_fn`,
`replayStepInd_fn`, `testBipartiteReplay_fn`) -/

/-- Iterative BFS closure inside `O` for computable odd-cycle component extraction. -/
def reachSet_loop (O : Finset (Fin n)) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, R => R
  | k + 1, R => reachSet_loop O k (R ∪ O.filter (fun y => ∃ x ∈ R, G.Adj x y))

/-- Computable odd-cycle component `K ⊆ O` attached to `p` when `insert p O` is non-bipartite. -/
def oddCycleK_fn (O : Finset (Fin n)) (p : Fin n) : Finset (Fin n) :=
  match (nbrsIn G O p).sort (· ≤ ·) with
  | a :: _ => reachSet_loop G O n {a}
  | [] => ∅

private lemma reachSet_loop_mono (O : Finset (Fin n)) (k : ℕ) (R : Finset (Fin n)) :
    R ⊆ reachSet_loop G O k R := by
  induction k generalizing R with
  | zero => exact Subset.rfl
  | succ k ih => exact Subset.trans subset_union_left (ih _)

private lemma reachSet_loop_sub_of_closed {O K : Finset (Fin n)}
    (hclosed : ∀ x ∈ K, ∀ y ∈ O, G.Adj x y → y ∈ K) (k : ℕ) {R : Finset (Fin n)} (hRK : R ⊆ K) :
    reachSet_loop G O k R ⊆ K := by
  induction k generalizing R with
  | zero => exact hRK
  | succ k ih =>
    apply ih
    refine union_subset hRK fun y hy => ?_
    obtain ⟨hyO, x, hxR, hxy⟩ := mem_filter.mp hy
    exact hclosed x (hRK hxR) y hyO hxy

private lemma reachSet_loop_card_or_closed (O : Finset (Fin n)) (k : ℕ) (R : Finset (Fin n)) :
    (∀ x ∈ reachSet_loop G O k R, ∀ y ∈ O, G.Adj x y → y ∈ reachSet_loop G O k R) ∨
    R.card + k ≤ (reachSet_loop G O k R).card := by
  induction k generalizing R with
  | zero => right; simp [reachSet_loop]
  | succ k ih =>
    set R1 := R ∪ O.filter (fun y => ∃ x ∈ R, G.Adj x y)
    by_cases hEq : R1 = R
    · left
      have hConst : ∀ m, reachSet_loop G O m R = R := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => change reachSet_loop G O m R1 = R; rw [hEq]; exact ihm
      change ∀ x ∈ reachSet_loop G O k R1, ∀ y ∈ O, G.Adj x y → y ∈ reachSet_loop G O k R1
      rw [hEq, hConst k]
      intro x hx y hy hxy
      have : y ∈ R1 := mem_union_right _ (mem_filter.mpr ⟨hy, x, hx, hxy⟩)
      rwa [hEq] at this
    · have hLt : R.card < R1.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, Ne.symm hEq⟩)
      rcases ih R1 with hcl | hcard
      · exact Or.inl hcl
      · right; change R.card + (k + 1) ≤ (reachSet_loop G O k R1).card; omega

lemma oddCycleK_fn_eq {O K : Finset (Fin n)} {p a b' : Fin n}
    (hKO : K ⊆ O) (haK : a ∈ K) (hbK : b' ∈ K) (hpnbr : nbrsIn G O p = {a, b'})
    (hKclosed : ∀ x ∈ K, ∀ y ∈ O, G.Adj x y → y ∈ K)
    (hKconn : ∀ x ∈ K, ∀ y ∈ K, ReachIn G K x y) :
    oddCycleK_fn G O p = K := by
  unfold oddCycleK_fn
  cases hs : (nbrsIn G O p).sort (· ≤ ·) with
  | nil =>
    have haMem : a ∈ (nbrsIn G O p).sort (· ≤ ·) :=
      (mem_sort _).mpr (hpnbr.symm ▸ mem_insert_self a {b'})
    rw [hs] at haMem; cases haMem
  | cons u tl =>
    have huMem : u ∈ nbrsIn G O p := (mem_sort _).mp (hs ▸ List.mem_cons_self)
    rw [hpnbr] at huMem
    have huK : u ∈ K := by
      rcases mem_insert.mp huMem with rfl | h2
      · exact haK
      · exact (mem_singleton.mp h2) ▸ hbK
    have hSub : reachSet_loop G O n {u} ⊆ K :=
      reachSet_loop_sub_of_closed G hKclosed n (singleton_subset_iff.mpr huK)
    have hCl : ∀ x ∈ reachSet_loop G O n {u}, ∀ y ∈ O, G.Adj x y → y ∈ reachSet_loop G O n {u} := by
      rcases reachSet_loop_card_or_closed G O n {u} with hcl | hcard
      · exact hcl
      · exfalso
        have hle : (reachSet_loop G O n {u}).card ≤ n := by simpa using card_le_univ (reachSet_loop G O n {u})
        rw [card_singleton] at hcard; omega
    apply Subset.antisymm hSub
    intro z hzK
    have hreach : ReachIn G K u z := hKconn u huK z hzK
    have huR : u ∈ reachSet_loop G O n {u} := reachSet_loop_mono G O n {u} (mem_singleton_self u)
    clear hzK
    induction hreach with
    | refl _ => exact huR
    | @step x y _ hyK hxy ih => exact hCl x ih y (hKO hyK) hxy

/-- Computable path-restricted vacancy shift avoiding `X` (`shiftVacancyToH_avoidX_fn`). -/
def shiftVacancyToH_avoidX_fn (V B1 : Finset (Fin n)) (hs : HelperState n r) (H : Fin r)
    (c1 : Fin n → Fin r) : Fin n → Fin r :=
  let tX := hs.treeOf hs.X
  let Ppath := FixedReplayCore.treePath tX hs.S (tX.rank H) H
  let Usub := (V \ B1).filter (fun x => c1 x ∈ Ppath)
  let cSub := (shiftAlongTree_fn G Usub hs.S tX H c1).1
  fun x => if x ∈ Usub then cSub x else c1 x

theorem shiftVacancyToH_avoidX_fn_spec {V B1 : Finset (Fin n)} {A : Finset (Fin r)} {H : Fin r}
    {c1 : Fin n → Fin r} {hs : HelperState n r} (hval : hs.Valid G V A 2 s) (hH : H ∈ hs.Hs)
    (hcolA : ∀ x ∈ V \ B1, c1 x ∈ A) (hprop : IsProperOn G (V \ B1) r c1)
    (hshort : (colorClassOn (V \ B1) c1 hs.S).card + 1 = s)
    (hfull : ∀ k ∈ A.erase hs.S, (colorClassOn (V \ B1) c1 k).card = s)
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn (V \ B1) c1 k = colorClassOn (V \ hs.D) hs.c k)
    (hMovKeep : movable G (V \ hs.D) hs.c A H ⊆ colorClassOn (V \ B1) c1 H) :
    let c2 := shiftVacancyToH_avoidX_fn G V B1 hs H c1
    (∀ x ∈ V \ B1, c2 x ∈ A) ∧ IsProperOn G (V \ B1) r c2 ∧
    (colorClassOn (V \ B1) c2 H).card + 1 = s ∧
    colorClassOn (V \ B1) c2 H ⊆ colorClassOn (V \ B1) c1 H ∧
    colorClassOn (V \ B1) c2 hs.X = colorClassOn (V \ hs.D) hs.c hs.X ∧
    ∀ k ∈ A.erase H, (colorClassOn (V \ B1) c2 k).card = s := by
  obtain ⟨⟨⟨env, hS, hc, hD, hX, hHs, _⟩⟩, _, hTrees⟩ := hval
  set U0 := V \ hs.D
  set U1 := V \ B1
  set tX := hs.treeOf hs.X
  obtain ⟨htX, hXleaf⟩ := hTrees hs.X (mem_insert_self hs.X hs.Hs)
  have hHenv : H ∈ env.Hs := hHs.symm ▸ hH
  have hHA : H ∈ A := mem_of_mem_erase (env.hHs hHenv)
  have hHneS : H ≠ hs.S := hS ▸ (mem_erase.mp (env.hHs hHenv)).1
  have hXneH : hs.X ≠ H := fun e => env.hXnotHs (hX ▸ e ▸ hHenv)
  have hXA : hs.X ∈ A := hX ▸ mem_of_mem_erase env.hX
  set Ppath := treePath tX hs.S (tX.rank H) H
  obtain ⟨hHP, hSP, hPsubA, hPpar, hPint, hPrk⟩ := treePath_spec htX (tX.rank H) H hHA le_rfl
  have hXnotP : hs.X ∉ Ppath := fun hxP => hXleaf (hPint hs.X (mem_erase.mpr ⟨hXneH, hxP⟩))
  have htP1 : Valid Ppath hs.S (AccessTree.edge G U1 c1) tX := by
    refine ⟨hSP, fun w hw => ?_⟩
    obtain ⟨hpIn, hE0, hlt⟩ := hPpar w hw
    refine ⟨hpIn, ?_, hlt⟩
    obtain ⟨u, hne, huw0, humiss0⟩ := (AccessTree.edge_iff G U0 hs.c w (tX.parent w)).mp hE0
    have hpNeH : tX.parent w ≠ H := fun e => by
      have hle := hPrk w (mem_of_mem_erase hw); rw [e] at hlt; omega
    have hpEq : colorClassOn U1 c1 (tX.parent w) = colorClassOn U0 hs.c (tX.parent w) :=
      hOtherEq (tX.parent w) (mem_erase.mpr ⟨hpNeH, hPsubA hpIn⟩)
    apply (AccessTree.edge_iff G U1 c1 w (tX.parent w)).mpr
    refine ⟨u, hne, ?_, fun y hy => humiss0 y (hpEq ▸ hy)⟩
    by_cases hwH : w = H
    · subst w; exact hMovKeep (mem_filter.mpr ⟨huw0, tX.parent H, hPsubA hpIn, hne.symm, humiss0⟩)
    · rw [hOtherEq w (mem_erase.mpr ⟨hwH, hPsubA (mem_of_mem_erase hw)⟩)]; exact huw0
  set Usub := U1.filter (fun x => c1 x ∈ Ppath)
  have hClassSub : ∀ k ∈ Ppath, colorClassOn Usub c1 k = colorClassOn U1 c1 k := fun k hk => by
    ext x; simp only [colorClassOn, Usub, mem_filter]
    exact ⟨fun ⟨⟨hx, _⟩, hcx⟩ => ⟨hx, hcx⟩, fun ⟨hx, hcx⟩ => ⟨⟨hx, hcx ▸ hk⟩, hcx⟩⟩
  have htPsub : Valid Ppath hs.S (AccessTree.edge G Usub c1) tX := by
    refine ⟨htP1.1, fun w hw => ?_⟩
    obtain ⟨hp, hE, hlt⟩ := htP1.2 w hw
    refine ⟨hp, ?_, hlt⟩
    obtain ⟨u, hne, hu, hmiss⟩ := (AccessTree.edge_iff G U1 c1 w (tX.parent w)).mp hE
    exact (AccessTree.edge_iff G Usub c1 w (tX.parent w)).mpr
      ⟨u, hne, (hClassSub w (mem_of_mem_erase hw)).symm ▸ hu, fun y hy => hmiss y (hClassSub (tX.parent w) hp ▸ hy)⟩
  obtain ⟨_, _, hcSubA, hcSubP, hcSubShort, hcSubFull, ⟨_, _, hcSubHeq, _⟩, _⟩ :=
    shiftAlongTree_fn_spec (s := s) G (fun x hx => (mem_filter.mp hx).2)
      (fun x hx y hy => hprop x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (by rw [hClassSub hs.S hSP]; exact hshort)
      (fun k hk => by rw [hClassSub k (mem_of_mem_erase hk)]; exact hfull k (mem_erase.mpr ⟨(mem_erase.mp hk).1, hPsubA (mem_of_mem_erase hk)⟩))
      htPsub (mem_erase.mpr ⟨hHneS, hHP⟩)
  set cSub := (shiftAlongTree_fn G Usub hs.S tX H c1).1
  dsimp only [shiftVacancyToH_avoidX_fn]
  set c2 : Fin n → Fin r := fun x => if x ∈ Usub then cSub x else c1 x
  have hc2Class : ∀ k ∈ A, colorClassOn U1 c2 k =
      if k ∈ Ppath then colorClassOn Usub cSub k else colorClassOn U1 c1 k := fun k _ => by
    ext x
    by_cases hkP : k ∈ Ppath
    · rw [ite_eq_left hkP]; simp only [colorClassOn, mem_filter, c2]
      by_cases hxS : x ∈ Usub
      · simp [hxS, (mem_filter.mp hxS).1]
      · rw [ite_eq_right hxS]
        exact iff_of_false (fun ⟨hx1, hcx⟩ => hxS (mem_filter.mpr ⟨hx1, hcx ▸ hkP⟩)) (fun ⟨h, _⟩ => hxS h)
    · rw [ite_eq_right hkP]; simp only [colorClassOn, mem_filter, c2]
      by_cases hxS : x ∈ Usub
      · rw [ite_eq_left hxS]
        exact iff_of_false (fun ⟨_, hcx⟩ => hkP (hcx ▸ hcSubA x hxS))
          (fun ⟨_, hcx⟩ => hkP (hcx ▸ (mem_filter.mp hxS).2))
      · rw [ite_eq_right hxS]
  change (∀ x ∈ U1, c2 x ∈ A) ∧ IsProperOn G U1 r c2 ∧
      (colorClassOn U1 c2 H).card + 1 = s ∧ colorClassOn U1 c2 H ⊆ colorClassOn U1 c1 H ∧
      colorClassOn U1 c2 hs.X = colorClassOn U0 hs.c hs.X ∧
      ∀ k ∈ A.erase H, (colorClassOn U1 c2 k).card = s
  refine ⟨fun x hx => by
      by_cases hxS : x ∈ Usub
      · simp only [c2, ite_eq_left hxS]; exact hPsubA (hcSubA x hxS)
      · simp only [c2, ite_eq_right hxS]; exact hcolA x hx,
    fun x hx y hy hxy => by
      by_cases hxS : x ∈ Usub <;> by_cases hyS : y ∈ Usub
      · simp only [c2, ite_eq_left hxS, ite_eq_left hyS]; exact hcSubP x hxS y hyS hxy
      · simp only [c2, ite_eq_left hxS, ite_eq_right hyS]
        exact fun e => hyS (mem_filter.mpr ⟨hy, e ▸ hcSubA x hxS⟩)
      · simp only [c2, ite_eq_right hxS, ite_eq_left hyS]
        exact fun e => hxS (mem_filter.mpr ⟨hx, e.symm ▸ hcSubA y hyS⟩)
      · simp only [c2, ite_eq_right hxS, ite_eq_right hyS]; exact hprop x hx y hy hxy,
    by rw [hc2Class H hHA, ite_eq_left hHP]; exact hcSubShort,
    by rw [hc2Class H hHA, ite_eq_left hHP, hcSubHeq, hClassSub H hHP]; exact erase_subset _ _,
    by rw [hc2Class hs.X hXA, ite_eq_right hXnotP]
       exact hOtherEq hs.X (mem_erase.mpr ⟨hXneH, hXA⟩),
    fun k hk => by
      rw [hc2Class k (mem_of_mem_erase hk)]
      by_cases hkP : k ∈ Ppath
      · rw [ite_eq_left hkP]; exact hcSubFull k (mem_erase.mpr ⟨(mem_erase.mp hk).1, hkP⟩)
      · rw [ite_eq_right hkP]
        exact hfull k (mem_erase.mpr ⟨fun e => hkP (e ▸ hSP), mem_of_mem_erase hk⟩)⟩

/-- Computable export of an original mark `m ∈ M` from `X` avoiding `H` (`exportMarkX_avoidH_fn`). -/
def exportMarkX_avoidH_fn (V B1 : Finset (Fin n)) (hs : HelperState n r) (H : Fin r)
    (c1 : Fin n → Fin r) : Option (Fin n × (Fin n → Fin r)) :=
  let U0 := V \ hs.D
  let U1 := V \ B1
  let tH := hs.treeOf H
  let Q := tH.parent hs.X
  match CompUtil.findFinset (colorClassOn U0 hs.c hs.X)
      (fun z => ∀ y ∈ colorClassOn U0 hs.c Q, ¬ G.Adj z y) with
  | none => none
  | some m =>
    let cMid :=
      if Q = hs.S then c1
      else
        let Ppath := FixedReplayCore.treePath tH hs.S (tH.rank Q) Q
        let Usub := U1.filter (fun x => c1 x ∈ Ppath)
        let cSub := (shiftAlongTree_fn G Usub hs.S tH Q c1).1
        fun x => if x ∈ Usub then cSub x else c1 x
    some (m, Function.update cMid m Q)

theorem exportMarkX_avoidH_fn_spec {V B1 : Finset (Fin n)} {A : Finset (Fin r)} {H : Fin r}
    {c1 : Fin n → Fin r} {hs : HelperState n r} (hval : hs.Valid G V A 2 s) (hH : H ∈ hs.Hs)
    (hcolA : ∀ x ∈ V \ B1, c1 x ∈ A) (hprop : IsProperOn G (V \ B1) r c1)
    (hshort : (colorClassOn (V \ B1) c1 hs.S).card + 1 = s)
    (hfull : ∀ k ∈ A.erase hs.S, (colorClassOn (V \ B1) c1 k).card = s)
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn (V \ B1) c1 k = colorClassOn (V \ hs.D) hs.c k) :
    match exportMarkX_avoidH_fn G V B1 hs H c1 with
    | none => False
    | some (m, c2) =>
      m ∈ movable G (V \ hs.D) hs.c A hs.X ∧
      (∀ x ∈ V \ B1, c2 x ∈ A) ∧ IsProperOn G (V \ B1) r c2 ∧
      colorClassOn (V \ B1) c2 hs.X = (colorClassOn (V \ hs.D) hs.c hs.X).erase m ∧
      (colorClassOn (V \ B1) c2 hs.X).card + 1 = s ∧
      colorClassOn (V \ B1) c2 H = colorClassOn (V \ B1) c1 H ∧
      ∀ k ∈ A.erase hs.X, (colorClassOn (V \ B1) c2 k).card = s := by
  obtain ⟨⟨⟨env, hS, hc, hD, hX, hHs, _⟩⟩, _, hTrees⟩ := hval
  set U0 := V \ hs.D
  set U1 := V \ B1
  set tH := hs.treeOf H
  obtain ⟨htH, hHleaf⟩ := hTrees H (mem_insert_of_mem hH)
  have hHenv : H ∈ env.Hs := hHs.symm ▸ hH
  have hXmem : hs.X ∈ A.erase hs.S := hS ▸ hX ▸ env.hX
  have hXA : hs.X ∈ A := mem_of_mem_erase hXmem
  have hHneX : H ≠ hs.X := fun e => env.hXnotHs (hX ▸ e.symm ▸ hHenv)
  obtain ⟨hQA, hEXQ, hQlt⟩ := htH.2 hs.X hXmem
  set Q := tH.parent hs.X
  obtain ⟨m0, hXQne, hm0X0, hm0missQ0⟩ := (AccessTree.edge_iff G U0 hs.c hs.X Q).mp hEXQ
  dsimp only [exportMarkX_avoidH_fn]
  cases hfm : CompUtil.findFinset (colorClassOn U0 hs.c hs.X)
      (fun z => ∀ y ∈ colorClassOn U0 hs.c Q, ¬ G.Adj z y) with
  | none =>
    exact CompUtil.findFinset_none hfm m0 hm0X0 hm0missQ0
  | some m =>
    dsimp only
    obtain ⟨hmX0, hmmissQ0⟩ := CompUtil.findFinset_some hfm
    have hmMov : m ∈ movable G U0 hs.c A hs.X :=
      mem_filter.mpr ⟨hmX0, Q, hQA, hXQne.symm, hmmissQ0⟩
    set Ppath := treePath tH hs.S (tH.rank Q) Q
    obtain ⟨hQP, hSP, hPsubA, hPpar, hPint, hPrk⟩ := treePath_spec htH (tH.rank Q) Q hQA le_rfl
    have hXnotP : hs.X ∉ Ppath := fun hXP => by have := hPrk hs.X hXP; omega
    have hHnotP : H ∉ Ppath := fun hHP => by
      by_cases hHQ : H = Q
      · have hQint : Q ∈ internal A hs.S tH := mem_image.mpr ⟨hs.X, hXmem, rfl⟩
        have hHmem : H ∈ internal A hs.S tH := by rwa [hHQ]
        exact hHleaf hHmem
      · exact hHleaf (hPint H (mem_erase.mpr ⟨hHQ, hHP⟩))
    have hPeq : ∀ k ∈ Ppath, colorClassOn U1 c1 k = colorClassOn U0 hs.c k := fun k hk =>
      hOtherEq k (mem_erase.mpr ⟨fun e => hHnotP (e ▸ hk), hPsubA hk⟩)
    have hXeq1 : colorClassOn U1 c1 hs.X = colorClassOn U0 hs.c hs.X :=
      hOtherEq hs.X (mem_erase.mpr ⟨hHneX.symm, hXA⟩)
    set cMid : Fin n → Fin r :=
      if Q = hs.S then c1
      else
        let Usub := U1.filter (fun x => c1 x ∈ Ppath)
        let cSub := (shiftAlongTree_fn G Usub hs.S tH Q c1).1
        fun x => if x ∈ Usub then cSub x else c1 x
    have hMid : (∀ x ∈ U1, cMid x ∈ A) ∧ IsProperOn G U1 r cMid ∧
        (colorClassOn U1 cMid Q).card + 1 = s ∧
        colorClassOn U1 cMid Q ⊆ colorClassOn U0 hs.c Q ∧
        colorClassOn U1 cMid hs.X = colorClassOn U0 hs.c hs.X ∧
        colorClassOn U1 cMid H = colorClassOn U1 c1 H ∧
        ∀ k ∈ A.erase Q, (colorClassOn U1 cMid k).card = s := by
      by_cases hQS : Q = hs.S
      · have hce : cMid = c1 := by simp only [cMid, ite_eq_left hQS]
        rw [hce]
        have hQeqS : colorClassOn U1 c1 Q = colorClassOn U0 hs.c Q := hPeq Q hQP
        exact ⟨hcolA, hprop, hQS ▸ hshort, hQeqS ▸ Subset.rfl, hXeq1, rfl, hQS ▸ hfull⟩
      · set Usub := U1.filter (fun x => c1 x ∈ Ppath)
        have hClassSub : ∀ k ∈ Ppath, colorClassOn Usub c1 k = colorClassOn U1 c1 k := fun k hk => by
          ext x; simp only [colorClassOn, Usub, mem_filter]
          exact ⟨fun ⟨⟨hx, _⟩, hcx⟩ => ⟨hx, hcx⟩, fun ⟨hx, hcx⟩ => ⟨⟨hx, hcx ▸ hk⟩, hcx⟩⟩
        have htPsub : Valid Ppath hs.S (AccessTree.edge G Usub c1) tH := by
          refine ⟨hSP, fun w hw => ?_⟩
          obtain ⟨hp, hE0, hlt⟩ := hPpar w hw
          refine ⟨hp, ?_, hlt⟩
          obtain ⟨u, hne, hu0, hmiss0⟩ := (AccessTree.edge_iff G U0 hs.c w (tH.parent w)).mp hE0
          exact (AccessTree.edge_iff G Usub c1 w (tH.parent w)).mpr
            ⟨u, hne, (hClassSub w (mem_of_mem_erase hw)).symm ▸ (hPeq w (mem_of_mem_erase hw)).symm ▸ hu0,
              fun y hy => hmiss0 y (hPeq (tH.parent w) hp ▸ hClassSub (tH.parent w) hp ▸ hy)⟩
        obtain ⟨_, _, hcSubA, hcSubP, hcSubShort, hcSubFull, ⟨_, _, hcSubQeq, _⟩, _⟩ :=
          shiftAlongTree_fn_spec (s := s) G (fun x hx => (mem_filter.mp hx).2)
            (fun x hx y hy => hprop x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
            (by rw [hClassSub hs.S hSP]; exact hshort)
            (fun k hk => by rw [hClassSub k (mem_of_mem_erase hk)]; exact hfull k (mem_erase.mpr ⟨(mem_erase.mp hk).1, hPsubA (mem_of_mem_erase hk)⟩))
            htPsub (mem_erase.mpr ⟨hQS, hQP⟩)
        set cSub := (shiftAlongTree_fn G Usub hs.S tH Q c1).1
        have hce : cMid = fun x => if x ∈ Usub then cSub x else c1 x := by
          simp only [cMid, ite_eq_right hQS]; rfl
        rw [hce]
        let cMid' : Fin n → Fin r := fun x => if x ∈ Usub then cSub x else c1 x
        have hcMidClass : ∀ k ∈ A, colorClassOn U1 cMid' k =
            if k ∈ Ppath then colorClassOn Usub cSub k else colorClassOn U1 c1 k := fun k _ => by
          ext x
          by_cases hkP : k ∈ Ppath
          · rw [ite_eq_left hkP]; simp only [colorClassOn, mem_filter, cMid']
            by_cases hxS : x ∈ Usub
            · simp [hxS, (mem_filter.mp hxS).1]
            · rw [ite_eq_right hxS]
              exact iff_of_false (fun ⟨hx1, hcx⟩ => hxS (mem_filter.mpr ⟨hx1, hcx ▸ hkP⟩)) (fun ⟨h, _⟩ => hxS h)
          · rw [ite_eq_right hkP]; simp only [colorClassOn, mem_filter, cMid']
            by_cases hxS : x ∈ Usub
            · rw [ite_eq_left hxS]
              exact iff_of_false (fun ⟨_, hcx⟩ => hkP (hcx ▸ hcSubA x hxS))
                (fun ⟨_, hcx⟩ => hkP (hcx ▸ (mem_filter.mp hxS).2))
            · rw [ite_eq_right hxS]
        refine ⟨fun x hx => by
            by_cases hxS : x ∈ Usub
            · simp only [ite_eq_left hxS]; exact hPsubA (hcSubA x hxS)
            · simp only [ite_eq_right hxS]; exact hcolA x hx,
          fun x hx y hy hxy => by
            by_cases hxS : x ∈ Usub <;> by_cases hyS : y ∈ Usub
            · simp only [ite_eq_left hxS, ite_eq_left hyS]; exact hcSubP x hxS y hyS hxy
            · simp only [ite_eq_left hxS, ite_eq_right hyS]
              exact fun e => hyS (mem_filter.mpr ⟨hy, e ▸ hcSubA x hxS⟩)
            · simp only [ite_eq_right hxS, ite_eq_left hyS]
              exact fun e => hxS (mem_filter.mpr ⟨hx, e.symm ▸ hcSubA y hyS⟩)
            · simp only [ite_eq_right hxS, ite_eq_right hyS]; exact hprop x hx y hy hxy,
          by rw [hcMidClass Q hQA, ite_eq_left hQP]; exact hcSubShort,
          by rw [hcMidClass Q hQA, ite_eq_left hQP, hcSubQeq, hClassSub Q hQP, hPeq Q hQP]; exact erase_subset _ _,
          by rw [hcMidClass hs.X hXA, ite_eq_right hXnotP, hXeq1],
          by rw [hcMidClass H (mem_of_mem_erase (env.hHs hHenv)), ite_eq_right hHnotP],
          fun k hk => by
            rw [hcMidClass k (mem_of_mem_erase hk)]
            by_cases hkP : k ∈ Ppath
            · rw [ite_eq_left hkP]; exact hcSubFull k (mem_erase.mpr ⟨(mem_erase.mp hk).1, hkP⟩)
            · rw [ite_eq_right hkP]
              exact hfull k (mem_erase.mpr ⟨fun e => hkP (e ▸ hSP), mem_of_mem_erase hk⟩)⟩
    obtain ⟨hcMidA, hcMidP, hcMidQshort, hcMidQsub, hcMidX, hcMidH, hcMidFull⟩ := hMid
    have hmU1 : m ∈ U1 := (mem_filter.mp (show m ∈ colorClassOn U1 cMid hs.X from hcMidX.symm ▸ hmX0)).1
    have hmMidCol : cMid m = hs.X := (mem_filter.mp (show m ∈ colorClassOn U1 cMid hs.X from hcMidX.symm ▸ hmX0)).2
    set c2 : Fin n → Fin r := Function.update cMid m Q
    have hQneH : Q ≠ H := fun e => hHnotP (e ▸ hQP)
    have hc2X : colorClassOn U1 c2 hs.X = (colorClassOn U0 hs.c hs.X).erase m := by
      rw [← hcMidX]; ext z; simp only [colorClassOn, mem_filter, mem_erase, c2]
      by_cases hzm : z = m
      · subst z; simp [hXQne.symm]
      · rw [Function.update_of_ne hzm]; simp [hzm]
    have hc2Q : colorClassOn U1 c2 Q = insert m (colorClassOn U1 cMid Q) := by
      ext z; simp only [colorClassOn, mem_filter, mem_insert, c2]
      by_cases hzm : z = m
      · subst z; simp [hmU1]
      · rw [Function.update_of_ne hzm]; simp [hzm]
    have hc2Other : ∀ k, k ≠ hs.X → k ≠ Q → colorClassOn U1 c2 k = colorClassOn U1 cMid k := fun k hkX hkQ => by
      ext z; simp only [colorClassOn, mem_filter, c2]
      by_cases hzm : z = m
      · subst z; simp [Ne.symm hkQ, hmMidCol, Ne.symm hkX]
      · rw [Function.update_of_ne hzm]
    have hmNotQ : m ∉ colorClassOn U1 cMid Q := fun h => hXQne (hmMidCol.symm.trans (mem_filter.mp h).2)
    change m ∈ movable G U0 hs.c A hs.X ∧
      (∀ x ∈ U1, c2 x ∈ A) ∧ IsProperOn G U1 r c2 ∧
      colorClassOn U1 c2 hs.X = (colorClassOn U0 hs.c hs.X).erase m ∧
      (colorClassOn U1 c2 hs.X).card + 1 = s ∧
      colorClassOn U1 c2 H = colorClassOn U1 c1 H ∧
      ∀ k ∈ A.erase hs.X, (colorClassOn U1 c2 k).card = s
    refine ⟨hmMov,
      fun x hx => by
        by_cases hxm : x = m
        · subst x; simp [c2, hQA]
        · simp [c2, Function.update_of_ne hxm, hcMidA x hx],
      fun x hx y hy hxy => by
        by_cases hxm : x = m
        · subst x; have hym : y ≠ m := (G.ne_of_adj hxy).symm
          simp only [c2, Function.update_self, Function.update_of_ne hym]
          exact fun e => hmmissQ0 y (hcMidQsub (mem_filter.mpr ⟨hy, e.symm⟩)) hxy
        · by_cases hym : y = m
          · subst y; simp only [c2, Function.update_of_ne hxm, Function.update_self]
            exact fun e => hmmissQ0 x (hcMidQsub (mem_filter.mpr ⟨hx, e⟩)) hxy.symm
          · simp only [c2, Function.update_of_ne hxm, Function.update_of_ne hym]; exact hcMidP x hx y hy hxy,
      hc2X,
      by rw [hc2X, card_erase_of_mem hmX0]
         have h1 : (colorClassOn U0 hs.c hs.X).card = s := by
           rw [show U0 = V \ env.D by rw [hD], ← hc, ← hX]; exact env.st.full env.X env.hX
         have hpos : 1 ≤ (colorClassOn U0 hs.c hs.X).card := card_pos.mpr ⟨m, hmX0⟩; omega,
      by rw [hc2Other H hHneX hQneH.symm, hcMidH],
      fun k hk => by
        by_cases hkQ : k = Q
        · subst k; rw [hc2Q, card_insert_of_notMem hmNotQ]; omega
        · rw [hc2Other k (mem_erase.mp hk).1 hkQ]
          exact hcMidFull k (mem_erase.mpr ⟨hkQ, mem_of_mem_erase hk⟩)⟩

/-- Pure-data mirror of `TwoExhaust` for computable `b = 2` schedule replay. -/
structure TwoExhaustData (n : ℕ) : Type where
  Gcur : SimpleGraph (Fin n)
  instGcur : DecidableRel Gcur.Adj
  Dcur : Finset (Fin n)
  Ccur : Finset (Fin n)
  q : ℕ
  sched : List (TwoItem n)

attribute [instance] TwoExhaustData.instGcur

def TwoExhaustData.Valid (G0 : SimpleGraph (Fin n)) [DecidableRel G0.Adj]
    (B X0 M : Finset (Fin n)) (s : ℕ) (ed : TwoExhaustData n) : Prop :=
  Nonempty { exh : TwoExhaust G0 B X0 M s //
    exh.Gcur = ed.Gcur ∧ exh.Dcur = ed.Dcur ∧ exh.Ccur = ed.Ccur ∧
    exh.q = ed.q ∧ exh.sched = ed.sched }

/-- Pure-data mirror of `SavedTwo` bundling computable `HelperState` and `TwoExhaustData`. -/
structure SavedTwoData (n r : ℕ) : Type where
  hs : HelperState n r
  exh : TwoExhaustData n

def SavedTwoData.Valid (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (A : Finset (Fin r)) (s : ℕ) (sd : SavedTwoData n r) : Prop :=
  sd.hs.Valid G V A 2 s ∧
  sd.exh.Valid G sd.hs.D (colorClassOn (V \ sd.hs.D) sd.hs.c sd.hs.X)
    (movable G (V \ sd.hs.D) sd.hs.c A sd.hs.X) s

namespace SavedTwoData

variable {V : Finset (Fin n)} {A : Finset (Fin r)} (sd : SavedTwoData n r)

def B : Finset (Fin n) := sd.hs.D
def U0 (V : Finset (Fin n)) : Finset (Fin n) := V \ sd.hs.D
def X0 (V : Finset (Fin n)) : Finset (Fin n) := colorClassOn (V \ sd.hs.D) sd.hs.c sd.hs.X
def M (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (V : Finset (Fin n)) (A : Finset (Fin r)) : Finset (Fin n) :=
  movable G (V \ sd.hs.D) sd.hs.c A sd.hs.X
def D : Finset (Fin n) := sd.exh.Dcur
def C : Finset (Fin n) := sd.exh.Ccur
def m : ℕ := sd.exh.sched.length
def q : ℕ := sd.exh.q
def Y (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  sd.D.filter fun y => 2 ≤ degIn G sd.C y
def T (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) := sd.D \ sd.Y G
def cT (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Fin n) : Fin n :=
  match (nbrsIn G sd.C t).sort (· ≤ ·) with
  | c :: _ => c
  | [] => t

lemma toSavedTwo {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {V : Finset (Fin n)}
    {A : Finset (Fin r)} {s : ℕ} {sd : SavedTwoData n r}
    (hval : sd.Valid G V A s) :
    Nonempty { sv : SavedTwo G V A s //
      sv.env.S = sd.hs.S ∧ sv.env.c = sd.hs.c ∧ sv.env.D = sd.hs.D ∧
      sv.env.X = sd.hs.X ∧ sv.env.Hs = sd.hs.Hs ∧ sv.env.omitW = sd.hs.omitW ∧
      sv.exh.Gcur = sd.exh.Gcur ∧ sv.exh.Dcur = sd.exh.Dcur ∧ sv.exh.Ccur = sd.exh.Ccur ∧
      sv.exh.q = sd.exh.q ∧ sv.exh.sched = sd.exh.sched } := by
  obtain ⟨⟨⟨⟨env, hS, hc, hD, hX, hHs, hOmit⟩⟩, _, _⟩, ⟨⟨exh, hG, hDc, hCc, hq, hsc⟩⟩⟩ := hval
  cases env with
  | mk S c D X Hs omitW Osets st hStruct hX' hHs' hXnotHs hHge hOmitFixed hOsetsCard hOsetsDisj hOsetsSub hOsetsHit mode hAllTerm =>
    dsimp only at hS hc hD hX hHs hOmit
    subst hS hc hD hX hHs hOmit
    exact ⟨⟨⟨⟨_, _, _, _, _, _, Osets, st, hStruct, hX', hHs', hXnotHs, hHge, hOmitFixed, hOsetsCard, hOsetsDisj, hOsetsSub, hOsetsHit, mode, hAllTerm⟩, exh⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, hG, hDc, hCc, hq, hsc⟩⟩

end SavedTwoData

/-- Computable `b = 2` splice exhaustion loop (`exhaustTwoFrom_loop`). -/
def exhaustTwoFrom_loop (V B : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (S X : Fin r) (t : Tree r) (c : Fin n → Fin r) (M : Finset (Fin n)) :
    ℕ → (Gcur : SimpleGraph (Fin n)) → [DecidableRel Gcur.Adj] →
    Finset (Fin n) → Finset (Fin n) → List (TwoItem n) → List (DelRec n) →
    PhaseExit n r ⊕ TwoExhaustData n
  | 0, Gcur, _, Dcur, _, _, recs =>
    match CompUtil.findFinset Dcur (fun _ => True) with
    | some v => Sum.inl (localExit_miss_fn G V B Dcur A hB S X t c recs v (balanceTwo Gcur (Dcur.erase v) 0))
    | none => Sum.inl (PhaseExit.equal c)
  | q + 1, Gcur, instCur, Dcur, Ccur, sched, recs =>
    match CompUtil.findFinset Dcur (fun v => ∀ c' ∈ Ccur, ¬ Gcur.Adj v c') with
    | some v =>
      Sum.inl (localExit_miss_fn G V B Dcur A hB S X t c recs v (balanceTwo Gcur (Dcur.erase v) (q + 1)))
    | none =>
      match CompUtil.findFin2 (fun v m => v ∈ Dcur ∧ m ∈ M ∧ Gcur.Adj v m ∧ ∀ c' ∈ Ccur.erase m, ¬ Gcur.Adj v c') with
      | some ⟨⟨v, m⟩, _⟩ =>
        Sum.inl (localExit_markSolo_fn G V B Dcur A hB S X t c recs v m (balanceTwo Gcur (Dcur.erase v) (q + 1)))
      | none =>
        let adjPair := (Ccur \ M).sort (· ≤ ·) |>.findSome? fun c0 =>
          match CompUtil.findFin2 (fun u1 u2 =>
              u1 ∈ Dcur ∧ u2 ∈ Dcur ∧ u1 ≠ u2 ∧ Gcur.Adj u1 u2 ∧ Gcur.Adj u1 c0 ∧ Gcur.Adj u2 c0 ∧
              (∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj u1 c') ∧ (∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj u2 c')) with
          | some ⟨⟨u1, u2⟩, _⟩ => some (c0, u1, u2)
          | none => none
        match adjPair with
        | some (c0, u1, u2) =>
          let it : TwoItem n := ⟨u1, u2, c0⟩
          let D' := Dcur \ {u1, u2}
          let C' := Ccur.erase c0
          let G' := splicePair Gcur D' u1 u2
          let dr : DelRec n := ⟨{u1, u2}, c0, Gcur, G', Dcur, Ccur, instCur⟩
          exhaustTwoFrom_loop V B A hB S X t c M q G' D' C' (sched ++ [it]) (dr :: recs)
        | none =>
          match CompUtil.findFinset (Ccur \ M) (fun c0 =>
              2 ≤ (Dcur.filter fun y => Gcur.Adj y c0 ∧ ∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj y c').card) with
          | some c0 =>
            let Solos := Dcur.filter fun y => Gcur.Adj y c0 ∧ ∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj y c'
            match findPairB2 Gcur Dcur c0 (q + 1) Solos with
            | some (v, w, P) =>
              let g' : Fin n → Fin 2 := fun x => if x ∈ P then (0 : Fin 2) else (1 : Fin 2)
              Sum.inl (localExit_twoSoloReplace_fn G V B Dcur A hB S X t c recs v w c0 g')
            | none => Sum.inl (PhaseExit.equal c)
          | none =>
            Sum.inr ⟨Gcur, instCur, Dcur, Ccur, q + 1, sched⟩

/-- Computable `b = 2` splice exhaustion from a partially-reduced state. -/
def exhaustTwoFrom_fn (V B : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (S X : Fin r) (t : Tree r) (c : Fin n → Fin r)
    (qStart : ℕ) (Gstart : SimpleGraph (Fin n)) [DecidableRel Gstart.Adj]
    (Dstart Cstart : Finset (Fin n)) (sched0 : List (TwoItem n)) (recs0 : List (DelRec n)) :
    PhaseExit n r ⊕ TwoExhaustData n :=
  exhaustTwoFrom_loop G V B A hB S X t c (movable G (V \ B) c A X) qStart Gstart Dstart Cstart sched0 recs0

set_option maxHeartbeats 2200000 in
theorem exhaustTwoFrom_fn_spec {V B Dstart Cstart : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {S X : Fin r} {t : Tree r} {c : Fin n → Fin r}
    {Gstart : SimpleGraph (Fin n)} [instStart : DecidableRel Gstart.Adj]
    {qStart : ℕ} {sched0 : List (TwoItem n)} {recs0 : List (DelRec n)}
    (st : PhaseState G V A S 2 s c B) (hX : X ∈ A.erase S)
    (ht : Valid A S (AccessTree.edge G (V \ B) c) t) (hXleaf : X ∉ internal A S t)
    (hbip0 : IsBipartiteOn G B) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hch0 : TwoChain (movable G (V \ B) c A X) G Gstart B Dstart (colorClassOn (V \ B) c X) Cstart sched0)
    (hdel0 : DelChainValid ∅ ∅ 2 G Gstart B Dstart (colorClassOn (V \ B) c X) Cstart recs0)
    (hlen0 : recs0.length = sched0.length)
    (hq0 : qStart + sched0.length = s) :
    match exhaustTwoFrom_fn G V B A hB S X t c qStart Gstart Dstart Cstart sched0 recs0 with
    | Sum.inl ex => ex.Valid G V A s
    | Sum.inr ed =>
      ed.Valid G B (colorClassOn (V \ B) c X) (movable G (V \ B) c A X) s ∧
      sched0.length ≤ ed.sched.length ∧
      (ed.sched.length = sched0.length → ed.Dcur = Dstart ∧ ed.Ccur = Cstart) := by
  set U := V \ B
  set X0 := colorClassOn U c X
  set M := movable G U c A X
  have hAS : A ≠ {S} := fun e => by have h1 := mem_erase.mp hX; rw [e] at h1; exact h1.1 (mem_singleton.mp h1.2)
  have hSt0 : TwoState G B X0 M s := twoState_of_phase G st hd hX hbip0
  have hMsubIf : (if A = {S} then ∅ else M) = M := ite_eq_right hAS
  unfold exhaustTwoFrom_fn
  suffices h : ∀ (q : ℕ) (Gcur : SimpleGraph (Fin n)) [DecidableRel Gcur.Adj]
      (Dcur Ccur : Finset (Fin n)) (sched : List (TwoItem n)) (recs : List (DelRec n)),
      TwoChain M G Gcur B Dcur X0 Ccur sched →
      DelChainValid ∅ ∅ 2 G Gcur B Dcur X0 Ccur recs →
      recs.length = sched.length →
      q + sched.length = s →
      match exhaustTwoFrom_loop G V B A hB S X t c M q Gcur Dcur Ccur sched recs with
      | Sum.inl ex => ex.Valid G V A s
      | Sum.inr ed =>
        ed.Valid G B X0 M s ∧ sched.length ≤ ed.sched.length ∧
        (ed.sched.length = sched.length → ed.Dcur = Dcur ∧ ed.Ccur = Ccur) from
    h qStart Gstart Dstart Cstart sched0 recs0 hch0 hdel0 hlen0 hq0
  intro q
  induction q with
  | zero =>
    intro Gcur instCur Dcur Ccur sched recs hch hdel hlen hq
    obtain ⟨q', _, instCur', hq', _, hstCur, _, _, _, _, _, _⟩ := twoChain_props hch hSt0
    have hInstEq : instCur' = instCur := Subsingleton.elim _ _
    subst instCur'
    have hq0' : q' = 0 := by omega
    subst hq0'
    unfold exhaustTwoFrom_loop
    cases hfv : CompUtil.findFinset Dcur (fun _ => True) with
    | none =>
      exfalso
      obtain ⟨v, hvD⟩ : Dcur.Nonempty := card_pos.mp (by rw [hstCur.hDcard]; omega)
      exact CompUtil.findFinset_none hfv v hvD trivial
    | some v =>
      dsimp only
      have hvDcur : v ∈ Dcur := (CompUtil.findFinset_some hfv).1
      have hCempty : Ccur = ∅ := card_eq_zero.mp hstCur.hCcard
      have hDerc : (Dcur.erase v).card = 2 * 0 := by rw [card_erase_of_mem hvDcur, hstCur.hDcard]
      have hg : IsEqualOn Gcur (Dcur.erase v) 2 (balanceTwo Gcur (Dcur.erase v) 0) :=
        balanceTwo_spec Gcur hDerc (isBipartiteOn_subset Gcur (erase_subset _ _) hstCur.hBip)
          (fun x hx => (degIn_mono Gcur (erase_subset _ _) x).trans (hstCur.hDdeg x (mem_of_mem_erase hx)))
      exact localExit_miss_fn_spec G (hB := hB) st (Or.inr ⟨hX, ht, hXleaf⟩)
        hdel (by omega) hstCur.hDcard (by rw [hstCur.hCcard, hlen, st.full X hX]; omega)
        (hMsubIf ▸ hstCur.hMC) hvDcur (fun c' hc' => by simp [hCempty] at hc') hstCur.hCind hg
  | succ q ih =>
    intro Gcur instCur Dcur Ccur sched recs hch hdel hlen hq
    obtain ⟨q', _, instCur', hq', _, hstCur, _, hDsub, hCsub, hAdjC, hDelNoC, _⟩ := twoChain_props hch hSt0
    have hInstEq : instCur' = instCur := Subsingleton.elim _ _
    subst instCur'
    have hqEq : q' = q + 1 := by omega
    subst hqEq
    unfold exhaustTwoFrom_loop
    cases hmiss : CompUtil.findFinset Dcur (fun v => ∀ c' ∈ Ccur, ¬ Gcur.Adj v c') with
    | some v =>
      dsimp only
      obtain ⟨hvDcur, hvmiss⟩ := CompUtil.findFinset_some hmiss
      have hDerc : (Dcur.erase v).card = 2 * (q + 1) := by rw [card_erase_of_mem hvDcur, hstCur.hDcard]; omega
      have hg : IsEqualOn Gcur (Dcur.erase v) 2 (balanceTwo Gcur (Dcur.erase v) (q + 1)) :=
        balanceTwo_spec Gcur hDerc (isBipartiteOn_subset Gcur (erase_subset _ _) hstCur.hBip)
          (fun x hx => (degIn_mono Gcur (erase_subset _ _) x).trans (hstCur.hDdeg x (mem_of_mem_erase hx)))
      exact localExit_miss_fn_spec G (hB := hB) st (Or.inr ⟨hX, ht, hXleaf⟩)
        hdel (by omega) hstCur.hDcard (by rw [hstCur.hCcard, hlen, st.full X hX]; omega)
        (hMsubIf ▸ hstCur.hMC) hvDcur hvmiss hstCur.hCind hg
    | none =>
      dsimp only
      cases hms : CompUtil.findFin2 (fun v m => v ∈ Dcur ∧ m ∈ M ∧ Gcur.Adj v m ∧ ∀ c' ∈ Ccur.erase m, ¬ Gcur.Adj v c') with
      | some wvm =>
        dsimp only
        obtain ⟨⟨v, m⟩, hvDcur, hmM, _, hvonly⟩ := wvm
        dsimp only at hvDcur hmM hvonly
        have hDerc : (Dcur.erase v).card = 2 * (q + 1) := by rw [card_erase_of_mem hvDcur, hstCur.hDcard]; omega
        have hg : IsEqualOn Gcur (Dcur.erase v) 2 (balanceTwo Gcur (Dcur.erase v) (q + 1)) :=
          balanceTwo_spec Gcur hDerc (isBipartiteOn_subset Gcur (erase_subset _ _) hstCur.hBip)
            (fun x hx => (degIn_mono Gcur (erase_subset _ _) x).trans (hstCur.hDdeg x (mem_of_mem_erase hx)))
        exact localExit_markSolo_fn_spec G (hB := hB) st (Or.inr ⟨hX, ht, hXleaf⟩)
          hdel (by omega) hstCur.hDcard (by rw [hstCur.hCcard, hlen, st.full X hX]; omega)
          (by rw [hMsubIf]; exact hstCur.hMC) hvDcur (by rw [hMsubIf]; exact hmM) hvonly hstCur.hCind hg
      | none =>
        dsimp only
        cases hadj : ((Ccur \ M).sort (· ≤ ·)).findSome? (fun c0 =>
            match CompUtil.findFin2 (fun u1 u2 =>
                u1 ∈ Dcur ∧ u2 ∈ Dcur ∧ u1 ≠ u2 ∧ Gcur.Adj u1 u2 ∧ Gcur.Adj u1 c0 ∧ Gcur.Adj u2 c0 ∧
                (∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj u1 c') ∧ (∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj u2 c')) with
            | some ⟨⟨u1, u2⟩, _⟩ => some (c0, u1, u2)
            | none => none) with
        | some cu12 =>
          rcases cu12 with ⟨c0, u1, u2⟩
          dsimp only
          obtain ⟨c0', hc0'Mem, hc0'Res⟩ := List.exists_of_findSome?_eq_some hadj
          have hc0' : c0' ∈ Ccur \ M := (Finset.mem_sort (· ≤ ·)).mp hc0'Mem
          cases hf2 : CompUtil.findFin2 (fun u1 u2 =>
              u1 ∈ Dcur ∧ u2 ∈ Dcur ∧ u1 ≠ u2 ∧ Gcur.Adj u1 u2 ∧ Gcur.Adj u1 c0' ∧ Gcur.Adj u2 c0' ∧
              (∀ c' ∈ Ccur.erase c0', ¬ Gcur.Adj u1 c') ∧ (∀ c' ∈ Ccur.erase c0', ¬ Gcur.Adj u2 c')) with
          | none => rw [hf2] at hc0'Res; cases hc0'Res
          | some wu12 =>
            rw [hf2] at hc0'Res; dsimp only at hc0'Res
            obtain ⟨⟨u1', u2'⟩, hu1, hu2, hne, h12, h1c, h2c, hs1, hs2⟩ := wu12
            dsimp only at hu1 hu2 hne h12 h1c h2c hs1 hs2 hc0'Res
            simp only [Option.some.injEq, Prod.mk.injEq] at hc0'Res
            obtain ⟨rfl, rfl, rfl⟩ := hc0'Res
            let it : TwoItem n := ⟨u1', u2', c0'⟩
            have hd1 : degIn Gcur (Dcur \ {u1', u2'}) u1' ≤ 1 := by
              have hsp := degIn_sdiff Gcur (insert_subset hu1 (singleton_subset_iff.mpr hu2)) u1'
              have h1 : 1 ≤ degIn Gcur ({u1', u2'} : Finset (Fin n)) u1' :=
                card_pos.mpr ⟨u2', (mem_nbrsIn Gcur).mpr ⟨mem_insert_of_mem (mem_singleton_self _), h12⟩⟩
              have h2 := hstCur.hDdeg u1' hu1; omega
            have hd2 : degIn Gcur (Dcur \ {u1', u2'}) u2' ≤ 1 := by
              have hsp := degIn_sdiff Gcur (insert_subset hu1 (singleton_subset_iff.mpr hu2)) u2'
              have h1 : 1 ≤ degIn Gcur ({u1', u2'} : Finset (Fin n)) u2' :=
                card_pos.mpr ⟨u1', (mem_nbrsIn Gcur).mpr ⟨mem_insert_self _ _, h12.symm⟩⟩
              have h2 := hstCur.hDdeg u2' hu2; omega
            have hStep : TwoChain M Gcur (splicePair Gcur (Dcur \ {u1', u2'}) u1' u2')
                Dcur (Dcur \ {u1', u2'}) Ccur (Ccur.erase c0') [it] :=
              TwoChain.cons Gcur _ _ Dcur _ Ccur _ it [] hu1 hu2 hne hc0' h12 h1c h2c hs1 hs2
                (splicePair_spec Gcur hd1 hd2).2 (TwoChain.nil _ _ _)
            have hRec1 : DelRecValid ∅ ∅ 2 ⟨{u1', u2'}, c0', Gcur, splicePair Gcur (Dcur \ {u1', u2'}) u1' u2', Dcur, Ccur, instCur⟩ :=
              (twoStep_spec Gcur (it := it) hstCur hu1 hu2 hne hc0' h12 h1c h2c hs1 hs2).2.1
            have hdel' : DelChainValid ∅ ∅ 2 G (splicePair Gcur (Dcur \ {u1', u2'}) u1' u2')
                B (Dcur \ {u1', u2'}) X0 (Ccur.erase c0')
                (⟨{u1', u2'}, c0', Gcur, splicePair Gcur (Dcur \ {u1', u2'}) u1' u2', Dcur, Ccur, instCur⟩ :: recs) :=
              ⟨hRec1, rfl, rfl, rfl, hdel⟩
            have hih := ih (splicePair Gcur (Dcur \ {u1', u2'}) u1' u2')
              (Dcur \ {u1', u2'}) (Ccur.erase c0') (sched ++ [it])
              (⟨{u1', u2'}, c0', Gcur, splicePair Gcur (Dcur \ {u1', u2'}) u1' u2', Dcur, Ccur, instCur⟩ :: recs)
              (twoChain_append hch hStep) hdel' (by simp [hlen]) (by simp; omega)
            cases hrec : exhaustTwoFrom_loop G V B A hB S X t c M q
                (splicePair Gcur (Dcur \ {u1', u2'}) u1' u2') (Dcur \ {u1', u2'}) (Ccur.erase c0')
                (sched ++ [it]) (⟨{u1', u2'}, c0', Gcur, splicePair Gcur (Dcur \ {u1', u2'}) u1' u2', Dcur, Ccur, instCur⟩ :: recs) with
            | inl ex => rw [hrec] at hih; exact hih
            | inr ed =>
              rw [hrec] at hih; dsimp only at hih ⊢
              exact ⟨hih.1, by simp at hih; omega, fun heq => by simp at hih; omega⟩
        | none =>
          dsimp only
          have hNoAdj : ∀ c0 ∈ Ccur \ M, ∀ u1 ∈ Dcur, ∀ u2 ∈ Dcur,
              u1 ≠ u2 → Gcur.Adj u1 u2 → Gcur.Adj u1 c0 → Gcur.Adj u2 c0 →
              (∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj u1 c') → ¬ ∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj u2 c' := by
            intro c0 hc0 u1 hu1 u2 hu2 hne h12 h1c h2c hs1 hs2
            have hN := List.findSome?_eq_none_iff.mp hadj c0 ((Finset.mem_sort (· ≤ ·)).mpr hc0)
            cases hf2 : CompUtil.findFin2 (fun u1 u2 =>
                u1 ∈ Dcur ∧ u2 ∈ Dcur ∧ u1 ≠ u2 ∧ Gcur.Adj u1 u2 ∧ Gcur.Adj u1 c0 ∧ Gcur.Adj u2 c0 ∧
                (∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj u1 c') ∧ (∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj u2 c')) with
            | some _ => rw [hf2] at hN; simp at hN
            | none => exact (CompUtil.findFin2_eq_none_iff _).mp hf2 u1 u2 ⟨hu1, hu2, hne, h12, h1c, h2c, hs1, hs2⟩
          cases htwo : CompUtil.findFinset (Ccur \ M) (fun c0 =>
              2 ≤ (Dcur.filter fun y => Gcur.Adj y c0 ∧ ∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj y c').card) with
          | some c0 =>
            dsimp only
            obtain ⟨hc0, hSolGe⟩ := CompUtil.findFinset_some htwo
            set Solos := Dcur.filter fun y => Gcur.Adj y c0 ∧ ∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj y c'
            have hc0C : c0 ∈ Ccur := (mem_sdiff.mp hc0).1
            have hc0NotD : c0 ∉ Dcur := Finset.disjoint_right.mp hstCur.hDC hc0C
            have hSolInd : IsIndep Gcur Solos := fun v hv w hw hvw =>
              hNoAdj c0 hc0 v (mem_filter.mp hv).1 w (mem_filter.mp hw).1 (Gcur.ne_of_adj hvw)
                hvw (mem_filter.mp hv).2.1 (mem_filter.mp hw).2.1 (mem_filter.mp hv).2.2 (mem_filter.mp hw).2.2
            have hSolSub : Solos ⊆ nbrsIn Gcur Dcur c0 := fun y hy =>
              (mem_nbrsIn Gcur).mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1.symm⟩
            have hSolLe3 : Solos.card ≤ 3 := (card_le_card hSolSub).trans (hstCur.hCdeg c0 hc0)
            have hSolCard : Solos.card = 2 ∨ Solos.card = 3 := by omega
            have hTwoCase : Solos.card = 2 → ∀ z ∈ nbrsIn Gcur Dcur c0, z ∉ Solos → degIn Gcur Dcur z ≤ 1 := by
              intro _ z hz hzNot
              obtain ⟨hzD, hcz⟩ := (mem_nbrsIn Gcur).mp hz
              have hCge2 : 2 ≤ degIn Gcur Ccur z := by
                have hex : ∃ c' ∈ Ccur.erase c0, Gcur.Adj z c' := by
                  by_contra hno; push Not at hno; exact hzNot (mem_filter.mpr ⟨hzD, hcz.symm, hno⟩)
                obtain ⟨c', hc', hzc'⟩ := hex
                have hpair : ({c0, c'} : Finset (Fin n)) ⊆ nbrsIn Gcur Ccur z :=
                  insert_subset ((mem_nbrsIn Gcur).mpr ⟨hc0C, hcz.symm⟩)
                    (singleton_subset_iff.mpr ((mem_nbrsIn Gcur).mpr ⟨mem_of_mem_erase hc', hzc'⟩))
                have := card_le_card hpair; rwa [card_pair (mem_erase.mp hc').1.symm] at this
              have ht' := hstCur.hTot z hzD; omega
            cases hfp2 : findPairB2 Gcur Dcur c0 (q + 1) Solos with
            | some vwP =>
              rcases vwP with ⟨v, w, P⟩
              dsimp only
              unfold findPairB2 at hfp2
              obtain ⟨v', hv'Mem, hv'Res⟩ := List.exists_of_findSome?_eq_some hfp2
              have hv'Sol : v' ∈ Solos := (Finset.mem_sort (· ≤ ·)).mp hv'Mem
              obtain ⟨w', hw'Mem, hw'Res⟩ := List.exists_of_findSome?_eq_some hv'Res
              have hw'Sol : w' ∈ Solos := (Finset.mem_sort (· ≤ ·)).mp hw'Mem
              by_cases hvwne : v' ≠ w'
              · rw [ite_eq_left hvwne] at hw'Res
                have hor := orientTwoColor_spec Gcur (insert c0 ((Dcur.erase v').erase w')) (q + 1)
                cases ho : orientTwoColor Gcur (insert c0 ((Dcur.erase v').erase w')) (q + 1) with
                | none => rw [ho] at hw'Res; cases hw'Res
                | some P' =>
                  rw [ho] at hw'Res hor
                  simp only [Option.some.injEq, Prod.mk.injEq] at hw'Res
                  obtain ⟨rfl, rfl, rfl⟩ := hw'Res
                  obtain ⟨hPsub, hPcard, hPi, hQi⟩ := hor
                  set D'' := insert c0 ((Dcur.erase v').erase w')
                  let g' : Fin n → Fin 2 := fun x => if x ∈ P' then (0 : Fin 2) else (1 : Fin 2)
                  have hD''card : D''.card = 2 * (q + 1) := by
                    rw [card_insert_of_notMem (fun h => hc0NotD (mem_of_mem_erase (mem_of_mem_erase h))),
                      card_erase_of_mem (mem_erase.mpr ⟨hvwne.symm, (mem_filter.mp hw'Sol).1⟩),
                      card_erase_of_mem (mem_filter.mp hv'Sol).1, hstCur.hDcard]; omega
                  have hg' : IsEqualOn Gcur D'' 2 g' := by
                    refine ⟨fun x hx y hy hxy => ?_, ?_⟩
                    · by_cases hxP : x ∈ P' <;> by_cases hyP : y ∈ P'
                      · exact (hPi x hxP y hyP hxy).elim
                      · simp [g', hxP, hyP]
                      · simp [g', hxP, hyP]
                      · exact (hQi x (mem_sdiff.mpr ⟨hx, hxP⟩) y (mem_sdiff.mpr ⟨hy, hyP⟩) hxy).elim
                    · have hc0' : colorClassOn D'' g' (0 : Fin 2) = P' := by
                        ext x; simp only [colorClassOn, mem_filter, g']
                        by_cases hxP : x ∈ P'; simp [hxP, hPsub hxP]; simp [hxP]
                      have hc1' : colorClassOn D'' g' (1 : Fin 2) = D'' \ P' := by
                        ext x; simp only [colorClassOn, mem_filter, mem_sdiff, g']
                        by_cases hxP : x ∈ P' <;> simp [hxP]
                      have hcard : ∀ i : Fin 2, (colorClassOn D'' g' i).card = q + 1 := fun i => by
                        fin_cases i
                        · change (colorClassOn D'' g' (0 : Fin 2)).card = q + 1; rw [hc0', hPcard]
                        · change (colorClassOn D'' g' (1 : Fin 2)).card = q + 1
                          rw [hc1', card_sdiff_of_subset hPsub, hD''card, hPcard]; omega
                      intro i j; rw [hcard i, hcard j]
                  exact localExit_twoSoloReplace_fn_spec G (hB := hB) st (Or.inr ⟨hX, ht, hXleaf⟩)
                    hdel (by omega) hstCur.hDcard (by rw [hstCur.hCcard, hlen, st.full X hX]; omega)
                    (hMsubIf ▸ hstCur.hMC) (mem_filter.mp hv'Sol).1 (mem_filter.mp hw'Sol).1
                    (hMsubIf ▸ hc0) hvwne (hSolInd v' hv'Sol w' hw'Sol) (mem_filter.mp hv'Sol).2.2
                    (mem_filter.mp hw'Sol).2.2 hstCur.hCind hg'
              · rw [ite_eq_right hvwne] at hw'Res; cases hw'Res
            | none =>
              exfalso
              obtain ⟨v, hvSol, w, hwSol, hvwne, P, hPsub, hPcard, hPi, hQi⟩ :=
                KKMS.lem_solos Gcur hstCur.hDcard hstCur.hBip hstCur.hDdeg hc0NotD
                  (hstCur.hCdeg c0 hc0) hSolSub hSolInd hSolCard hTwoCase
              unfold findPairB2 at hfp2
              have h1 := List.findSome?_eq_none_iff.mp hfp2 v ((Finset.mem_sort (· ≤ ·)).mpr hvSol)
              have h2 := List.findSome?_eq_none_iff.mp h1 w ((Finset.mem_sort (· ≤ ·)).mpr hwSol)
              rw [ite_eq_left hvwne] at h2
              have hor := orientTwoColor_spec Gcur (insert c0 ((Dcur.erase v).erase w)) (q + 1)
              cases ho : orientTwoColor Gcur (insert c0 ((Dcur.erase v).erase w)) (q + 1) with
              | some _ => simp [ho] at h2
              | none => rw [ho] at hor; exact hor ⟨P, hPsub, hPcard, hPi, hQi⟩
          | none =>
            dsimp only
            refine ⟨⟨⟨⟨Gcur, instCur, Dcur, Ccur, q + 1, sched, hch, hq, hstCur, hDsub, hCsub, hAdjC, hDelNoC,
              fun y hy => by
                by_contra hno; push Not at hno
                exact CompUtil.findFinset_none hmiss y hy fun c' hc' hadj => hno c' hc' ((hAdjC y hy c' hc').mp hadj),
              fun m hm y hy ⟨hym, honly⟩ =>
                (CompUtil.findFin2_eq_none_iff _).mp hms y m
                  ⟨hy, hm, (hAdjC y hy m (hstCur.hMC hm)).mpr hym,
                    fun c' hc' hadj => honly c' hc' ((hAdjC y hy c' (mem_of_mem_erase hc')).mp hadj)⟩,
              fun c0 hc0 => by
                have hlt := CompUtil.findFinset_none htwo c0 hc0
                have heq : (Dcur.filter fun y => G.Adj y c0 ∧ ∀ c' ∈ Ccur.erase c0, ¬ G.Adj y c') =
                    (Dcur.filter fun y => Gcur.Adj y c0 ∧ ∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj y c') := by
                  ext y; simp only [mem_filter]
                  exact and_congr_right fun hy => and_congr (hAdjC y hy c0 (mem_sdiff.mp hc0).1).symm
                    (forall_congr' fun c' => forall_congr' fun hc' => not_congr (hAdjC y hy c' (mem_of_mem_erase hc')).symm)
                rw [heq]; omega⟩, rfl, rfl, rfl, rfl, rfl⟩⟩, le_rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Outcome of computable step-by-step replay (`replayStepInd_fn`). -/
inductive ReplayStepOut (n : ℕ) : Type where
  | markSolo (G'mid : SimpleGraph (Fin n)) (instMid : DecidableRel G'mid.Adj)
      (D'mid C'mid : Finset (Fin n)) (v m : Fin n) (qMid : ℕ) (recs : List (DelRec n))
  | done (G'fin : SimpleGraph (Fin n)) (instFin : DecidableRel G'fin.Adj)
      (D'fin : Finset (Fin n)) (qFin : ℕ) (recs : List (DelRec n))

/-- Computable step-by-step replay of a replacement schedule `sched'` (`replayStepInd_fn`). -/
def replayStepInd_fn (M1 : Finset (Fin n)) :
    (G'0 : SimpleGraph (Fin n)) → [DecidableRel G'0.Adj] →
    Finset (Fin n) → Finset (Fin n) → ℕ → List (TwoItem n) → List (DelRec n) →
    ReplayStepOut n
  | G'0, inst'0, D'0, _, q0, [], recs =>
    .done G'0 inst'0 D'0 q0 recs
  | G'0, inst'0, D'0, C0, q0, it' :: tl', recs =>
    if it'.c ∈ M1 then
      .markSolo G'0 inst'0 D'0 C0 it'.u1 it'.c q0 recs
    else
      let D'1 := D'0 \ {it'.u1, it'.u2}
      let C1 := C0.erase it'.c
      let G'1 := splicePair G'0 D'1 it'.u1 it'.u2
      let dr : DelRec n := ⟨{it'.u1, it'.u2}, it'.c, G'0, G'1, D'0, C0, inst'0⟩
      replayStepInd_fn M1 G'1 D'1 C1 (q0 - 1) tl' (dr :: recs)

set_option maxHeartbeats 1400000 in
omit [DecidableRel G.Adj] in
theorem replayStepInd_fn_spec {M M1 : Finset (Fin n)} {G0 Gcur G'0 : SimpleGraph (Fin n)}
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
        nbrsIn G'0 D'0 it'.u1 = {it'.u2} ∧ nbrsIn G'0 D'0 it'.u2 = {it'.u1} ∧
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
        rcases hCase0 with ⟨rfl, h1D', h2D'⟩ | ⟨h1D', h2D', hne', h12', _, _, hs1', hs2', _, _⟩
        · refine ⟨h1D', h2D', hne, (hAgree _ (mem_inter.mpr ⟨hu1, h1D'⟩) _ (mem_inter.mpr ⟨hu2, h2D'⟩)).mpr h12,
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
          obtain ⟨hx1, hx'1⟩ := mem_inter.mp hx
          obtain ⟨hy1, hy'1⟩ := mem_inter.mp hy
          rcases hCase0 with ⟨hitEq, h1D'', h2D''⟩ | ⟨_, _, _, _, hIso1, _, _, _, hOldPen, _⟩
          · rw [hsp' x y, hsp0 x y, hitEq]
            have hxy := hAgree x (mem_inter.mpr ⟨sdiff_subset hx1, sdiff_subset hx'1⟩) y (mem_inter.mpr ⟨sdiff_subset hy1, sdiff_subset hy'1⟩)
            have h1x := hAgree it.u1 (mem_inter.mpr ⟨hu1, h1D''⟩) x (mem_inter.mpr ⟨sdiff_subset hx1, sdiff_subset hx'1⟩)
            have h2y := hAgree it.u2 (mem_inter.mpr ⟨hu2, h2D''⟩) y (mem_inter.mpr ⟨sdiff_subset hy1, sdiff_subset hy'1⟩)
            have h1y := hAgree it.u1 (mem_inter.mpr ⟨hu1, h1D''⟩) y (mem_inter.mpr ⟨sdiff_subset hy1, sdiff_subset hy'1⟩)
            have h2x := hAgree it.u2 (mem_inter.mpr ⟨hu2, h2D''⟩) x (mem_inter.mpr ⟨sdiff_subset hx1, sdiff_subset hx'1⟩)
            simp only [hxy, h1x, h2y, h1y, h2x, hx1, hy1, hx'1, hy'1, true_and]
          · have hG'1eq : G'1.Adj x y ↔ G'0.Adj x y := by
              rw [hsp' x y]; constructor
              · rintro (h | ⟨_, hx'D, hy'D, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
                · exact h
                · have : x = it'.u2 := mem_singleton.mp (hIso1 ▸ (mem_nbrsIn G'0).mpr ⟨sdiff_subset hx'D, h1⟩)
                  exact ((mem_sdiff.mp hx'D).2 (this ▸ mem_insert_of_mem (mem_singleton_self _))).elim
                · have : y = it'.u2 := mem_singleton.mp (hIso1 ▸ (mem_nbrsIn G'0).mpr ⟨sdiff_subset hy'D, h1⟩)
                  exact ((mem_sdiff.mp hy'D).2 (this ▸ mem_insert_of_mem (mem_singleton_self _))).elim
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
              nbrsIn G'1 D'1 jt'.u1 = {jt'.u2} ∧ nbrsIn G'1 D'1 jt'.u2 = {jt'.u1} ∧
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
          rcases hjCase with ⟨hjEq, hj1D'0, hj2D'0⟩ | ⟨hj1D'0, hj2D'0, hjne', hj12', hjIso1, hjIso2, hjs1, hjs2, hjOld, hjDisj⟩
          · left
            have hNotT' : jt.u1 ∉ ({it'.u1, it'.u2} : Finset (Fin n)) ∧ jt.u2 ∉ ({it'.u1, it'.u2} : Finset (Fin n)) := by
              rcases hCase0 with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h0Disj⟩
              · exact ⟨(mem_sdiff.mp hjt1D1).2, (mem_sdiff.mp hjt2D1).2⟩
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
            have hIsoKeep : ∀ a b, a ∈ D'1 → b ∈ D'1 → nbrsIn G'0 D'0 a = {b} → nbrsIn G'1 D'1 a = {b} := by
              intro a b haD'1 hbD'1 haIso
              ext z; simp only [mem_nbrsIn, mem_singleton]
              constructor
              · rintro ⟨hzD'1, haz⟩
                rcases (hsp' a z).mp haz with h0 | ⟨_, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
                · exact mem_singleton.mp (haIso ▸ (mem_nbrsIn G'0).mpr ⟨sdiff_subset hzD'1, h0⟩)
                · have : it'.u1 = b := mem_singleton.mp (haIso ▸ (mem_nbrsIn G'0).mpr ⟨h1D', h1.symm⟩)
                  exact ((mem_sdiff.mp hbD'1).2 (this ▸ mem_insert_self _ _)).elim
                · have : it'.u2 = b := mem_singleton.mp (haIso ▸ (mem_nbrsIn G'0).mpr ⟨h2D', h2.symm⟩)
                  exact ((mem_sdiff.mp hbD'1).2 (this ▸ mem_insert_of_mem (mem_singleton_self _))).elim
              · intro hz; rw [hz]
                exact ⟨hbD'1, (hsp' a b).mpr (Or.inl ((mem_nbrsIn G'0).mp (haIso.symm ▸ mem_singleton_self b)).2)⟩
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
              hIsoKeep jt'.u1 jt'.u2 hj1D'1 hj2D'1 hjIso1,
              hIsoKeep jt'.u2 jt'.u1 hj2D'1 hj1D'1 hjIso2,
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

/-- Outcome of computable `testBipartiteReplay_fn`. -/
inductive ReplayOut (n r : ℕ) : Type where
  | exit (ex : PhaseExit n r)
  | improve (sd' : SavedTwoData n r)
  | none

/-- Computable Lemma 9.9 replay + adoption test (`testBipartiteReplay_fn`). -/
def testBipartiteReplay_fn (V B1 : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = 2)
    (sd : SavedTwoData n r) (H : Fin r) (c1 : Fin n → Fin r) (sched' : List (TwoItem n)) :
    ReplayOut n r :=
  match updateHelperEnv_fn G (s := s) V A hB sd.hs H c1 B1 (by omega) (fun h => by omega) with
  | Sum.inl (ex, _) => .exit ex
  | Sum.inr hs1 =>
    let X0 := colorClassOn (V \ B1) c1 sd.hs.X
    let M1 := movable G (V \ B1) c1 A sd.hs.X
    let tX1 := hs1.treeOf hs1.X
    match replayStepInd_fn M1 G B1 X0 s sched' [] with
    | .markSolo G'mid _ D'mid _ v m qMid recs =>
      .exit (localExit_markSolo_fn G V B1 D'mid A hB sd.hs.S sd.hs.X tX1 c1 recs v m
        (balanceTwo G'mid (D'mid.erase v) qMid))
    | .done G'fin _ D'fin qFin recs =>
      match exhaustTwoFrom_fn G V B1 A hB sd.hs.S sd.hs.X tX1 c1 qFin G'fin D'fin sd.C sched' recs with
      | Sum.inl ex => .exit ex
      | Sum.inr exh1 =>
        let sd1 : SavedTwoData n r := ⟨hs1, exh1⟩
        if sd.m < sd1.m ∨ (sd.m = sd1.m ∧ (sd1.Y G).card < (sd.Y G).card) then
          .improve sd1
        else
          .none

set_option maxHeartbeats 2200000 in
theorem testBipartiteReplay_fn_spec {V B1 : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = 2}
    {H : Fin r} {c1 : Fin n → Fin r} {sd : SavedTwoData n r}
    (hval : sd.Valid G V A s) (hd : ∀ x ∈ V, degIn G V x ≤ r) (hH : H ∈ sd.hs.Hs)
    (st1 : PhaseState G V A sd.hs.S 2 s c1 B1) (hbip1 : IsBipartiteOn G B1)
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn (V \ B1) c1 k = colorClassOn (V \ sd.hs.D) sd.hs.c k)
    (hMovKeep : movable G (V \ sd.hs.D) sd.hs.c A H ⊆ colorClassOn (V \ B1) c1 H)
    (sched' : List (TwoItem n)) (hlen : sched'.length = sd.exh.sched.length)
    (hRep : ∀ (i : ℕ) (hi : i < sd.exh.sched.length),
      let it := sd.exh.sched[i]
      let it' := sched'[i]'(by omega)
      it'.c = it.c ∧
      ((it' = it ∧ it.u1 ∈ B1 ∧ it.u2 ∈ B1) ∨
       (it'.u1 ∈ B1 ∧ it'.u2 ∈ B1 ∧ it'.u1 ≠ it'.u2 ∧ G.Adj it'.u1 it'.u2 ∧
        nbrsIn G B1 it'.u1 = {it'.u2} ∧ nbrsIn G B1 it'.u2 = {it'.u1} ∧
        (∀ c' ∈ sd.X0 V, G.Adj it'.u1 c' ↔ c' = it.c) ∧ (∀ c' ∈ sd.X0 V, G.Adj it'.u2 c' ↔ c' = it.c) ∧
        (nbrsIn G sd.B it.u1 ⊆ {it.u2} ∨ nbrsIn G sd.B it.u2 ⊆ {it.u1}) ∧
        (∀ j (hj : j < sched'.length), j ≠ i →
          it'.u1 ≠ sched'[j].u1 ∧ it'.u1 ≠ sched'[j].u2 ∧ it'.u2 ≠ sched'[j].u1 ∧ it'.u2 ≠ sched'[j].u2)))) :
    match testBipartiteReplay_fn G (s := s) V B1 A hB sd H c1 sched' with
    | .exit ex => ex.Valid G V A s
    | .improve sd' =>
      sd'.Valid G V A s ∧
      replayIndex n sd.m (sd.Y G).card < replayIndex n sd'.m (sd'.Y G).card
    | .none =>
      let D1 := B1 \ schedVerts sched'
      (∀ v ∈ D1, 1 ≤ degIn G sd.C v) ∧
      (sd.Y G).card ≤ (D1.filter fun v => 2 ≤ degIn G sd.C v).card := by
  obtain ⟨⟨sv, hS, hc, hD, hX, hHs, _, hGcur, hDcur, hCcur, _, hSched⟩⟩ := sd.toSavedTwo hval
  have hStruct1 : (2 = 2 → IsBipartiteOn G B1) ∧ (3 ≤ 2 → IsClean G B1 2) :=
    ⟨fun _ => hbip1, fun h => by omega⟩
  have hupd := updateHelperEnv_fn_spec G (hB := hB) hval.1 hd hH st1 hStruct1 hOtherEq hMovKeep (fun h => by omega)
  unfold testBipartiteReplay_fn
  cases hup : updateHelperEnv_fn G (s := s) V A hB sd.hs H c1 B1 (by omega) (fun h => by omega) with
  | inl exOt =>
    rcases exOt with ⟨ex, ot⟩
    rw [hup] at hupd; dsimp only; exact hupd.1
  | inr hs1 =>
    rw [hup] at hupd; dsimp only
    obtain ⟨hval1, hS1, hc1, hB1, hX1, _, _⟩ := hupd
    have hXmem : sd.hs.X ∈ A.erase sd.hs.S := hS ▸ hX ▸ sv.env.hX
    have hXneH : sd.hs.X ≠ H := fun e => sv.env.hXnotHs (hX ▸ e ▸ hHs.symm ▸ hH)
    have hXeq : colorClassOn (V \ B1) c1 sd.hs.X = sd.X0 V :=
      hOtherEq sd.hs.X (mem_erase.mpr ⟨hXneH, mem_of_mem_erase hXmem⟩)
    set M1 := movable G (V \ B1) c1 A sd.hs.X
    have hSt0 : TwoState G sd.B (sd.X0 V) (sd.M G V A) s := by
      have := twoState_of_phase G sv.env.st hd sv.env.hX (sv.env.hStruct.1 rfl)
      rwa [show sv.env.D = sd.B from hD, show colorClassOn (V \ sd.B) sv.env.c sv.env.X = sd.X0 V by rw [hc, hX]; rfl,
        show movable G (V \ sd.B) sv.env.c A sv.env.X = sd.M G V A by rw [hc, hX]; rfl] at this
    have hSt1 : TwoState G B1 (colorClassOn (V \ B1) c1 sd.hs.X) M1 s :=
      twoState_of_phase G st1 hd hXmem hbip1
    obtain ⟨htX1, hXleaf1⟩ := hval1.2.2 hs1.X (mem_insert_self _ _)
    rw [hS1, hc1, hB1] at htX1
    rw [hS1] at hXleaf1
    have hXleaf1' : sd.hs.X ∉ internal A sd.hs.S (hs1.treeOf hs1.X) := hX1 ▸ hXleaf1
    have hAS : A ≠ {sd.hs.S} := fun e => by
      have h1 := mem_erase.mp hXmem; rw [e] at h1; exact h1.1 (mem_singleton.mp h1.2)
    obtain ⟨⟨exh0, hG0, hD0, hC0, _, hSc0⟩⟩ := hval.2
    have hch0 : TwoChain (sd.M G V A) G sd.exh.Gcur sd.B sd.D (sd.X0 V) sd.C sd.exh.sched := by
      have := exh0.hchain
      rwa [hG0, hD0, hC0, hSc0] at this
    have hrepSp := replayStepInd_fn_spec G (Gbase := G) (Dbase := B1) (Cbase := colorClassOn (V \ B1) c1 sd.hs.X)
      (recs0 := []) (hXeq.symm ▸ hch0) hlen (hXeq.symm ▸ hSt0) hSt1 ⟨rfl, rfl, rfl⟩
      (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      (by intro i hi; simpa [hXeq] using hRep i hi)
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
      exact localExit_markSolo_fn_spec G (hB := hB) st1 (Or.inr ⟨hXmem, htX1, hXleaf1'⟩)
        hdelMid (by simp at hlenMid; omega) hstMid.hDcard
        (by simp at hlenMid; rw [hstMid.hCcard, st1.full sd.hs.X hXmem]; omega)
        (hMif ▸ hstMid.hMC) hvMid (hMif ▸ hmM1) hvonly hstMid.hCind hg
    | done G'fin instFin D'fin qFin recs =>
      rw [hrep] at hrepSp; dsimp only
      let : DecidableRel G'fin.Adj := instFin
      obtain ⟨hchFin, hdelFin, hlenFin, hqFin, _, hD'finEq, _⟩ := hrepSp
      have hexhSp := exhaustTwoFrom_fn_spec G (hB := hB) st1 hXmem htX1 hXleaf1' hbip1 hd
        hchFin hdelFin (by simpa using hlenFin) hqFin
      cases hexh : exhaustTwoFrom_fn G V B1 A hB sd.hs.S sd.hs.X (hs1.treeOf hs1.X) c1 qFin G'fin D'fin sd.C sched' recs with
      | inl ex =>
        rw [hexh] at hexhSp; exact hexhSp
      | inr exh1 =>
        rw [hexh] at hexhSp; dsimp only at hexhSp ⊢
        obtain ⟨hexh1Val, hlenGe, hEqSame⟩ := hexhSp
        set sd1 : SavedTwoData n r := ⟨hs1, exh1⟩
        have hsd1Val : sd1.Valid G V A s := ⟨hval1, by rwa [hB1, hc1, hX1]⟩
        have hm1LeN : sd1.m ≤ n := by
          obtain ⟨⟨e1, _, _, _, _, hsc1⟩⟩ := hexh1Val
          have h1 : sd1.m ≤ s := by change exh1.sched.length ≤ s; rw [← hsc1]; have := e1.hq; omega
          have h2 : s ≤ n := by
            have := st1.full sd.hs.X hXmem
            have := card_le_univ (colorClassOn (V \ B1) c1 sd.hs.X); simp at this; omega
          omega
        have hYleN : (sd.Y G).card ≤ n := by simpa using card_le_univ (sd.Y G)
        by_cases hImp : sd.m < sd1.m ∨ (sd.m = sd1.m ∧ (sd1.Y G).card < (sd.Y G).card)
        · rw [ite_eq_left hImp]; dsimp only
          exact ⟨hsd1Val, (replay_progress hm1LeN hYleN hImp).1⟩
        · rw [ite_eq_right hImp]; dsimp only
          have hmsEq : exh1.sched.length = sched'.length := by
            unfold SavedTwoData.m at hImp; dsimp only [sd1] at hImp; omega
          obtain ⟨hD1eq, hC1eq⟩ := hEqSame hmsEq
          have hD1eq' : exh1.Dcur = B1 \ schedVerts sched' := hD1eq.trans hD'finEq
          have hY1eq : sd1.Y G = (B1 \ schedVerts sched').filter (fun v => 2 ≤ degIn G sd.C v) := by
            unfold SavedTwoData.Y SavedTwoData.D SavedTwoData.C; dsimp only [sd1]; rw [hD1eq', hC1eq]; rfl
          obtain ⟨⟨e1, _, hD1e, hC1e, _, _⟩⟩ := hexh1Val
          refine ⟨fun v hv => ?_, ?_⟩
          · obtain ⟨c', hc', hvc'⟩ := e1.hAllHit v (hD1e.symm ▸ hD1eq'.symm ▸ hv)
            exact card_pos.mpr ⟨c', (mem_nbrsIn G).mpr ⟨hC1eq ▸ hC1e ▸ hc', hvc'⟩⟩
          · have h1 : sd.m = sd1.m := by
              change sd.exh.sched.length = exh1.sched.length; omega
            rw [← hY1eq]
            by_contra hlt; exact hImp (Or.inr ⟨h1, Nat.lt_of_not_ge hlt⟩)

end KKMS.FixedReplayCore
