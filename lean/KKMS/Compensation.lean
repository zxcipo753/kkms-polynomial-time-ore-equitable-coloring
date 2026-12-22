module

public import KKMS.SwitchRadius

@[expose] public section

/-! The depth bound in the final paragraph of Section 7, for the recursive
function used by the original solver. This argument does not use the correctness
hypotheses of the recursive calls. Even an unsuccessful lift fits in the bound. -/

namespace KKMS.Compensation

open SimpleGraph Finset Imbalance ImbalanceRegular

variable {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma block_size {V Q : Finset (Fin n)} (h : findRCliqueDegLe G V r = some Q) :
    Q ⊆ V ∧ r ≤ Q.card := by
  unfold findRCliqueDegLe at h
  obtain ⟨x, hx, hm⟩ := List.exists_of_findSome?_eq_some h
  have hxV := (Finset.mem_sort (· ≤ ·)).mp hx
  change (cliquesAtVertex G V r x).1.head? = some Q at hm
  have hQ : Q ∈ (cliquesAtVertex G V r x).1 := by
    cases hl : (cliquesAtVertex G V r x).1 with
    | nil => rw [hl] at hm; cases hm
    | cons A rest =>
      rw [hl, List.head?_cons, Option.some.injEq] at hm
      exact List.mem_cons.mpr (Or.inl hm.symm)
  let S := nbrsIn G V x
  have hS : S ⊆ V := fun _ hy => ((mem_nbrsIn G).mp hy).1
  have hnx : x ∉ S := fun hx' => G.loopless.irrefl x ((mem_nbrsIn G).mp hx').2
  unfold cliquesAtVertex at hQ
  dsimp only at hQ
  by_cases hd : S.card = r - 1
  · rw [ite_eq_left hd] at hQ
    cases hk : (cliquesAtVertex.checkPairs G (S.sort (· ≤ ·)) 0).1 with
    | false => rw [hk] at hQ; simp at hQ
    | true =>
      rw [hk] at hQ
      have he : Q = insert x S := List.mem_singleton.mp hQ
      rw [he, card_insert_of_notMem hnx]
      exact ⟨insert_subset hxV hS, by omega⟩
  rw [ite_eq_right hd] at hQ
  by_cases he : S.card = r
  · rw [ite_eq_left he] at hQ
    cases hi : (cliquesAtVertex.findMissing G (S.sort (· ≤ ·)) none 0).1 with
    | none => rw [hi] at hQ; cases hQ
    | some iv =>
      rw [hi] at hQ
      obtain ⟨w, _, hw⟩ := List.mem_map.mp hQ
      have hh : insert x (S.erase w) = Q := hw
      have hn : x ∉ S.erase w := fun h' => hnx (mem_of_mem_erase h')
      rw [← hh, card_insert_of_notMem hn]
      refine ⟨insert_subset hxV (Subset.trans (erase_subset _ _) hS), ?_⟩
      by_cases hwS : w ∈ S
      · rw [card_erase_of_mem hwS]; omega
      · rw [erase_eq_of_notMem hwS]; omega
  rw [ite_eq_right he] at hQ
  cases hQ

lemma square_size {V : Finset (Fin n)} {a b c d e z : Fin n}
    (h : findPathSquare6 G V = some (a,b,c,d,e,z)) :
    let W : Finset (Fin n) := {b,c,d,e}
    W ⊆ V ∧ W.card = 4 := by
  obtain ⟨hnd, hm, _, _⟩ := (findPathSquare6_spec G (V := V)).1 a b c d e z h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨_, ⟨hbc, hbd, hbe, _⟩, ⟨hcd, hce, _⟩, ⟨hde, _⟩, _⟩ := hnd
  dsimp only
  refine ⟨insert_subset (hm b (by simp)) (insert_subset (hm c (by simp))
    (insert_subset (hm d (by simp)) (singleton_subset_iff.mpr (hm e (by simp))))), ?_⟩
  rw [card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      card_insert_of_notMem (by simp [hcd, hce]), card_insert_of_notMem (by simp [hde]),
      card_singleton]

lemma remove_block {V Q : Finset (Fin n)} {t : ℕ} (hs : Q ⊆ V) (hc : r ≤ Q.card)
    (ht : r * t ≤ (V \ Q).card) : r * (t + 1) ≤ V.card := by
  have := card_le_card hs
  rw [card_sdiff_of_subset hs] at ht
  rw [Nat.mul_succ]
  omega

set_option maxHeartbeats 1500000 in
theorem descent_bound (fuel : ℕ) :
    ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (V : Finset (Fin n)) (k : ℕ)
      (f : Fin n → Fin k), k * (imbalanceSolveNonBasic H V k fuel f).2.descents ≤ V.card := by
  induction fuel with
  | zero =>
    intro H _ V k f
    simp [imbalanceSolveNonBasic]
  | succ fuel ih =>
    intro H _ V k f
    rw [imbalanceSolveNonBasic]
    cases hloc : tryLocalMoves H V k f with
    | some c => exact Nat.zero_le _
    | none =>
      dsimp only
      cases hQ : findRCliqueDegLe H V k with
      | some Q =>
        dsimp only
        obtain ⟨hsub, hsize⟩ := block_size H hQ
        have hle := hsize.trans (card_le_card hsub)
        set U := V \ Q
        have dec (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (g : Fin n → Fin k) :
            k * ((imbalanceSolveNonBasic J U k fuel g).2.descents + 1) ≤ V.card :=
          remove_block hsub hsize (ih J U k g)
        have stay (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (g : Fin n → Fin k) :
            k * (imbalanceSolveNonBasic J U k fuel g).2.descents ≤ V.card :=
          (ih J U k g).trans (card_le_card sdiff_subset)
        by_cases hb : (Q.sort (· ≤ ·)).any (fun q => decide (degIn H U q = 0)) = true
        · simp only [ite_eq_left hb]
          cases (imbalanceSolveNonBasic H U k fuel f).1 with
          | some _ => exact dec H f
          | none => exact stay H f
        simp only [ite_eq_right hb]
        cases (findNonBasicPortPair H V Q k).1 with
        | none => exact Nat.zero_le _
        | some xy =>
          obtain ⟨x, y⟩ := xy
          dsimp only
          by_cases hxy : f x ≠ f y
          · simp only [ite_eq_left hxy]
            cases (imbalanceSolveNonBasic (addEdge H x y) U k fuel f).1 with
            | some _ => exact dec (addEdge H x y) f
            | none => exact stay (addEdge H x y) f
          simp only [ite_eq_right hxy]
          set P := Q.biUnion (fun q => nbrsIn H U q)
          set z := ((P.sort (· ≤ ·)).find? (fun w => decide (f w ≠ f x))).getD x
          cases kempeSeparatePorts H U k f x y z with
          | inl _ => exact (Nat.mul_one k).le.trans hle
          | inr g =>
            dsimp only
            cases (imbalanceSolveNonBasic (addEdge H x y) U k fuel g).1 with
            | some _ => exact dec (addEdge H x y) g
            | none => exact stay (addEdge H x y) g
      | none =>
        dsimp only
        by_cases hk : k = 4
        · rw [dite_eq_left hk]
          subst k
          simp only [Fin.cast_refl, id_eq]
          cases hsq : findPathSquare6 H V with
          | none => exact Nat.zero_le _
          | some tup =>
            obtain ⟨a,b,c,d,e,z⟩ := tup
            dsimp only
            obtain ⟨hw, hc⟩ := square_size H hsq
            set W : Finset (Fin n) := {b,c,d,e}
            set g := separateSquareEnds H V f a b c d z
            by_cases he : g b = g e
            · rw [ite_eq_left he]
              have hle : 4 * 1 ≤ V.card := hc.ge.trans (card_le_card hw)
              cases directListLift H V W g <;> exact hle
            rw [ite_eq_right he]
            have hrec := ih (addEdge H a z) (V \ W) 4 g
            cases (imbalanceSolveNonBasic (addEdge H a z) (V \ W) 4 fuel g).1 with
            | none => exact hrec.trans (card_le_card sdiff_subset)
            | some g' =>
              dsimp only
              cases directListLift H V W g' <;> exact remove_block hw hc.ge hrec
        rw [dite_eq_right hk]
        cases trialSwaps H V k 3 f with
        | some _ => exact Nat.zero_le _
        | none =>
          dsimp only
          by_cases h3 : k = 3
          · rw [dite_eq_left h3]
            subst k
            simp only [Fin.cast_refl, id_eq]
            cases tryThreeCycle H V f <;> exact Nat.zero_le _
          rw [dite_eq_right h3]
          exact Nat.zero_le _

lemma stages (V : Finset (Fin n)) (f : Fin n → Fin r) :
    r * (imbalanceSolveOn G V r f).2.descents ≤ V.card := by
  dsimp only [imbalanceSolveOn]
  cases (isBasicDecomposable G V r).1 with
  | true => exact Nat.zero_le _
  | false => exact descent_bound V.card G V r f

lemma stage_area {t : ℕ} (hr : r ≤ n) (ht : r * t ≤ n) :
    (t + 1) * (n * r) ≤ 2 * n ^ 2 := by
  calc (t + 1) * (n * r) = (r * t + r) * n := by ring
       _ ≤ (n + n) * n := Nat.mul_le_mul_right _ (Nat.add_le_add ht hr)
       _ = _ := by ring

theorem theorem1_6_compensationStages : SpecGate.Theorem1_6_CompensationStagesStmt := by
  refine ⟨fun _ r G _ f => imbalanceSolveOn G univ r f, ?_⟩
  intro n r hn hr hdiv G _ f hOre heq
  have hs := imbalanceSolveOn_spec G hr ((hasOreOn_univ_iff G _).mpr hOre)
    ((isEqualOn_univ_iff G r f).mpr heq)
  have hd : r * (imbalanceSolveOn G univ r f).2.descents ≤ n := by
    simpa using stages G univ f
  refine ⟨hs.1.trans (isRigidOn_univ_iff G r),
    fun c hc => (isNearOn_univ_iff G r c).mp (hs.2.1 c hc), ?_, hd,
    stage_area (Nat.le_of_dvd hn hdiv) hd⟩
  simpa using hs.2.2 (by simpa using hn)

end KKMS.Compensation
