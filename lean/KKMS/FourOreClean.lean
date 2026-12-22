module

public import KKMS.RepairFour
public import KKMS.FixedBalance
public import KKMS.FixedPhase

@[expose] public section

/-!
# Section 8.8: Payer-Graph Cleaning under `Θ ≤ 8, Δ ≤ 5` (`KKMS/FourOreClean.lean`)

Implements and proves completely (self-contained) Section 8.8
(`lem:depart`, `lem:epoch`, and the `a = 1` four-color repair) under the unrestricted Ore
bound `Θ ≤ 8` on irreducible `K_4`-free graphs (`Δ ≤ 5`):
- **Part 1 (`b = 3`, `r = 4, a = 1`)**:
  - `K_{3,3}` characterization under `Θ ≤ 8, Δ ≤ 5`: every vertex of a `K_{3,3}` in `D = V \ S`
    is nonlarge (`deg_V = 4`, `deg_D = 3`, `deg_S = 1`).
  - `soloExitFourA1`: all 3 cases of a solo exit (including Case 3 for large `c` of degree 5).
  - `cleanEpochFourA1` (`lem:epoch` for `(4, 1, 3)`): either exits to equal / `a ≥ 2` or
    strictly decreases `2 * (N - #largePayers) + #K33`.
  - `solveOneAccFourOre`: complete `a = 1` repair for `r = 4, Θ ≤ 8, Δ ≤ 5, K_4`-free,
    using at most one 3-color construction (`BicliqueTransfer.solveDisconnectedThree`).
- **Part 2 (`b = 2`, `r = 4, a = 2`)**:
  - `K_{1,3}` (bad) and odd-cycle (hard) components in `D = V \ (S ∪ X)`.
  - `lem_depart_two`: deletability when clean, when in a `K_{1,3}`, or after an insertion
    creates an odd cycle.
  - `soloExitFourA2`: marked export and 3-case solo exit for `a = 2, b = 2`.
  - `cleanEpochFourA2` (`lem:epoch` for `(4, 2, 2)`): either exits to equal / `a ≥ 3` or
    returns a bipartite `D'` with strictly smaller `2 * (N - #largePayers) + #K13`.
  - `cleanAllFourA2`: cleans all `K_{1,3}` components, returning either equal / `a ≥ 3` or
    a bipartite `D` of maximum degree `≤ 2`.
-/

namespace KKMS.FourOreClean

open SimpleGraph Finset RepairFour FixedBalance

variable {N : ℕ}

/-! ### Common Degree-Split Helpers -/

lemma proper_of_indep_classes' (G : SimpleGraph (Fin N)) {r : ℕ}
    (V : Finset (Fin N)) (c : Fin N → Fin r)
    (h : ∀ col : Fin r, IsIndep G (colorClassOn V c col)) :
    IsProperOn G V r c := fun u hu v hv hadj heq =>
  h (c u) u (mem_filter.mpr ⟨hu, rfl⟩) v (mem_filter.mpr ⟨hv, heq.symm⟩) hadj

lemma degIn_split_sdiff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} (hSV : S ⊆ V) (u : Fin N) :
    degIn G V u = degIn G S u + degIn G (V \ S) u := by
  have hdisj : Disjoint (nbrsIn G S u) (nbrsIn G (V \ S) u) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 =>
      (mem_sdiff.mp ((mem_nbrsIn G).mp hz2).1).2 ((mem_nbrsIn G).mp hz1).1
  have hunion : nbrsIn G S u ∪ nbrsIn G (V \ S) u = nbrsIn G V u := by
    ext z; simp only [mem_union, mem_nbrsIn, mem_sdiff]
    constructor
    · rintro (⟨hzS, h⟩ | ⟨⟨hzV, _⟩, h⟩)
      · exact ⟨hSV hzS, h⟩
      · exact ⟨hzV, h⟩
    · rintro ⟨hzV, h⟩
      by_cases hzS : z ∈ S
      · exact Or.inl ⟨hzS, h⟩
      · exact Or.inr ⟨⟨hzV, hzS⟩, h⟩
  unfold degIn; rw [← hunion, card_union_of_disjoint hdisj]

lemma degIn_split_union (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {A B : Finset (Fin N)} (hdisj : Disjoint A B) (u : Fin N) :
    degIn G (A ∪ B) u = degIn G A u + degIn G B u := by
  have hd : Disjoint (nbrsIn G A u) (nbrsIn G B u) :=
    Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp hdisj ((mem_nbrsIn G).mp h1).1 ((mem_nbrsIn G).mp h2).1
  have hu : nbrsIn G A u ∪ nbrsIn G B u = nbrsIn G (A ∪ B) u := by
    ext z; simp only [mem_union, mem_nbrsIn]; tauto
  unfold degIn; rw [← hu, card_union_of_disjoint hd]

lemma mem_componentsOf_foldr (ls : List (Finset (Fin N))) (x : Fin N) :
    x ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ C ∈ ls, x ∈ C := by
  induction ls with
  | nil => simp
  | cons C tl ih => simp [ih]

lemma comp_eq_of_closed_conn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {D C Q : Finset (Fin N)} {x0 : Fin N}
    (hCD : C ⊆ D) (hQD : Q ⊆ D)
    (hCcl : ∀ x ∈ C, ∀ y ∈ D, G.Adj x y → y ∈ C)
    (hQcl : ∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q)
    (hCconn : ∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y)
    (hQconn : ∀ x ∈ Q, ∀ y ∈ Q, ReachIn G Q x y)
    (hxC : x0 ∈ C) (hxQ : x0 ∈ Q) : C = Q := by
  ext z; constructor
  · intro hzC
    have hstay : ∀ {u w}, ReachIn G C u w → u ∈ Q → w ∈ Q := by
      intro u w hr; induction hr with
      | refl => exact id
      | step _ hw hadj ih => intro hu; exact hQcl _ (ih hu) _ (hCD hw) hadj
    exact hstay (hCconn x0 hxC z hzC) hxQ
  · intro hzQ
    have hstay : ∀ {u w}, ReachIn G Q u w → u ∈ C → w ∈ C := by
      intro u w hr; induction hr with
      | refl => exact id
      | step _ hw hadj ih => intro hu; exact hCcl _ (ih hu) _ (hQD hw) hadj
    exact hstay (hQconn x0 hxQ z hzQ) hxC

lemma mem_componentsOf_of_closed_conn' (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {D Q : Finset (Fin N)} (hQD : Q ⊆ D) (hQne : Q.Nonempty)
    (hQcl : ∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q)
    (hQconn : ∀ x ∈ Q, ∀ y ∈ Q, ReachIn G Q x y) :
    Q ∈ componentsOf G D := by
  obtain ⟨hprops, _, hcov⟩ := componentsOf_spec G D
  obtain ⟨x0, hx0⟩ := hQne
  obtain ⟨C, hCm, hx0C⟩ := (mem_componentsOf_foldr _ x0).mp (hcov.symm ▸ hQD hx0)
  obtain ⟨hCD, _, hCcl, hCconn⟩ := hprops C hCm
  have hEq := comp_eq_of_closed_conn G hCD hQD hCcl hQcl hCconn hQconn hx0C hx0
  exact hEq ▸ hCm

/-! ### Part 1: `b = 3` Cleaning & `a = 1` Repair at Four Colors (`Θ ≤ 8, Δ ≤ 5, K_4`-free) -/

/-- Large payers in `D = V \ S`: vertices of total degree `5` in `G[V]`. -/
def largePayersA1 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S : Finset (Fin N)) : Finset (Fin N) :=
  (V \ S).filter (fun u => degIn G V u = 5)

/-- Cleaning potential `2(N - #large) + #K_{3,3}` for `(r, a, b) = (4, 1, 3)`. -/
def cleanPotA1 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S : Finset (Fin N)) : ℕ :=
  2 * (V.card - (largePayersA1 G V S).card) + (k33Comps G (V \ S)).length

lemma cleanState_ore6 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} {s : ℕ}
    (hOre : HasOreOn G V 8) (hSt : CleanState G V s S) :
    HasOreOn G (V \ S) 6 := by
  intro u hu v hv huv
  have h1 := degIn_split_sdiff G hSt.1 u
  have h2 := degIn_split_sdiff G hSt.1 v
  have hs1 := hSt.2.2.2 u hu
  have hs2 := hSt.2.2.2 v hv
  have ho := hOre u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 huv
  omega

lemma cleanState_degD_le4 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} {s : ℕ}
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5) (hSt : CleanState G V s S) :
    ∀ u ∈ V \ S, degIn G (V \ S) u ≤ 4 := fun u hu => by
  have h1 := degIn_split_sdiff G hSt.1 u
  have hs := hSt.2.2.2 u hu
  have hd := hDeg5 u (mem_sdiff.mp hu).1
  omega

/-- Under `Θ ≤ 8, Δ ≤ 5` and `CleanState G V s S`, EVERY odd-shore biclique `Q ⊆ D` for `r = 3`
is a 3-regular `K_{3,3}` component whose vertices ALL have `deg_V = 4`, `deg_D = 3`,
`deg_S = 1`, and no outside neighbors in `D`. -/
lemma k33_of_oddBiclique_fourOre (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S Q : Finset (Fin N)} {s : ℕ}
    (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt : CleanState G V s S) (hQD : Q ⊆ V \ S)
    (hbi : BicliqueTransfer.IsOddShoreBicliqueOn G 3 Q) :
    IsK33 G Q ∧
    (∀ x ∈ Q, degIn G V x = 4 ∧ degIn G (V \ S) x = 3 ∧ degIn G S x = 1) ∧
    (∀ x ∈ Q, ∀ y ∈ V \ S, G.Adj x y → y ∈ Q) ∧
    (∃ A B : Finset (Fin N), A ∪ B = Q ∧ Disjoint A B ∧ A.card = 3 ∧ B.card = 3 ∧
      IsIndep G A ∧ IsIndep G B ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) := by
  obtain ⟨A, B, hQeq, hdisj, hOdd, hA1, hA6, hABsum, hjoin⟩ := hbi
  have hAB : A ∪ B = Q := hQeq.symm
  have hDdeg4 := cleanState_degD_le4 G hDeg5 hSt
  have hB_le4 : B.card ≤ 4 := by
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
    exact (card_le_card fun b hb => (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ mem_union_right A hb), hjoin a ha b hb⟩).trans
      (hDdeg4 a (hQD (hAB ▸ mem_union_left B ha)))
  have hA_le4 : A.card ≤ 4 := by
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < B.card)
    exact (card_le_card fun a ha => (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ mem_union_left B ha), (hjoin a ha b hb).symm⟩).trans
      (hDdeg4 b (hQD (hAB ▸ mem_union_right A hb)))
  obtain ⟨k, hk⟩ := hOdd
  have hA3 : A.card = 3 := by omega
  have hB3 : B.card = 3 := by omega
  have hQcard : Q.card = 6 := by rw [hQeq, card_union_of_disjoint hdisj]; omega
  have hdegD_ge3 : ∀ x ∈ Q, 3 ≤ degIn G (V \ S) x := fun x hx => by
    rcases mem_union.mp (hAB.symm ▸ hx) with hxA | hxB
    · exact hB3 ▸ card_le_card fun b hb => (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ mem_union_right A hb), hjoin x hxA b hb⟩
    · exact hA3 ▸ card_le_card fun a ha => (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ mem_union_left B ha), (hjoin a ha x hxB).symm⟩
  have hdegV_ge4 : ∀ x ∈ Q, 4 ≤ degIn G V x := fun x hx => by
    have hsp := degIn_split_sdiff G hSt.1 x
    have h1 := hSt.2.2.2 x (hQD hx)
    have h3 := hdegD_ge3 x hx; omega
  have hdegV_eq4 : ∀ x ∈ Q, degIn G V x = 4 := fun x hx => by
    have hge := hdegV_ge4 x hx
    have hnbr : ∃ y ∈ Q, G.Adj x y := by
      rcases mem_union.mp (hAB.symm ▸ hx) with hxA | hxB
      · obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < B.card)
        exact ⟨b, hAB ▸ mem_union_right A hb, hjoin x hxA b hb⟩
      · obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
        exact ⟨a, hAB ▸ mem_union_left B ha, (hjoin a ha x hxB).symm⟩
    obtain ⟨y, hyQ, hxy⟩ := hnbr
    have ho := hOre x (mem_sdiff.mp (hQD hx)).1 y (mem_sdiff.mp (hQD hyQ)).1 hxy
    have hy4 := hdegV_ge4 y hyQ; omega
  have hdegExact : ∀ x ∈ Q, degIn G V x = 4 ∧ degIn G (V \ S) x = 3 ∧ degIn G S x = 1 := fun x hx => by
    have h4 := hdegV_eq4 x hx; have hsp := degIn_split_sdiff G hSt.1 x
    have h3 := hdegD_ge3 x hx; have h1 := hSt.2.2.2 x (hQD hx); omega
  have hnbrA : ∀ a ∈ A, nbrsIn G (V \ S) a = B := fun a ha =>
    (eq_of_subset_of_card_le (fun b hb => (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ mem_union_right A hb), hjoin a ha b hb⟩)
      (by have := (hdegExact a (hAB ▸ mem_union_left B ha)).2.1; unfold degIn at this; omega)).symm
  have hnbrB : ∀ b ∈ B, nbrsIn G (V \ S) b = A := fun b hb =>
    (eq_of_subset_of_card_le (fun a ha => (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ mem_union_left B ha), (hjoin a ha b hb).symm⟩)
      (by have := (hdegExact b (hAB ▸ mem_union_right A hb)).2.1; unfold degIn at this; omega)).symm
  have hAi : IsIndep G A := fun a1 ha1 a2 ha2 hadj =>
    Finset.disjoint_left.mp hdisj ha2 (hnbrA a1 ha1 ▸ (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ mem_union_left B ha2), hadj⟩)
  have hBi : IsIndep G B := fun b1 hb1 b2 hb2 hadj =>
    Finset.disjoint_right.mp hdisj hb2 (hnbrB b1 hb1 ▸ (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ mem_union_right A hb2), hadj⟩)
  have hcl : ∀ x ∈ Q, ∀ y ∈ V \ S, G.Adj x y → y ∈ Q := fun x hx y hy hxy => by
    rcases mem_union.mp (hAB.symm ▸ hx) with hxA | hxB
    · exact hAB ▸ mem_union_right A (hnbrA x hxA ▸ (mem_nbrsIn G).mpr ⟨hy, hxy⟩)
    · exact hAB ▸ mem_union_left B (hnbrB x hxB ▸ (mem_nbrsIn G).mpr ⟨hy, hxy⟩)
  have hdegQ : ∀ x ∈ Q, degIn G Q x = 3 := fun x hx => by
    have heq : nbrsIn G Q x = nbrsIn G (V \ S) x := by
      ext y; simp only [mem_nbrsIn]
      exact ⟨fun ⟨hyQ, hxy⟩ => ⟨hQD hyQ, hxy⟩, fun ⟨hyD, hxy⟩ => ⟨hcl x hx y hyD hxy, hxy⟩⟩
    unfold degIn; rw [heq]; exact (hdegExact x hx).2.1
  exact ⟨⟨⟨A, B, hQeq, hdisj, ⟨1, by omega⟩, hA1, hA6, hABsum, hjoin⟩, hQcard, hdegQ⟩,
    hdegExact, hcl, ⟨A, B, hAB, hdisj, hA3, hB3, hAi, hBi, hjoin⟩⟩

lemma k33Comps_spec_fourOre (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} {s : ℕ}
    (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt : CleanState G V s S) :
    let D := V \ S
    (∀ Q ∈ k33Comps G D, Q ∈ componentsOf G D ∧ Q ⊆ D ∧ IsK33 G Q ∧
      (∀ x ∈ Q, degIn G V x = 4 ∧ degIn G D x = 3 ∧ degIn G S x = 1) ∧
      ∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q) ∧
    (∀ Q : Finset (Fin N), Q ⊆ D → BicliqueTransfer.IsOddShoreBicliqueOn G 3 Q →
      Q ∈ k33Comps G D) ∧
    (k33Comps G D).Pairwise Disjoint ∧
    (k33Comps G D).Nodup := by
  set D := V \ S
  have hOre6 := cleanState_ore6 G hOre hSt
  obtain ⟨hprops, hpw, _⟩ := componentsOf_spec G D
  refine ⟨?_, ?_, hpw.filter _, ?_⟩
  · intro Q hQ
    have ⟨hQm, hQb⟩ := List.mem_filter.mp hQ
    obtain ⟨hQD, hQne, hQcl, hQconn⟩ := hprops Q hQm
    have hsp := BicliqueTransfer.classifyComp_spec G (by decide : 3 ≤ 3) hOre6 hQD hQne hQcl hQconn
    unfold isK33Comp at hQb
    cases hc : BicliqueTransfer.classifyComp G 3 Q with
    | clique => rw [hc] at hQb; cases hQb
    | ordinary => rw [hc] at hQb; cases hQb
    | oddBiclique A B =>
      have hk := k33_of_oddBiclique_fourOre G hOre hDeg5 hSt hQD (hsp.2.2.1.mp ⟨A, B, hc⟩)
      exact ⟨hQm, hQD, hk.1, hk.2.1, hQcl⟩
  · intro Q hQD hbi
    obtain ⟨hK, _, hQcl, A, B, hAB, _, hA3, hB3, _, _, hjoin⟩ :=
      k33_of_oddBiclique_fourOre G hOre hDeg5 hSt hQD hbi
    have hQconn : ∀ x ∈ Q, ∀ y ∈ Q, ReachIn G Q x y := fun x hx y hy => by
      obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A.card)
      obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B.card)
      have ha0Q : a0 ∈ Q := hAB ▸ mem_union_left B ha0
      have hb0Q : b0 ∈ Q := hAB ▸ mem_union_right A hb0
      have hto : ∀ z ∈ Q, ReachIn G Q a0 z := fun z hz => by
        rcases mem_union.mp (hAB.symm ▸ hz) with hzA | hzB
        · exact ReachIn.step (ReachIn.step (ReachIn.refl ha0Q) hb0Q (hjoin a0 ha0 b0 hb0)) hz (hjoin z hzA b0 hb0).symm
        · exact ReachIn.step (ReachIn.refl ha0Q) hz (hjoin a0 ha0 z hzB)
      exact reachIn_trans (reachIn_symm (hto x hx)) (hto y hy)
    have hQne : Q.Nonempty := card_pos.mp (by rw [hK.2.1]; decide : 0 < Q.card)
    have hQm : Q ∈ componentsOf G D := mem_componentsOf_of_closed_conn' G hQD hQne hQcl hQconn
    have hsp := BicliqueTransfer.classifyComp_spec G (by decide : 3 ≤ 3) hOre6 hQD hQne hQcl hQconn
    obtain ⟨A', B', hc⟩ := hsp.2.2.1.mpr hbi
    exact List.mem_filter.mpr ⟨hQm, by unfold isK33Comp; rw [hc]⟩
  · have hne_all : ∀ Q ∈ k33Comps G D, Q.Nonempty := fun Q hQ => (hprops Q (List.mem_filter.mp hQ).1).2.1
    have hpw' : (k33Comps G D).Pairwise Disjoint := hpw.filter (isK33Comp G)
    revert hne_all hpw'
    induction (k33Comps G D) with
    | nil => intro _ _; exact List.nodup_nil
    | cons Q tl ih =>
      intro hne_all hpw'
      have ⟨h1, h2⟩ := List.pairwise_cons.mp hpw'
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih (fun X hX => hne_all X (List.mem_cons_of_mem Q hX)) h2⟩
      obtain ⟨x, hx⟩ := hne_all Q List.mem_cons_self
      exact Finset.disjoint_left.mp (h1 Q hm) hx hx

lemma balance_fourOre_del_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} {s : ℕ} {v : Fin N}
    (hcard : V.card = 4 * s) (hOre : HasOreOn G V 8)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5) (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hSt : CleanState G V s S) (hvD : v ∈ V \ S)
    (hdel : k33Comps G (V \ S) = [] ∨ ∃ Q ∈ k33Comps G (V \ S), v ∈ Q) :
    ∃ f : Fin N → Fin 3,
      (BicliqueTransfer.solveDisconnectedThree G ((V \ S).erase v)).1 = some f ∧
      IsEqualOn G ((V \ S).erase v) 3 f := by
  set D := V \ S
  set D' := D.erase v
  have hOre6 : HasOreOn G D 6 := cleanState_ore6 G hOre hSt
  have hOre6' : HasOreOn G D' 6 := fun x hx y hy hxy => by
    have h1 : degIn G D' x ≤ degIn G D x := degIn_mono G (erase_subset v D) x
    have h2 : degIn G D' y ≤ degIn G D y := degIn_mono G (erase_subset v D) y
    have h3 := hOre6 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy; omega
  have hD'card : D'.card = 3 * s := by
    rw [card_erase_of_mem hvD, card_sdiff_of_subset hSt.1, hcard]
    have := hSt.2.1; omega
  have hK4' : ∀ Q ⊆ D', Q.card = 4 → ¬ IsCliqueIn G Q := fun Q hQ =>
    hK4 Q (Subset.trans hQ (Subset.trans (erase_subset _ _) sdiff_subset))
  have hks := k33Comps_spec_fourOre G hOre hDeg5 hSt
  have hnonRigid : (∀ B ⊆ D', ¬ BicliqueTransfer.IsOddShoreBicliqueOn G 3 B) ∨
      ∃ C0 ⊆ D', (∀ x ∈ C0, ∀ y ∈ D', G.Adj x y → y ∈ C0) ∧ C0.card % 3 ≠ 0 := by
    rcases hdel with hEmpty | ⟨Q, hQmem, hvQ⟩
    · left; intro B hBD' hbi
      have hm := hks.2.1 B (Subset.trans hBD' (erase_subset _ _)) hbi
      rw [hEmpty] at hm; cases hm
    · right
      obtain ⟨_, hQD, hK, _, hQcl⟩ := hks.1 Q hQmem
      refine ⟨Q.erase v, erase_subset_erase v hQD, fun x hx y hy hxy =>
        mem_erase.mpr ⟨(mem_erase.mp hy).1, hQcl x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 hxy⟩, ?_⟩
      rw [card_erase_of_mem hvQ, hK.2.1]; decide
  obtain ⟨c3, hsome, hc3_eqb⟩ :=
    BicliqueTransfer.solveDisconnectedThree_succeeds_of_nonDivComp G hOre6' hK4' hnonRigid
  exact ⟨c3, hsome, BicliqueTransfer.isEqualOn_of_isEquitableOn_dvd (by decide) (by rw [hD'card]; omega) hc3_eqb⟩

lemma balance_fourOre_del (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} {s : ℕ} {v : Fin N}
    (hcard : V.card = 4 * s) (hOre : HasOreOn G V 8)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5) (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hSt : CleanState G V s S) (hvD : v ∈ V \ S)
    (hdel : k33Comps G (V \ S) = [] ∨ ∃ Q ∈ k33Comps G (V \ S), v ∈ Q) :
    ∃ f : Fin N → Fin 3, IsEqualOn G ((V \ S).erase v) 3 f :=
  let ⟨f, _, hf⟩ := balance_fourOre_del_fn_spec G hcard hOre hDeg5 hK4 hSt hvD hdel
  ⟨f, hf⟩

/-- Computable `O(N)` three-case solo exit for `(r, a, b) = (4, 1, 3)` under `Θ ≤ 8, Δ ≤ 5`. -/
def soloExitFourA1_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S : Finset (Fin N)) (iS : Fin 4) (v w c : Fin N) (f : Fin N → Fin 3) : Fin N → Fin 4 :=
  if degIn G V c ≤ 4 then
    (soloExit G V S iS v w c f).getD (fun _ => 0)
  else
    let D' := (V \ S).erase v
    let otherCols : Fin 3 → Fin 4 := fun j => if j.1 < iS.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
    let S' := insert v (S.erase c)
    let cBase : Fin N → Fin 4 := fun u => if u ∈ S' then iS else otherCols (f u)
    match (List.finRange 3).find? (fun j => decide (∀ u ∈ colorClassOn D' f j, ¬ G.Adj c u)) with
    | some j => Function.update cBase c (otherCols j)
    | none =>
      if (nbrsIn G (colorClassOn D' f (f w)) c).card = 1 then
        Function.update (Function.update cBase c (otherCols (f w))) w iS
      else
        match (List.finRange 3).find? (fun j => decide (j ≠ f w ∧ (nbrsIn G (colorClassOn D' f j) c).card = 1)) with
        | some j =>
          match (List.finRange N).find? (fun u => decide (u ∈ nbrsIn G (colorClassOn D' f j) c)) with
          | some u =>
            if ∀ x ∈ S', ¬ G.Adj u x then
              Function.update (Function.update cBase c (otherCols j)) u iS
            else
              match (List.finRange 3).find? (fun j' => decide (j' ≠ j ∧ ∀ x ∈ colorClassOn D' f j', ¬ G.Adj u x)) with
              | some j' => Function.update (Function.update cBase c (otherCols j)) u (otherCols j')
              | none => cBase
          | none => cBase
        | none => cBase

/-- **Three-case solo exit specification for `soloExitFourA1_fn` (`(4, 1, 3)` under `Θ ≤ 8, Δ ≤ 5`)**. -/
theorem soloExitFourA1_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} {s : ℕ} {iS : Fin 4} {v w c : Fin N} {f : Fin N → Fin 3}
    (hs : 1 ≤ s) (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt : CleanState G V s S)
    (hvD : v ∈ V \ S) (hwD : w ∈ V \ S) (hvw : v ≠ w) (hna : ¬ G.Adj v w)
    (hvsol : IsSoloAt G S v c) (hwsol : IsSoloAt G S w c)
    (hsize : ((V \ S).erase v).card = 3 * s) (hf_equal : IsEqualOn G ((V \ S).erase v) 3 f) :
    let g := soloExitFourA1_fn G V S iS v w c f
    IsEqualOn G V 4 g ∨
    ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 2 ≤ (accessibleClasses G V 4 g iS).card := by
  unfold soloExitFourA1_fn
  by_cases hdeg4 : degIn G V c ≤ 4
  · rw [ite_eq_left hdeg4]
    obtain ⟨d, hsome, hd⟩ := soloExit_spec G (m := 3) (by decide) hs hSt hvD hwD hvw hna
      hvsol hwsol hdeg4 hsize hf_equal
    rw [hsome]; exact hd.imp_right fun ⟨iL, ⟨hp, hne, h1, h2, h3⟩, ha⟩ => ⟨iL, ⟨hp, hne, h1, h2, h3⟩, ha⟩
  rw [ite_eq_right hdeg4]
  dsimp only
  have hcdeg5 : degIn G V c = 5 := by have := hDeg5 c (hSt.1 hvsol.1); omega
  set D := V \ S
  set D' := D.erase v
  have hf_card : ∀ j : Fin 3, (colorClassOn D' f j).card = s := equalOn_class_card (by decide) hsize hf_equal
  let otherCols : Fin 3 → Fin 4 := fun j => if j.1 < iS.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
  have hoth_ne : ∀ j : Fin 3, otherCols j ≠ iS := fun j heq => by
    have h := congrArg Fin.val heq; simp only [otherCols] at h; split_ifs at h <;> dsimp at h <;> omega
  have hoth_inj : Function.Injective otherCols := fun a b heq => by
    have h := congrArg Fin.val heq; simp only [otherCols] at h; apply Fin.ext; split_ifs at h <;> dsimp at h <;> omega
  have hoth_surj : ∀ col : Fin 4, col ≠ iS → ∃ j : Fin 3, otherCols j = col := fun col hne => by
    have hv : col.val ≠ iS.val := fun h => hne (Fin.ext h)
    by_cases hlt : col.val < iS.val
    · exact ⟨⟨col.val, by omega⟩, Fin.ext (by simp [otherCols, hlt])⟩
    · refine ⟨⟨col.val - 1, by omega⟩, Fin.ext ?_⟩
      simp only [otherCols, show ¬ (col.val - 1 < iS.val) by omega, ↓reduceIte]; omega
  set S' := insert v (S.erase c)
  have hcS : c ∈ S := hvsol.1
  have hvNotS : v ∉ S := (mem_sdiff.mp hvD).2
  have hwD' : w ∈ D' := mem_erase.mpr ⟨hvw.symm, hwD⟩
  have hcNotS' : c ∉ S' := fun hm => by
    rcases mem_insert.mp hm with rfl | h'
    · exact hvNotS hcS
    · exact (mem_erase.mp h').1 rfl
  have hcNotD' : c ∉ D' := fun hm => (mem_sdiff.mp (mem_erase.mp hm).2).2 hcS
  have hS'_sub : S' ⊆ V := insert_subset_iff.mpr ⟨(mem_sdiff.mp hvD).1, Subset.trans (erase_subset _ _) hSt.1⟩
  have hS'_card : S'.card + 1 = s := by
    have hvOut : v ∉ S.erase c := fun h => hvNotS (mem_erase.mp h).2
    rw [card_insert_of_notMem hvOut, card_erase_of_mem hcS, Nat.sub_add_cancel (card_pos.mpr ⟨c, hcS⟩)]
    exact hSt.2.1
  have hS'_ind : IsIndep G S' := fun x hx y hy hxy => by
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact G.loopless.irrefl _ hxy
    · exact (mem_erase.mp hy').1 (isSoloAt_unique G hvsol (mem_erase.mp hy').2 hxy)
    · exact (mem_erase.mp hx').1 (isSoloAt_unique G hvsol (mem_erase.mp hx').2 hxy.symm)
    · exact hSt.2.2.1 x (mem_erase.mp hx').2 y (mem_erase.mp hy').2 hxy
  have hdisj_S'D' : Disjoint S' D' := Finset.disjoint_left.mpr fun u huS' huD' => by
    have ⟨huv, huD⟩ := mem_erase.mp huD'
    rcases mem_insert.mp huS' with rfl | h'
    · exact huv rfl
    · exact (mem_sdiff.mp huD).2 (mem_erase.mp h').2
  have hpartV : ∀ u ∈ V, u = c ∨ u ∈ S' ∨ u ∈ D' := fun u huV => by
    by_cases huc : u = c
    · exact Or.inl huc
    · by_cases huS : u ∈ S
      · exact Or.inr (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨huc, huS⟩)))
      · by_cases huv : u = v
        · exact Or.inr (Or.inl (huv ▸ mem_insert_self v _))
        · exact Or.inr (Or.inr (mem_erase.mpr ⟨huv, mem_sdiff.mpr ⟨huV, huS⟩⟩))
  have hw_no_S' : ∀ u ∈ S', ¬ G.Adj w u := fun u huS' hwu => by
    rcases mem_insert.mp huS' with rfl | h'
    · exact hna hwu.symm
    · exact (mem_erase.mp h').1 (isSoloAt_unique G hwsol (mem_erase.mp h').2 hwu)
  have hD'V : D' ⊆ V := fun _ hu => (mem_sdiff.mp (mem_erase.mp hu).2).1
  set cBase : Fin N → Fin 4 := fun u => if u ∈ S' then iS else otherCols (f u)
  have hc_degD' : degIn G D' c ≤ 4 := by
    have hvN : v ∈ nbrsIn G V c := (mem_nbrsIn G).mpr ⟨(mem_sdiff.mp hvD).1, hvsol.2.1.symm⟩
    have hsub : nbrsIn G D' c ⊆ (nbrsIn G V c).erase v := fun u hu => by
      obtain ⟨huD', hcu⟩ := (mem_nbrsIn G).mp hu
      exact mem_erase.mpr ⟨(mem_erase.mp huD').1, (mem_nbrsIn G).mpr ⟨hD'V huD', hcu⟩⟩
    have := card_le_card hsub; rw [card_erase_of_mem hvN] at this; unfold degIn at hcdeg5 ⊢; omega
  have hsum_c : ∑ j : Fin 3, (nbrsIn G (colorClassOn D' f j) c).card = degIn G D' c := by
    have hbi : Finset.univ.biUnion (fun j : Fin 3 => nbrsIn G (colorClassOn D' f j) c) = nbrsIn G D' c := by
      ext u; simp only [mem_biUnion, mem_univ, true_and, mem_nbrsIn, colorClassOn, mem_filter]
      exact ⟨fun ⟨_, ⟨hu, _⟩, h⟩ => ⟨hu, h⟩, fun ⟨hu, h⟩ => ⟨f u, ⟨hu, rfl⟩, h⟩⟩
    unfold degIn; rw [← hbi, card_biUnion]
    intro j1 _ j2 _ hne
    exact Finset.disjoint_left.mpr fun u h1 h2 =>
      hne (((mem_filter.mp ((mem_nbrsIn G).mp h1).1).2).symm.trans (mem_filter.mp ((mem_nbrsIn G).mp h2).1).2)
  cases hMissFind : (List.finRange 3).find? (fun j => decide (∀ u ∈ colorClassOn D' f j, ¬ G.Adj c u)) with
  | some j =>
    dsimp only
    have hj : ∀ u ∈ colorClassOn D' f j, ¬ G.Adj c u := by
      have := List.find?_some hMissFind; simpa using this
    let g := Function.update cBase c (otherCols j)
    change IsEqualOn G V 4 g ∨ ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 2 ≤ (accessibleClasses G V 4 g iS).card
    have hclS : colorClassOn V g iS = S' := by
      ext u; simp only [colorClassOn, mem_filter, g, Function.update, cBase]
      by_cases huc : u = c
      · subst u; simp [hoth_ne j, hcNotS']
      · simp only [huc, ↓reduceDIte]
        by_cases huS : u ∈ S'
        · simp [huS, hS'_sub huS]
        · simp [huS, hoth_ne (f u)]
    have hclJ : colorClassOn V g (otherCols j) = insert c (colorClassOn D' f j) := by
      ext u; simp only [colorClassOn, mem_filter, mem_insert, g, Function.update, cBase]
      by_cases huc : u = c
      · subst u; simp [hSt.1 hcS]
      · simp only [huc, ↓reduceDIte, false_or]
        by_cases huS : u ∈ S'
        · simp [huS, (hoth_ne j).symm, Finset.disjoint_left.mp hdisj_S'D' huS]
        · simp only [huS, ↓reduceIte]; constructor
          · rintro ⟨huV, heq⟩
            have huD' : u ∈ D' := by rcases hpartV u huV with rfl | h | h; exact (huc rfl).elim; exact (huS h).elim; exact h
            exact ⟨huD', hoth_inj heq⟩
          · rintro ⟨huD', hfu⟩; exact ⟨hD'V huD', by rw [hfu]⟩
    have hclO : ∀ k : Fin 3, k ≠ j → colorClassOn V g (otherCols k) = colorClassOn D' f k := fun k hkj => by
      ext u; simp only [colorClassOn, mem_filter, g, Function.update, cBase]
      by_cases huc : u = c
      · subst u; simp [show otherCols j ≠ otherCols k from fun h => hkj (hoth_inj h).symm, hcNotD']
      · simp only [huc, ↓reduceDIte]
        by_cases huS : u ∈ S'
        · simp [huS, (hoth_ne k).symm, Finset.disjoint_left.mp hdisj_S'D' huS]
        · simp only [huS, ↓reduceIte]; constructor
          · rintro ⟨huV, heq⟩
            have huD' : u ∈ D' := by rcases hpartV u huV with rfl | h | h; exact (huc rfl).elim; exact (huS h).elim; exact h
            exact ⟨huD', hoth_inj heq⟩
          · rintro ⟨huD', hfu⟩; exact ⟨hD'V huD', by rw [hfu]⟩
    have hprop : IsProperOn G V 4 g := proper_of_indep_classes' G V g fun col => by
      by_cases h : col = iS
      · rw [h, hclS]; exact hS'_ind
      · obtain ⟨k, rfl⟩ := hoth_surj col h
        by_cases hkj : k = j
        · subst hkj; rw [hclJ]
          intro x hx y hy hxy
          rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
          · exact G.loopless.irrefl _ hxy
          · exact hj y hy' hxy
          · exact hj x hx' hxy.symm
          · exact hf_equal.1 x (mem_filter.mp hx').1 y (mem_filter.mp hy').1 hxy
              ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm)
        · rw [hclO k hkj]; intro x hx y hy hxy
          exact hf_equal.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
            ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    refine Or.inr ⟨otherCols j, ⟨hprop, (hoth_ne j).symm, ?_, ?_, ?_⟩, ?_⟩
    · rw [hclS]; exact hS'_card
    · have hcNotCl : c ∉ colorClassOn D' f j := fun hm => hcNotD' (mem_filter.mp hm).1
      rw [hclJ, card_insert_of_notMem hcNotCl, hf_card j]
    · intro col h1 h2
      obtain ⟨k, rfl⟩ := hoth_surj col h1
      rw [hclO k (fun h => h2 (congrArg otherCols h)), hf_card k]
    · have hacc := accessibleClasses_spec G V 4 g iS
      have hfwAcc : otherCols (f w) ∈ accessibleClasses G V 4 g iS := by
        by_contra hnot
        have hgw : g w = otherCols (f w) := by
          have hwc : w ≠ c := fun e => hcNotD' (e ▸ hwD')
          simp [g, hwc, cBase, Finset.disjoint_right.mp hdisj_S'D' hwD']
        obtain ⟨u, huS, hwu⟩ := hacc.2.1 (otherCols (f w)) hnot iS hacc.1 w (mem_filter.mpr ⟨hD'V hwD', hgw⟩)
        exact hw_no_S' u (hclS ▸ huS) hwu
      have hsub : ({iS, otherCols (f w)} : Finset (Fin 4)) ⊆ accessibleClasses G V 4 g iS := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact hacc.1
        · exact (mem_singleton.mp hx') ▸ hfwAcc
      calc 2 = ({iS, otherCols (f w)} : Finset (Fin 4)).card := by rw [card_pair (hoth_ne (f w)).symm]
        _ ≤ _ := card_le_card hsub
  | none =>
  dsimp only
  have hMiss : ∀ j : Fin 3, ∃ u ∈ colorClassOn D' f j, G.Adj c u := fun j => by
    have hb := List.find?_eq_none.mp hMissFind j (List.mem_finRange j)
    simp only [decide_eq_true_eq] at hb
    push Not at hb; exact hb
  have hge1 : ∀ j : Fin 3, 1 ≤ (nbrsIn G (colorClassOn D' f j) c).card := fun j => by
    obtain ⟨u, hu, hcu⟩ := hMiss j; exact card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨hu, hcu⟩⟩
  by_cases hwUniq : (nbrsIn G (colorClassOn D' f (f w)) c).card = 1
  · rw [ite_eq_left hwUniq]
    let g := Function.update (Function.update cBase c (otherCols (f w))) w iS
    change IsEqualOn G V 4 g ∨ ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 2 ≤ (accessibleClasses G V 4 g iS).card
    have hwc : w ≠ c := fun e => hcNotD' (e ▸ hwD')
    have hclS : colorClassOn V g iS = insert w S' := by
      ext u; simp only [colorClassOn, mem_filter, mem_insert, g, Function.update, cBase]
      by_cases huw : u = w
      · subst u; simp [hD'V hwD']
      · simp only [huw, ↓reduceDIte, false_or]
        by_cases huc : u = c
        · subst u; simp [hoth_ne (f w), hcNotS']
        · simp only [huc, ↓reduceDIte]
          by_cases huS : u ∈ S'
          · simp [huS, hS'_sub huS]
          · simp [huS, hoth_ne (f u)]
    have hclW : colorClassOn V g (otherCols (f w)) = insert c ((colorClassOn D' f (f w)).erase w) := by
      ext u; simp only [colorClassOn, mem_filter, mem_insert, mem_erase, g, Function.update, cBase]
      by_cases huw : u = w
      · subst u; simp [(hoth_ne (f w)).symm, hwc]
      · simp only [huw, ↓reduceDIte]
        by_cases huc : u = c
        · subst u; simp [hSt.1 hcS]
        · simp only [huc, ↓reduceDIte, false_or]
          by_cases huS : u ∈ S'
          · simp [huS, (hoth_ne (f w)).symm, Finset.disjoint_left.mp hdisj_S'D' huS]
          · simp only [huS, ↓reduceIte]; constructor
            · rintro ⟨huV, heq⟩
              have huD' : u ∈ D' := by rcases hpartV u huV with rfl | h | h; exact (huc rfl).elim; exact (huS h).elim; exact h
              exact ⟨huw, huD', hoth_inj heq⟩
            · rintro ⟨_, huD', hfu⟩; exact ⟨hD'V huD', by rw [hfu]⟩
    have hclO : ∀ k : Fin 3, k ≠ f w → colorClassOn V g (otherCols k) = colorClassOn D' f k := fun k hkw => by
      ext u; simp only [colorClassOn, mem_filter, g, Function.update, cBase]
      by_cases huw : u = w
      · subst u; simp [(hoth_ne k).symm, hkw.symm]
      · simp only [huw, ↓reduceDIte]
        by_cases huc : u = c
        · subst u; simp [show otherCols (f w) ≠ otherCols k from fun h => hkw (hoth_inj h).symm, hcNotD']
        · simp only [huc, ↓reduceDIte]
          by_cases huS : u ∈ S'
          · simp [huS, (hoth_ne k).symm, Finset.disjoint_left.mp hdisj_S'D' huS]
          · simp only [huS, ↓reduceIte]; constructor
            · rintro ⟨huV, heq⟩
              have huD' : u ∈ D' := by rcases hpartV u huV with rfl | h | h; exact (huc rfl).elim; exact (huS h).elim; exact h
              exact ⟨huD', hoth_inj heq⟩
            · rintro ⟨huD', hfu⟩; exact ⟨hD'V huD', by rw [hfu]⟩
    have hcw_only : ∀ u ∈ (colorClassOn D' f (f w)).erase w, ¬ G.Adj c u := fun u hu hcu => by
      have hwM : w ∈ nbrsIn G (colorClassOn D' f (f w)) c :=
        (mem_nbrsIn G).mpr ⟨mem_filter.mpr ⟨hwD', rfl⟩, hwsol.2.1.symm⟩
      have huM : u ∈ nbrsIn G (colorClassOn D' f (f w)) c :=
        (mem_nbrsIn G).mpr ⟨(mem_erase.mp hu).2, hcu⟩
      exact (mem_erase.mp hu).1 (card_le_one.mp (le_of_eq hwUniq) u huM w hwM)
    have hprop : IsProperOn G V 4 g := proper_of_indep_classes' G V g fun col => by
      by_cases h : col = iS
      · rw [h, hclS]; intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact G.loopless.irrefl _ hxy
        · exact hw_no_S' y hy' hxy
        · exact hw_no_S' x hx' hxy.symm
        · exact hS'_ind x hx' y hy' hxy
      · obtain ⟨k, rfl⟩ := hoth_surj col h
        by_cases hkw : k = f w
        · subst hkw; rw [hclW]; intro x hx y hy hxy
          rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
          · exact G.loopless.irrefl _ hxy
          · exact hcw_only y hy' hxy
          · exact hcw_only x hx' hxy.symm
          · exact hf_equal.1 x (mem_filter.mp (mem_erase.mp hx').2).1 y (mem_filter.mp (mem_erase.mp hy').2).1 hxy
              ((mem_filter.mp (mem_erase.mp hx').2).2.trans (mem_filter.mp (mem_erase.mp hy').2).2.symm)
        · rw [hclO k hkw]; intro x hx y hy hxy
          exact hf_equal.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
            ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have hcards : ∀ col : Fin 4, (colorClassOn V g col).card = s := fun col => by
      by_cases h : col = iS
      · rw [h, hclS, card_insert_of_notMem (Finset.disjoint_right.mp hdisj_S'D' hwD')]; exact hS'_card
      · obtain ⟨k, rfl⟩ := hoth_surj col h
        by_cases hkw : k = f w
        · subst hkw
          have hcNotCl : c ∉ (colorClassOn D' f (f w)).erase w := fun hm => hcNotD' (mem_filter.mp (mem_of_mem_erase hm)).1
          have hwMem : w ∈ colorClassOn D' f (f w) := mem_filter.mpr ⟨hwD', rfl⟩
          rw [hclW, card_insert_of_notMem hcNotCl, card_erase_of_mem hwMem, hf_card (f w), Nat.sub_add_cancel hs]
        · rw [hclO k hkw, hf_card k]
    exact Or.inl ⟨hprop, fun i j => by rw [hcards i, hcards j]⟩
  rw [ite_eq_right hwUniq]
  have hfwGe2 : 2 ≤ (nbrsIn G (colorClassOn D' f (f w)) c).card := by have := hge1 (f w); omega
  have hexJ : ∃ j : Fin 3, j ≠ f w ∧ (nbrsIn G (colorClassOn D' f j) c).card = 1 := by
    by_contra hall; push Not at hall
    have hge2 : ∀ j : Fin 3, 2 ≤ (nbrsIn G (colorClassOn D' f j) c).card := fun j => by
      by_cases h : j = f w
      · exact h ▸ hfwGe2
      · have := hge1 j; have := hall j h; omega
    have hsum6 : 6 ≤ ∑ j : Fin 3, (nbrsIn G (colorClassOn D' f j) c).card := by
      calc 6 = ∑ _j : Fin 3, 2 := by decide
        _ ≤ _ := sum_le_sum fun j _ => hge2 j
    omega
  cases hJfind : (List.finRange 3).find? (fun j => decide (j ≠ f w ∧ (nbrsIn G (colorClassOn D' f j) c).card = 1)) with
  | none =>
    exfalso
    obtain ⟨j0, hj0⟩ := hexJ
    have hb := List.find?_eq_none.mp hJfind j0 (List.mem_finRange j0)
    simp [hj0] at hb
  | some j =>
  dsimp only
  have ⟨hjNe, hjCard1⟩ : j ≠ f w ∧ (nbrsIn G (colorClassOn D' f j) c).card = 1 := by
    have := List.find?_some hJfind; simpa using this
  cases hUfind : (List.finRange N).find? (fun u => decide (u ∈ nbrsIn G (colorClassOn D' f j) c)) with
  | none =>
    exfalso
    obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < (nbrsIn G (colorClassOn D' f j) c).card)
    have hb := List.find?_eq_none.mp hUfind u0 (List.mem_finRange u0)
    simp [hu0] at hb
  | some u =>
  dsimp only
  have huInNbr : u ∈ nbrsIn G (colorClassOn D' f j) c := by
    have := List.find?_some hUfind; simpa using this
  have huNbr : nbrsIn G (colorClassOn D' f j) c = {u} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr huInNbr) (by rw [card_singleton, hjCard1])).symm
  have ⟨huCl, hcu⟩ := (mem_nbrsIn G).mp huInNbr
  have ⟨huD', hfu⟩ := mem_filter.mp huCl
  have huc : u ≠ c := fun e => hcNotD' (e ▸ huD')
  have huw : u ≠ w := fun e => hjNe (hfu.symm.trans (congrArg f e))
  have hcu_only : ∀ x ∈ (colorClassOn D' f j).erase u, ¬ G.Adj c x := fun x hx hcx => by
    have hm : x ∈ nbrsIn G (colorClassOn D' f j) c := (mem_nbrsIn G).mpr ⟨(mem_erase.mp hx).2, hcx⟩
    rw [huNbr] at hm; exact (mem_erase.mp hx).1 (mem_singleton.mp hm)
  by_cases huNoS' : ∀ x ∈ S', ¬ G.Adj u x
  · rw [ite_eq_left huNoS']
    let g := Function.update (Function.update cBase c (otherCols j)) u iS
    change IsEqualOn G V 4 g ∨ ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 2 ≤ (accessibleClasses G V 4 g iS).card
    have hclS : colorClassOn V g iS = insert u S' := by
      ext x; simp only [colorClassOn, mem_filter, mem_insert, g, Function.update, cBase]
      by_cases hxu : x = u
      · subst x; simp [hD'V huD']
      · simp only [hxu, ↓reduceDIte, false_or]
        by_cases hxc : x = c
        · subst x; simp [hoth_ne j, hcNotS']
        · simp only [hxc, ↓reduceDIte]
          by_cases hxS : x ∈ S'
          · simp [hxS, hS'_sub hxS]
          · simp [hxS, hoth_ne (f x)]
    have hclJ : colorClassOn V g (otherCols j) = insert c ((colorClassOn D' f j).erase u) := by
      ext x; simp only [colorClassOn, mem_filter, mem_insert, mem_erase, g, Function.update, cBase]
      by_cases hxu : x = u
      · subst x; simp [(hoth_ne j).symm, huc]
      · simp only [hxu, ↓reduceDIte]
        by_cases hxc : x = c
        · subst x; simp [hSt.1 hcS]
        · simp only [hxc, ↓reduceDIte, false_or]
          by_cases hxS : x ∈ S'
          · simp [hxS, (hoth_ne j).symm, Finset.disjoint_left.mp hdisj_S'D' hxS]
          · simp only [hxS, ↓reduceIte]; constructor
            · rintro ⟨hxV, heq⟩
              have hxD' : x ∈ D' := by rcases hpartV x hxV with rfl | h | h; exact (hxc rfl).elim; exact (hxS h).elim; exact h
              exact ⟨hxu, hxD', hoth_inj heq⟩
            · rintro ⟨_, hxD', hfx⟩; exact ⟨hD'V hxD', by rw [hfx]⟩
    have hclO : ∀ k : Fin 3, k ≠ j → colorClassOn V g (otherCols k) = colorClassOn D' f k := fun k hkj => by
      ext x; simp only [colorClassOn, mem_filter, g, Function.update, cBase]
      by_cases hxu : x = u
      · subst x; simp [(hoth_ne k).symm, hfu, hkj.symm]
      · simp only [hxu, ↓reduceDIte]
        by_cases hxc : x = c
        · subst x; simp [show otherCols j ≠ otherCols k from fun h => hkj (hoth_inj h).symm, hcNotD']
        · simp only [hxc, ↓reduceDIte]
          by_cases hxS : x ∈ S'
          · simp [hxS, (hoth_ne k).symm, Finset.disjoint_left.mp hdisj_S'D' hxS]
          · simp only [hxS, ↓reduceIte]; constructor
            · rintro ⟨hxV, heq⟩
              have hxD' : x ∈ D' := by rcases hpartV x hxV with rfl | h | h; exact (hxc rfl).elim; exact (hxS h).elim; exact h
              exact ⟨hxD', hoth_inj heq⟩
            · rintro ⟨hxD', hfx⟩; exact ⟨hD'V hxD', by rw [hfx]⟩
    have hprop : IsProperOn G V 4 g := proper_of_indep_classes' G V g fun col => by
      by_cases h : col = iS
      · rw [h, hclS]; intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact G.loopless.irrefl _ hxy
        · exact huNoS' y hy' hxy
        · exact huNoS' x hx' hxy.symm
        · exact hS'_ind x hx' y hy' hxy
      · obtain ⟨k, rfl⟩ := hoth_surj col h
        by_cases hkj : k = j
        · subst hkj; rw [hclJ]; intro x hx y hy hxy
          rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
          · exact G.loopless.irrefl _ hxy
          · exact hcu_only y hy' hxy
          · exact hcu_only x hx' hxy.symm
          · exact hf_equal.1 x (mem_filter.mp (mem_erase.mp hx').2).1 y (mem_filter.mp (mem_erase.mp hy').2).1 hxy
              ((mem_filter.mp (mem_erase.mp hx').2).2.trans (mem_filter.mp (mem_erase.mp hy').2).2.symm)
        · rw [hclO k hkj]; intro x hx y hy hxy
          exact hf_equal.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
            ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have hcards : ∀ col : Fin 4, (colorClassOn V g col).card = s := fun col => by
      by_cases h : col = iS
      · rw [h, hclS, card_insert_of_notMem (Finset.disjoint_right.mp hdisj_S'D' huD')]; exact hS'_card
      · obtain ⟨k, rfl⟩ := hoth_surj col h
        by_cases hkj : k = j
        · subst hkj
          have hcNotCl : c ∉ (colorClassOn D' f k).erase u := fun hm => hcNotD' (mem_filter.mp (mem_of_mem_erase hm)).1
          rw [hclJ, card_insert_of_notMem hcNotCl,
            card_erase_of_mem huCl, hf_card k, Nat.sub_add_cancel hs]
        · rw [hclO k hkj, hf_card k]
    exact Or.inl ⟨hprop, fun i1 i2 => by rw [hcards i1, hcards i2]⟩
  rw [ite_eq_right huNoS']
  push Not at huNoS'
  obtain ⟨z, hzS', huz⟩ := huNoS'
  have hudeg3 : degIn G V u ≤ 3 := by have := hOre c (hSt.1 hcS) u (hD'V huD') hcu; omega
  have huDegD' : degIn G D' u ≤ 1 := by
    have hcz : c ≠ z := fun e => hcNotS' (e ▸ hzS')
    have hsub : ({c, z} : Finset (Fin N)) ∪ nbrsIn G D' u ⊆ nbrsIn G V u := by
      intro x hx; rcases mem_union.mp hx with h1 | h2
      · rcases mem_insert.mp h1 with rfl | h1'
        · exact (mem_nbrsIn G).mpr ⟨hSt.1 hcS, hcu.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨hS'_sub (by rw [mem_singleton.mp h1']; exact hzS'), by rw [mem_singleton.mp h1']; exact huz⟩
      · exact (mem_nbrsIn G).mpr ⟨hD'V ((mem_nbrsIn G).mp h2).1, ((mem_nbrsIn G).mp h2).2⟩
    have hdisj : Disjoint ({c, z} : Finset (Fin N)) (nbrsIn G D' u) := Finset.disjoint_left.mpr fun x h1 h2 => by
      have hxD' := ((mem_nbrsIn G).mp h2).1
      rcases mem_insert.mp h1 with rfl | h1'
      · exact hcNotD' hxD'
      · exact Finset.disjoint_left.mp hdisj_S'D' ((mem_singleton.mp h1') ▸ hzS') hxD'
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_pair hcz] at hle
    unfold degIn at hudeg3 ⊢; omega
  have hexJ' : ∃ j' : Fin 3, j' ≠ j ∧ ∀ x ∈ colorClassOn D' f j', ¬ G.Adj u x := by
    by_contra hall; push Not at hall
    obtain ⟨j1, j2, hj12, hj1j, hj2j⟩ : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧ j1 ≠ j ∧ j2 ≠ j := by
      fin_cases j
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    obtain ⟨x1, hx1, hux1⟩ := hall j1 hj1j
    obtain ⟨x2, hx2, hux2⟩ := hall j2 hj2j
    have hx12 : x1 ≠ x2 := fun e => hj12 ((mem_filter.mp hx1).2.symm.trans (e ▸ (mem_filter.mp hx2).2))
    have hsub : ({x1, x2} : Finset (Fin N)) ⊆ nbrsIn G D' u := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact (mem_nbrsIn G).mpr ⟨(mem_filter.mp hx1).1, hux1⟩
      · exact (mem_nbrsIn G).mpr ⟨by rw [mem_singleton.mp hx']; exact (mem_filter.mp hx2).1, by rw [mem_singleton.mp hx']; exact hux2⟩
    have := card_le_card hsub; rw [card_pair hx12] at this; unfold degIn at huDegD'; omega
  cases hJ'find : (List.finRange 3).find? (fun j' => decide (j' ≠ j ∧ ∀ x ∈ colorClassOn D' f j', ¬ G.Adj u x)) with
  | none =>
    exfalso
    obtain ⟨j0', hj0'⟩ := hexJ'
    have hb := List.find?_eq_none.mp hJ'find j0' (List.mem_finRange j0')
    simp only [hj0'.1, ne_eq, not_false_eq_true, true_and, decide_eq_true_eq] at hb
    push Not at hb
    obtain ⟨x, hx, hux⟩ := hb
    exact hj0'.2 x hx hux
  | some j' =>
  dsimp only
  have ⟨hj'Ne, hj'Miss⟩ : j' ≠ j ∧ ∀ x ∈ colorClassOn D' f j', ¬ G.Adj u x := by
    have := List.find?_some hJ'find; simpa using this
  let g := Function.update (Function.update cBase c (otherCols j)) u (otherCols j')
  change IsEqualOn G V 4 g ∨ ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 2 ≤ (accessibleClasses G V 4 g iS).card
  have hclS : colorClassOn V g iS = S' := by
    ext x; simp only [colorClassOn, mem_filter, g, Function.update, cBase]
    by_cases hxu : x = u
    · subst x; simp [hoth_ne j', Finset.disjoint_right.mp hdisj_S'D' huD']
    · simp only [hxu, ↓reduceDIte]
      by_cases hxc : x = c
      · subst x; simp [hoth_ne j, hcNotS']
      · simp only [hxc, ↓reduceDIte]
        by_cases hxS : x ∈ S'
        · simp [hxS, hS'_sub hxS]
        · simp [hxS, hoth_ne (f x)]
  have hclJ : colorClassOn V g (otherCols j) = insert c ((colorClassOn D' f j).erase u) := by
    ext x; simp only [colorClassOn, mem_filter, mem_insert, mem_erase, g, Function.update, cBase]
    by_cases hxu : x = u
    · subst x; simp [show otherCols j' ≠ otherCols j from fun h => hj'Ne (hoth_inj h), huc]
    · simp only [hxu, ↓reduceDIte]
      by_cases hxc : x = c
      · subst x; simp [hSt.1 hcS]
      · simp only [hxc, ↓reduceDIte, false_or]
        by_cases hxS : x ∈ S'
        · simp [hxS, (hoth_ne j).symm, Finset.disjoint_left.mp hdisj_S'D' hxS]
        · simp only [hxS, ↓reduceIte]; constructor
          · rintro ⟨hxV, heq⟩
            have hxD' : x ∈ D' := by rcases hpartV x hxV with rfl | h | h; exact (hxc rfl).elim; exact (hxS h).elim; exact h
            exact ⟨hxu, hxD', hoth_inj heq⟩
          · rintro ⟨_, hxD', hfx⟩; exact ⟨hD'V hxD', by rw [hfx]⟩
  have hclJ' : colorClassOn V g (otherCols j') = insert u (colorClassOn D' f j') := by
    ext x; simp only [colorClassOn, mem_filter, mem_insert, g, Function.update, cBase]
    by_cases hxu : x = u
    · subst x; simp [hD'V huD']
    · simp only [hxu, ↓reduceDIte, false_or]
      by_cases hxc : x = c
      · subst x; simp [show otherCols j ≠ otherCols j' from fun h => hj'Ne (hoth_inj h).symm, hcNotD']
      · simp only [hxc, ↓reduceDIte]
        by_cases hxS : x ∈ S'
        · simp [hxS, (hoth_ne j').symm, Finset.disjoint_left.mp hdisj_S'D' hxS]
        · simp only [hxS, ↓reduceIte]; constructor
          · rintro ⟨hxV, heq⟩
            have hxD' : x ∈ D' := by rcases hpartV x hxV with rfl | h | h; exact (hxc rfl).elim; exact (hxS h).elim; exact h
            exact ⟨hxD', hoth_inj heq⟩
          · rintro ⟨hxD', hfx⟩; exact ⟨hD'V hxD', by rw [hfx]⟩
  have hclO : ∀ k : Fin 3, k ≠ j → k ≠ j' → colorClassOn V g (otherCols k) = colorClassOn D' f k := fun k hkj hkj' => by
    ext x; simp only [colorClassOn, mem_filter, g, Function.update, cBase]
    by_cases hxu : x = u
    · subst x; simp [show otherCols j' ≠ otherCols k from fun h => hkj' (hoth_inj h).symm, hfu, hkj.symm]
    · simp only [hxu, ↓reduceDIte]
      by_cases hxc : x = c
      · subst x; simp [show otherCols j ≠ otherCols k from fun h => hkj (hoth_inj h).symm, hcNotD']
      · simp only [hxc, ↓reduceDIte]
        by_cases hxS : x ∈ S'
        · simp [hxS, (hoth_ne k).symm, Finset.disjoint_left.mp hdisj_S'D' hxS]
        · simp only [hxS, ↓reduceIte]; constructor
          · rintro ⟨hxV, heq⟩
            have hxD' : x ∈ D' := by rcases hpartV x hxV with rfl | h | h; exact (hxc rfl).elim; exact (hxS h).elim; exact h
            exact ⟨hxD', hoth_inj heq⟩
          · rintro ⟨hxD', hfx⟩; exact ⟨hD'V hxD', by rw [hfx]⟩
  have hprop : IsProperOn G V 4 g := proper_of_indep_classes' G V g fun col => by
    by_cases h : col = iS
    · rw [h, hclS]; exact hS'_ind
    · obtain ⟨k, rfl⟩ := hoth_surj col h
      by_cases hkj : k = j
      · subst hkj; rw [hclJ]; intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact G.loopless.irrefl _ hxy
        · exact hcu_only y hy' hxy
        · exact hcu_only x hx' hxy.symm
        · exact hf_equal.1 x (mem_filter.mp (mem_erase.mp hx').2).1 y (mem_filter.mp (mem_erase.mp hy').2).1 hxy
            ((mem_filter.mp (mem_erase.mp hx').2).2.trans (mem_filter.mp (mem_erase.mp hy').2).2.symm)
      · by_cases hkj' : k = j'
        · subst hkj'; rw [hclJ']; intro x hx y hy hxy
          rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
          · exact G.loopless.irrefl _ hxy
          · exact hj'Miss y hy' hxy
          · exact hj'Miss x hx' hxy.symm
          · exact hf_equal.1 x (mem_filter.mp hx').1 y (mem_filter.mp hy').1 hxy
              ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm)
        · rw [hclO k hkj hkj']; intro x hx y hy hxy
          exact hf_equal.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
            ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  refine Or.inr ⟨otherCols j', ⟨hprop, (hoth_ne j').symm, ?_, ?_, ?_⟩, ?_⟩
  · rw [hclS]; exact hS'_card
  · rw [hclJ', card_insert_of_notMem (fun hm => hj'Ne ((mem_filter.mp hm).2.symm.trans hfu)), hf_card j']
  · intro col h1 h2
    obtain ⟨k, rfl⟩ := hoth_surj col h1
    by_cases hkj : k = j
    · subst hkj
      have hcNotCl : c ∉ (colorClassOn D' f k).erase u := fun hm => hcNotD' (mem_filter.mp (mem_of_mem_erase hm)).1
      rw [hclJ, card_insert_of_notMem hcNotCl,
        card_erase_of_mem huCl, hf_card k, Nat.sub_add_cancel hs]
    · rw [hclO k hkj (fun h => h2 (congrArg otherCols h)), hf_card k]
  · have hacc := accessibleClasses_spec G V 4 g iS
    have hwc : w ≠ c := fun e => hcNotD' (e ▸ hwD')
    have hgw : g w = otherCols (f w) := by
      simp [g, huw.symm, hwc, cBase, Finset.disjoint_right.mp hdisj_S'D' hwD']
    have hfwAcc : otherCols (f w) ∈ accessibleClasses G V 4 g iS := by
      by_contra hnot
      obtain ⟨z', hz', hwz'⟩ := hacc.2.1 (otherCols (f w)) hnot iS hacc.1 w (mem_filter.mpr ⟨hD'V hwD', hgw⟩)
      exact hw_no_S' z' (hclS ▸ hz') hwz'
    have hsub : ({iS, otherCols (f w)} : Finset (Fin 4)) ⊆ accessibleClasses G V 4 g iS := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact hacc.1
      · exact (mem_singleton.mp hx') ▸ hfwAcc
    calc 2 = ({iS, otherCols (f w)} : Finset (Fin 4)).card := by rw [card_pair (hoth_ne (f w)).symm]
      _ ≤ _ := card_le_card hsub

/-- Existential wrapper preserving the original `soloExitFourA1` signature. -/
theorem soloExitFourA1 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} {s : ℕ} {iS : Fin 4} {v w c : Fin N} {f : Fin N → Fin 3}
    (hs : 1 ≤ s) (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt : CleanState G V s S)
    (hvD : v ∈ V \ S) (hwD : w ∈ V \ S) (hvw : v ≠ w) (hna : ¬ G.Adj v w)
    (hvsol : IsSoloAt G S v c) (hwsol : IsSoloAt G S w c)
    (hsize : ((V \ S).erase v).card = 3 * s) (hf_equal : IsEqualOn G ((V \ S).erase v) 3 f) :
    ∃ g : Fin N → Fin 4,
      IsEqualOn G V 4 g ∨
      ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 2 ≤ (accessibleClasses G V 4 g iS).card :=
  ⟨soloExitFourA1_fn G V S iS v w c f,
   soloExitFourA1_fn_spec G hs hOre hDeg5 hSt hvD hwD hvw hna hvsol hwsol hsize hf_equal⟩

/-- Basic preservation under a single solo swap `(v, c)` when `c` has no nonadjacent solo partner. -/
lemma cleanSwapA1_state (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} {s : ℕ} {v c : Fin N}
    (hSt : CleanState G V s S) (hvD : v ∈ V \ S) (hvsol : IsSoloAt G S v c)
    (hNoPartner : ∀ w ∈ (V \ S).erase v, ¬ G.Adj v w → ¬ IsSoloAt G S w c) :
    let S' := insert v (S.erase c)
    CleanState G V s S' ∧ V \ S' = insert c ((V \ S).erase v) := by
  have hvNotS : v ∉ S := (mem_sdiff.mp hvD).2
  have hcS : c ∈ S := hvsol.1
  set S' := insert v (S.erase c)
  have hS'sub : S' ⊆ V := insert_subset (mem_sdiff.mp hvD).1 (Subset.trans (erase_subset _ _) hSt.1)
  have hS'card : S'.card + 1 = s := by
    rw [card_insert_of_notMem (fun h => hvNotS (mem_erase.mp h).2), card_erase_of_mem hcS,
      Nat.sub_add_cancel (card_pos.mpr ⟨c, hcS⟩)]
    exact hSt.2.1
  have hS'ind : IsIndep G S' := fun x hx y hy hxy => by
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact G.loopless.irrefl _ hxy
    · exact (mem_erase.mp hy').1 (isSoloAt_unique G hvsol (mem_erase.mp hy').2 hxy)
    · exact (mem_erase.mp hx').1 (isSoloAt_unique G hvsol (mem_erase.mp hx').2 hxy.symm)
    · exact hSt.2.2.1 x (mem_erase.mp hx').2 y (mem_erase.mp hy').2 hxy
  have hD'eq : V \ S' = insert c ((V \ S).erase v) := by
    ext x; simp only [S', mem_sdiff, mem_insert, mem_erase]
    by_cases hxc : x = c
    · subst x; simp [hSt.1 hcS, show c ≠ v from fun h => hvNotS (h ▸ hcS)]
    · by_cases hxv : x = v
      · subst x; simp [hxc]
      · simp [hxc, hxv]
  have hS'dom : ∀ u ∈ V \ S', 1 ≤ degIn G S' u := fun u hu => by
    rw [hD'eq] at hu
    rcases mem_insert.mp hu with rfl | huD'
    · exact card_pos.mpr ⟨v, (mem_nbrsIn G).mpr ⟨mem_insert_self v _, hvsol.2.1.symm⟩⟩
    · have ⟨_, huD⟩ := mem_erase.mp huD'
      by_cases huc : G.Adj u c
      · by_cases hdeg1 : degIn G S u = 1
        · have hvu : G.Adj v u := by by_contra hna; exact hNoPartner u huD' hna ⟨hcS, huc, hdeg1⟩
          exact card_pos.mpr ⟨v, (mem_nbrsIn G).mpr ⟨mem_insert_self v _, hvu.symm⟩⟩
        · have hge2 : 2 ≤ (nbrsIn G S u).card := by have := hSt.2.2.2 u huD; unfold degIn at *; omega
          obtain ⟨z, hz, hzc⟩ := exists_mem_ne (by omega : 1 < (nbrsIn G S u).card) c
          exact card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hzc, ((mem_nbrsIn G).mp hz).1⟩), ((mem_nbrsIn G).mp hz).2⟩⟩
      · obtain ⟨z, hz⟩ := card_pos.mp (hSt.2.2.2 u huD)
        have ⟨hzS, huz⟩ := (mem_nbrsIn G).mp hz
        exact card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun e => huc (e ▸ huz), hzS⟩), huz⟩⟩
  exact ⟨⟨hS'sub, hS'card, hS'ind, hS'dom⟩, hD'eq⟩

/-- Computable BFS helper for `cleanEpochFourA1_fn`: tests all `v ∈ depVerts` of `(S, Qcur)`. -/
def cleanEpochA1_tryVerts (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S0 S Qcur : Finset (Fin N)) (iS : Fin 4) :
    List (Fin N) → Finset (Finset (Fin N)) →
    List (Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × Finset (Fin N)) →
    ((Fin N → Fin 4) ⊕ Finset (Fin N)) ⊕
      (Finset (Finset (Fin N)) × List (Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × Finset (Fin N)))
  | [], seen, acc => Sum.inr (seen, acc)
  | v :: rest, seen, acc =>
      match (List.finRange N).find? (fun c => decide (c ∈ S ∧ G.Adj v c)) with
      | none => cleanEpochA1_tryVerts G V S0 S Qcur iS rest seen acc
      | some c =>
          match (List.finRange N).find? (fun w => decide (w ∈ (V \ S).erase v ∧ ¬ G.Adj v w ∧ c ∈ S ∧ G.Adj w c ∧ degIn G S w = 1)) with
          | some w =>
              let f := (BicliqueTransfer.solveDisconnectedThree G ((V \ S).erase v)).1.getD (fun _ => 0)
              Sum.inl (Sum.inl (soloExitFourA1_fn G V S iS v w c f))
          | none =>
              let S' := insert v (S.erase c)
              if cleanPotA1 G V S' < cleanPotA1 G V S0 then
                Sum.inl (Sum.inr S')
              else
                match (k33Comps G (V \ S')).find? (fun K => decide (c ∈ K)) with
                | none => cleanEpochA1_tryVerts G V S0 S Qcur iS rest seen acc
                | some Q' =>
                    let P' := Q'.erase c
                    if P' ∈ componentsOf G (V \ S0) ∧ P' ∉ seen then
                      match bipartiteShores G Q' with
                      | none => cleanEpochA1_tryVerts G V S0 S Qcur iS rest seen acc
                      | some (A1, B1) =>
                          let B' := if c ∈ A1 then A1.erase c else B1.erase c
                          cleanEpochA1_tryVerts G V S0 S Qcur iS rest (insert P' seen) ((S', Q', P', B') :: acc)
                    else
                      cleanEpochA1_tryVerts G V S0 S Qcur iS rest seen acc

/-- Computable BFS loop for `cleanEpochFourA1_fn`. -/
def cleanEpochA1_bfs (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S0 : Finset (Fin N)) (iS : Fin 4) :
    ℕ → Finset (Finset (Fin N)) →
    List (Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × Finset (Fin N)) →
    Option ((Fin N → Fin 4) ⊕ Finset (Fin N))
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, seen, (S, Qcur, _Pcur, depVerts) :: qrest =>
      let vs := (List.finRange N).filter (fun v => decide (v ∈ depVerts))
      match cleanEpochA1_tryVerts G V S0 S Qcur iS vs seen [] with
      | Sum.inl res => some res
      | Sum.inr (seen', newItems) =>
          cleanEpochA1_bfs G V S0 iS fuel seen' (qrest ++ newItems)

/-- Computable `O(N^2)` Lemma 8.8 (`lem:epoch`) for `(r, a, b) = (4, 1, 3)` under `Θ ≤ 8, Δ ≤ 5`. -/
def cleanEpochFourA1_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S0 : Finset (Fin N)) (iS : Fin 4) : Option ((Fin N → Fin 4) ⊕ Finset (Fin N)) :=
  match k33Comps G (V \ S0) with
  | [] => none
  | Q0 :: _ =>
      match bipartiteShores G Q0 with
      | none => none
      | some (A0, _B0) =>
          cleanEpochA1_bfs G V S0 iS (N + 1) {Q0} [(S0, Q0, Q0, A0)]

/-- Specification of computable `cleanEpochFourA1_fn`: ALWAYS returns `some res` with either an
equal / `a ≥ 2` exit coloring OR a clean `S'` strictly reducing `cleanPotA1`! -/
theorem cleanEpochFourA1_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S0 : Finset (Fin N)} {s : ℕ} {iS : Fin 4}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s) (hOre : HasOreOn G V 8)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5) (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hSt0 : CleanState G V s S0) (hNe0 : k33Comps G (V \ S0) ≠ []) :
    match cleanEpochFourA1_fn G V S0 iS with
    | some (Sum.inl g) =>
        IsEqualOn G V 4 g ∨
        ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 2 ≤ (accessibleClasses G V 4 g iS).card
    | some (Sum.inr S') =>
        CleanState G V s S' ∧ cleanPotA1 G V S' < cleanPotA1 G V S0
    | none => False := by
  classical
  set D0 := V \ S0
  have hks0 := k33Comps_spec_fourOre G hOre hDeg5 hSt0
  unfold cleanEpochFourA1_fn
  cases hK0list : k33Comps G D0 with
  | nil => exact (hNe0 hK0list).elim
  | cons Q0 restQ0 =>
  dsimp only
  have hQ0mem : Q0 ∈ k33Comps G D0 := by rw [hK0list]; exact List.mem_cons_self
  obtain ⟨hQ0comp, hQ0D, hK0, hQ0deg, hQ0cl⟩ := hks0.1 Q0 hQ0mem
  have hQ0conn : ∀ x ∈ Q0, ∀ y ∈ Q0, ReachIn G Q0 x y := ((componentsOf_spec G D0).1 Q0 hQ0comp).2.2.2
  have hbs0 := bipartiteShores_spec G hQ0conn
  obtain ⟨A0raw, B0raw, hAB0raw, hDisj0raw, hA0rawc, hB0rawc, hA0rawi, hB0rawi, hJoin0raw⟩ :=
    (k33_of_oddBiclique_fourOre G hOre hDeg5 hSt0 hQ0D hK0.1).2.2.2
  cases hsh0 : bipartiteShores G Q0 with
  | none =>
      dsimp only
      rw [hsh0] at hbs0
      exact hbs0 ⟨A0raw, B0raw, hDisj0raw, hAB0raw, hA0rawi, hB0rawi⟩
  | some AB0 =>
  rcases AB0 with ⟨A0, B0⟩
  dsimp only
  rw [hsh0] at hbs0
  obtain ⟨hDisj0, hAB0, hA0i, hB0i, huniq0⟩ := hbs0
  have hA0B0 : A0.card = 3 ∧ B0.card = 3 ∧ ∀ a ∈ A0, ∀ b ∈ B0, G.Adj a b := by
    rcases huniq0 A0raw B0raw hDisj0raw hAB0raw hA0rawi hB0rawi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hA0rawc, hB0rawc, hJoin0raw⟩
    · exact ⟨hB0rawc, hA0rawc, fun a ha b hb => (hJoin0raw b hb a ha).symm⟩
  obtain ⟨hA0c, hB0c, hJoin0⟩ := hA0B0
  let OldRem (S : Finset (Fin N)) (P : Finset (Fin N)) (R : Finset (Fin N)) : Prop :=
    ∃ sh3 sh2 : Finset (Fin N), R = sh3 ∪ sh2 ∧ Disjoint sh3 sh2 ∧ sh3.card = 3 ∧ sh2.card = 2 ∧
      sh3 ⊆ P ∧ R ⊆ V \ S ∧ (∀ a ∈ sh3, ∀ b ∈ sh2, G.Adj a b) ∧
      (∀ x ∈ R, ∀ y ∈ V \ S, G.Adj x y → y ∈ R) ∧
      (P = Q0 → sh3 = B0) ∧
      (P ≠ Q0 → sh3 = P.filter (fun x => degIn G D0 x = 2) ∧ ∀ a ∈ sh3, degIn G S0 a = 2)
  let BranchInv : Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) →
      Finset (Finset (Fin N)) → Finset (Fin N) → Finset (Fin N) → Prop :=
    fun S Qcur Pcur Acur Bcur visited ins dep =>
      CleanState G V s S ∧
      Qcur ∈ k33Comps G (V \ S) ∧
      Pcur ∈ visited ∧
      (∀ P ∈ visited, P ∈ componentsOf G D0) ∧
      ins ⊆ S0 ∧ dep ⊆ D0 ∧
      (∀ x ∈ ins, degIn G V x = 4) ∧ (∀ x ∈ dep, degIn G V x = 4) ∧
      S = (S0 \ ins) ∪ dep ∧
      (∀ K ∈ k33Comps G (V \ S), K = Qcur ∨ (K ∈ k33Comps G D0 ∧ K ≠ Q0 ∧ K ∉ visited)) ∧
      (∀ P ∈ visited, P ≠ Pcur → ∃ R, OldRem S P R) ∧
      (∀ q ∈ ins, q ∈ Qcur ∨ ∃ P ∈ visited, P ≠ Pcur ∧ ∃ R, OldRem S P R ∧ q ∈ R) ∧
      (∀ d ∈ dep, ∀ z ∈ V \ S, G.Adj d z → z ∈ Qcur ∨ ∃ P ∈ visited, P ≠ Pcur ∧ ∃ R, OldRem S P R ∧ z ∈ R) ∧
      ((Pcur = Q0 ∧ S = S0 ∧ Qcur = Q0 ∧ Acur = A0 ∧ Bcur = B0 ∧ visited = {Q0} ∧ ins = ∅ ∧ dep = ∅) ∨
       (Pcur ≠ Q0 ∧ ∃ p ∈ ins, Qcur = insert p Pcur ∧ Acur ∪ Bcur = Pcur ∧ Disjoint Acur Bcur ∧
         Acur.card = 3 ∧ Bcur.card = 2 ∧ IsIndep G Acur ∧ IsIndep G Bcur ∧
         (∀ a ∈ Acur, ∀ b ∈ Bcur, G.Adj a b) ∧ (∀ a ∈ Acur, G.Adj p a) ∧
         (∀ a ∈ Acur, degIn G S0 a = 2) ∧ (∀ b ∈ Bcur, degIn G S0 b = 1) ∧
         Pcur ⊆ V \ S ∧ Disjoint Pcur dep))
  have hInvCounts : ∀ {S Qcur Pcur Acur Bcur visited ins dep},
      BranchInv S Qcur Pcur Acur Bcur visited ins dep →
      largePayersA1 G V S = largePayersA1 G V S0 ∧ (k33Comps G (V \ S)).length ≤ (k33Comps G D0).length := by
    intro S Qcur Pcur Acur Bcur visited ins dep ⟨hSt, hQcur, _, _, hIns, hDep, hIns4, hDep4, hSeq, hKcls, _, _, _, _⟩
    have hD_eq : V \ S = (D0 \ dep) ∪ ins := by
      ext x; simp only [D0, mem_sdiff, mem_union, hSeq]
      by_cases hxV : x ∈ V
      · by_cases hxS0 : x ∈ S0
        · have hxnd : x ∉ dep := fun h => (mem_sdiff.mp (hDep h)).2 hxS0
          by_cases hxi : x ∈ ins <;> simp [hxV, hxS0, hxnd, hxi]
        · have hxni : x ∉ ins := fun h => hxS0 (hIns h)
          by_cases hxd : x ∈ dep <;> simp [hxV, hxS0, hxni, hxd]
      · have hxns : x ∉ S0 := fun h => hxV (hSt0.1 h)
        have hxni : x ∉ ins := fun h => hxns (hIns h)
        have hxnd : x ∉ dep := fun h => hxV (mem_sdiff.mp (hDep h)).1
        simp [hxV, hxni, hxnd]
    have hL : largePayersA1 G V S = largePayersA1 G V S0 := by
      ext x; simp only [largePayersA1, mem_filter, hD_eq, mem_union, mem_sdiff]
      constructor
      · rintro ⟨(⟨hxD, _⟩ | hxi), hd5⟩
        · exact ⟨mem_sdiff.mp hxD, hd5⟩
        · have := hIns4 x hxi; omega
      · rintro ⟨hxD, hd5⟩
        have hxnd : x ∉ dep := fun h => by have := hDep4 x h; omega
        exact ⟨Or.inl ⟨mem_sdiff.mpr hxD, hxnd⟩, hd5⟩
    have hKl : (k33Comps G (V \ S)).length ≤ (k33Comps G D0).length := by
      have hks := k33Comps_spec_fourOre G hOre hDeg5 hSt
      have hsub : (k33Comps G (V \ S)).toFinset.erase Qcur ⊆ (k33Comps G D0).toFinset.erase Q0 := by
        intro K hK
        have ⟨hKne, hKm⟩ := mem_erase.mp hK
        rcases hKcls K (List.mem_toFinset.mp hKm) with rfl | ⟨hK0m, hK0ne, _⟩
        · exact (hKne rfl).elim
        · exact mem_erase.mpr ⟨hK0ne, List.mem_toFinset.mpr hK0m⟩
      have hle := card_le_card hsub
      have hnodup0 : (k33Comps G D0).Nodup := hks0.2.2.2
      rw [card_erase_of_mem (List.mem_toFinset.mpr hQcur), card_erase_of_mem (List.mem_toFinset.mpr hQ0mem),
        List.toFinset_card_of_nodup hks.2.2.2, List.toFinset_card_of_nodup hnodup0] at hle
      have hpos1 : 1 ≤ (k33Comps G (V \ S)).length := List.length_pos_of_mem hQcur
      have hpos0 : 1 ≤ (k33Comps G D0).length := List.length_pos_of_mem hQ0mem
      omega
    exact ⟨hL, hKl⟩
  -- Step lemma parameterized directly by `hNoPartner` and `hNoDrop` (no `by_contra`!),
  -- returning the EXACT `Q'` in `k33Comps G (V \ S')` and characterizing `Q'.erase c ∈ componentsOf G D0`!
  have hStep : ∀ {S Qcur Pcur Acur Bcur visited ins dep v c},
      BranchInv S Qcur Pcur Acur Bcur visited ins dep →
      (if Pcur = Q0 then v ∈ A0 else v ∈ Bcur) →
      c ∈ S → G.Adj v c →
      (∀ w ∈ (V \ S).erase v, ¬ G.Adj v w → ¬ IsSoloAt G S w c) →
      ¬ cleanPotA1 G V (insert v (S.erase c)) < cleanPotA1 G V S0 →
      let S' := insert v (S.erase c)
      ∃ Q' ∈ k33Comps G (V \ S'), c ∈ Q' ∧
        c ∈ S0 ∧
        ∃ P_tgt ∈ componentsOf G D0,
          ((P_tgt ∈ visited ∧ (Q'.erase c ∈ visited ∨ Q'.erase c ∉ componentsOf G D0)) ∨
            (P_tgt = Q'.erase c ∧ ∃ A' B', P_tgt ∉ visited ∧
              A' ∪ B' = P_tgt ∧ Disjoint A' B' ∧ A'.card = 3 ∧ B'.card = 2 ∧
              IsIndep G A' ∧ IsIndep G B' ∧ (∀ a ∈ A', G.Adj c a) ∧
              BranchInv S' Q' P_tgt A' B' (insert P_tgt visited) (insert c ins) (insert v dep))) ∧
          (∃ sh3 : Finset (Fin N), sh3 ⊆ P_tgt ∧ sh3.card = 3 ∧
            (P_tgt = Q0 → sh3 = B0) ∧
            (P_tgt ≠ Q0 → sh3 = P_tgt.filter (fun x => degIn G D0 x = 2) ∧ ∀ a ∈ sh3, degIn G S0 a = 2) ∧
            nbrsIn G V c = insert v sh3 ∧ v ∉ sh3) := by
    intro S Qcur Pcur Acur Bcur visited ins dep v c hInv hvProp hcS hvc hNoPartner hNoDrop
    have ⟨hLargeEq, hKlenLe⟩ := hInvCounts hInv
    obtain ⟨hSt, hQcur, hPvis, hVisComp, hIns, hDep, hIns4, hDep4, hSeq, hKcls, hOldRem, hInsCov, hDepNbr, hCur⟩ := hInv
    have hks := k33Comps_spec_fourOre G hOre hDeg5 hSt
    obtain ⟨_, hQcurD, hKcur, hQcurDeg, hQcurCl⟩ := hks.1 Qcur hQcur
    have hQcurConn : ∀ x ∈ Qcur, ∀ y ∈ Qcur, ReachIn G Qcur x y :=
      ((componentsOf_spec G (V \ S)).1 Qcur (hks.1 Qcur hQcur).1).2.2.2
    have hvQ : v ∈ Qcur := by
      rcases hCur with ⟨rfl, _, rfl, _, _, _, _, _⟩ | ⟨hPne, p, _, rfl, hAB, _, _, _, _, _, _, _, _, _, _, _⟩
      · simp only [↓reduceIte] at hvProp; exact hAB0 ▸ mem_union_left B0 hvProp
      · simp only [hPne, ↓reduceIte] at hvProp; exact mem_insert_of_mem (hAB ▸ mem_union_right Acur hvProp)
    have hvD : v ∈ V \ S := hQcurD hvQ
    have hvDeg4 : degIn G V v = 4 := (hQcurDeg v hvQ).1
    have hvS1 : degIn G S v = 1 := (hQcurDeg v hvQ).2.2
    have hvsol : IsSoloAt G S v c := ⟨hcS, hvc, hvS1⟩
    have hcS0 : c ∈ S0 := by
      rw [hSeq] at hcS
      rcases mem_union.mp hcS with hc1 | hcDep
      · exact (mem_sdiff.mp hc1).1
      · exfalso
        rcases hCur with ⟨rfl, _, _, _, _, _, _, hDepE⟩ | ⟨hPne, _, _, _, hAB, _, _, _, _, _, _, _, _, _, _, hDisjPD⟩
        · rw [hDepE] at hcDep; exact notMem_empty c hcDep
        · have hvP : v ∈ Pcur := hAB ▸ mem_union_right Acur (by simpa [hPne] using hvProp)
          have hcP : c ∈ Pcur := ((componentsOf_spec G D0).1 Pcur (hVisComp Pcur hPvis)).2.2.1 v hvP c (hDep hcDep) hvc
          exact Finset.disjoint_left.mp hDisjPD hcP hcDep
    have hvD0 : v ∈ D0 := by
      rcases hCur with ⟨rfl, _, _, _, _, _, _, _⟩ | ⟨hPne, _, _, _, hAB, _, _, _, _, _, _, _, _, _, _, _⟩
      · exact hQ0D (hAB0 ▸ mem_union_left B0 (by simpa using hvProp))
      · exact ((componentsOf_spec G D0).1 Pcur (hVisComp Pcur hPvis)).1 (hAB ▸ mem_union_right Acur (by simpa [hPne] using hvProp))
    have ⟨hSt', hD'eq⟩ := cleanSwapA1_state G hSt hvD hvsol hNoPartner
    set S' := insert v (S.erase c)
    have hks' := k33Comps_spec_fourOre G hOre hDeg5 hSt'
    have hOldK : ∀ K ∈ k33Comps G (V \ S'), c ∉ K → K ∈ k33Comps G (V \ S) ∧ K ≠ Qcur := fun K hK hcNotK => by
      obtain ⟨_, hKD', hKK, _, _⟩ := hks'.1 K hK
      have hKsubD : K ⊆ V \ S := fun x hx =>
        mem_of_mem_erase ((mem_insert.mp (show x ∈ insert c ((V \ S).erase v) by rw [← hD'eq]; exact hKD' hx)).resolve_left fun e => hcNotK (e ▸ hx))
      have hKne : K ≠ Qcur := fun e => by
        rcases mem_insert.mp (by rw [← hD'eq]; exact hKD' (e ▸ hvQ)) with hvcEq | hvE
        · exact (mem_sdiff.mp hvD).2 (hvcEq ▸ hcS)
        · exact (mem_erase.mp hvE).1 rfl
      exact ⟨hks.2.1 K hKsubD hKK.1, hKne⟩
    have hcNotLarge : degIn G V c ≠ 5 := fun hc5 => by
      have hcNotK : ∀ K ∈ k33Comps G (V \ S'), c ∉ K := fun K hK hcK => by
        have := ((hks'.1 K hK).2.2.2.1 c hcK).1; omega
      have hKsub : (k33Comps G (V \ S')).toFinset ⊆ (k33Comps G (V \ S)).toFinset := fun K hK =>
        List.mem_toFinset.mpr (hOldK K (List.mem_toFinset.mp hK) (hcNotK K (List.mem_toFinset.mp hK))).1
      have hKlen' : (k33Comps G (V \ S')).length ≤ (k33Comps G D0).length := by
        have := card_le_card hKsub
        rw [List.toFinset_card_of_nodup hks'.2.2.2, List.toFinset_card_of_nodup hks.2.2.2] at this
        exact this.trans hKlenLe
      have hLargeInc : largePayersA1 G V S' = insert c (largePayersA1 G V S) := by
        ext x; simp only [largePayersA1, mem_filter, mem_insert, hD'eq]
        by_cases hxc : x = c
        · subst x; simp [hc5]
        · simp only [hxc, false_or, mem_erase]
          by_cases hxv : x = v
          · subst x; simp [hvDeg4]
          · simp [hxv]
      have hcNotL : c ∉ largePayersA1 G V S := fun hm => (mem_sdiff.mp (mem_filter.mp hm).1).2 hcS
      have hLleV : (largePayersA1 G V S').card ≤ V.card := card_le_card (Subset.trans (filter_subset _ _) sdiff_subset)
      have hLcard : (largePayersA1 G V S').card = (largePayersA1 G V S0).card + 1 := by
        rw [hLargeInc, card_insert_of_notMem hcNotL, hLargeEq]
      have hPotLt : cleanPotA1 G V S' < cleanPotA1 G V S0 := by unfold cleanPotA1; change _ < _ + (k33Comps G D0).length; omega
      exact hNoDrop hPotLt
    have hexQ' : ∃ Q' ∈ k33Comps G (V \ S'), c ∈ Q' := by
      by_contra hNoQ'; push Not at hNoQ'
      have hKsub : (k33Comps G (V \ S')).toFinset ⊆ (k33Comps G (V \ S)).toFinset.erase Qcur := fun K hK => by
        have h1 := hOldK K (List.mem_toFinset.mp hK) (hNoQ' K (List.mem_toFinset.mp hK))
        exact mem_erase.mpr ⟨h1.2, List.mem_toFinset.mpr h1.1⟩
      have hKlen' : (k33Comps G (V \ S')).length < (k33Comps G D0).length := by
        have := card_le_card hKsub
        rw [List.toFinset_card_of_nodup hks'.2.2.2, card_erase_of_mem (List.mem_toFinset.mpr hQcur),
          List.toFinset_card_of_nodup hks.2.2.2] at this
        have hpos : 1 ≤ (k33Comps G (V \ S)).length := List.length_pos_of_mem hQcur
        omega
      have hLargeEq' : largePayersA1 G V S' = largePayersA1 G V S0 := by
        rw [← hLargeEq]; ext x; simp only [largePayersA1, mem_filter, hD'eq, mem_insert, mem_erase]
        by_cases hxc : x = c
        · subst x; simp [hcNotLarge]
        · by_cases hxv : x = v
          · subst x; simp [hxc, hvDeg4]
          · simp [hxc, hxv]
      have hPotLt : cleanPotA1 G V S' < cleanPotA1 G V S0 := by
        unfold cleanPotA1; rw [hLargeEq']; change _ < _ + (k33Comps G D0).length; omega
      exact hNoDrop hPotLt
    obtain ⟨Q', hQ'mem, hcQ'⟩ := hexQ'
    obtain ⟨_, hQ'D', hKK', hQ'deg, hQ'cl⟩ := hks'.1 Q' hQ'mem
    have hcDeg4 : degIn G V c = 4 := (hQ'deg c hcQ').1
    obtain ⟨A', B', hAB', hDisj', hA'c, hB'c, hA'i, hB'i, hJoin'⟩ :=
      (k33_of_oddBiclique_fourOre G hOre hDeg5 hSt' hQ'D' hKK'.1).2.2.2
    obtain ⟨sh3, sh2, hshEq, hshDisj, hsh3c, hsh2c, hsh3i, hsh2i, hshJoin, hcJoin3, hQ'eqIns⟩ :
        ∃ sh3 sh2 : Finset (Fin N), sh3 ∪ sh2 = Q'.erase c ∧ Disjoint sh3 sh2 ∧
          sh3.card = 3 ∧ sh2.card = 2 ∧ IsIndep G sh3 ∧ IsIndep G sh2 ∧
          (∀ a ∈ sh3, ∀ b ∈ sh2, G.Adj a b) ∧ (∀ a ∈ sh3, G.Adj c a) ∧ Q' = insert c (Q'.erase c) := by
      rcases mem_union.mp (hAB'.symm ▸ hcQ') with hcA | hcB
      · refine ⟨B', A'.erase c, ?_, Disjoint.mono_right (erase_subset _ _) hDisj'.symm, hB'c,
          by rw [card_erase_of_mem hcA, hA'c], hB'i, fun x hx y hy => hA'i x (mem_of_mem_erase hx) y (mem_of_mem_erase hy),
          fun b hb a ha => (hJoin' a (mem_of_mem_erase ha) b hb).symm, fun b hb => hJoin' c hcA b hb, (insert_erase hcQ').symm⟩
        ext x; simp only [mem_union, mem_erase, ← hAB']
        by_cases hxc : x = c
        · subst x; simp [Finset.disjoint_left.mp hDisj' hcA]
        · simp [hxc, or_comm]
      · refine ⟨A', B'.erase c, ?_, Disjoint.mono_right (erase_subset _ _) hDisj', hA'c,
          by rw [card_erase_of_mem hcB, hB'c], hA'i, fun x hx y hy => hB'i x (mem_of_mem_erase hx) y (mem_of_mem_erase hy),
          fun a ha b hb => hJoin' a ha b (mem_of_mem_erase hb), fun a ha => (hJoin' a ha c hcB).symm, (insert_erase hcQ').symm⟩
        ext x; simp only [mem_union, mem_erase, ← hAB']
        by_cases hxc : x = c
        · subst x; simp [Finset.disjoint_right.mp hDisj' hcB]
        · simp [hxc]
    set P' := Q'.erase c
    have hP'subD : P' ⊆ (V \ S).erase v := fun x hx =>
      (mem_insert.mp (by rw [← hD'eq]; exact hQ'D' (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
    have hvNotP' : v ∉ P' := fun hm => (mem_erase.mp (hP'subD hm)).1 rfl
    have hvNotSh3 : v ∉ sh3 := fun hm => hvNotP' (hshEq ▸ mem_union_left sh2 hm)
    have hcNbrV : nbrsIn G V c = insert v sh3 := by
      have hsub : insert v sh3 ⊆ nbrsIn G V c := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx3
        · exact (mem_nbrsIn G).mpr ⟨(mem_sdiff.mp hvD).1, hvc.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨(mem_sdiff.mp (mem_of_mem_erase (hP'subD (hshEq ▸ mem_union_left sh2 hx3)))).1, hcJoin3 x hx3⟩
      exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hvNotSh3, hsh3c]; unfold degIn at hcDeg4; omega)).symm
    have hP'clD : ∀ x ∈ P', ∀ y ∈ (V \ S).erase v, G.Adj x y → y ∈ P' := fun x hx y hy hxy =>
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp (mem_of_mem_erase hy)).2 (e ▸ hcS), hQ'cl x (mem_of_mem_erase hx) y (by rw [hD'eq]; exact mem_insert_of_mem hy) hxy⟩
    have hP'conn : ∀ x ∈ P', ∀ y ∈ P', ReachIn G P' x y := k33_remnant_connected G hKK' hcQ'
    have hdegSh3 : ∀ a ∈ sh3, degIn G P' a = 2 := fun a ha => by
      have hnbr : nbrsIn G P' a = sh2 := by
        ext y; simp only [mem_nbrsIn, ← hshEq, mem_union]
        exact ⟨fun ⟨hy, hay⟩ => hy.resolve_left fun hy3 => hsh3i a ha y hy3 hay, fun hy2 => ⟨Or.inr hy2, hshJoin a ha y hy2⟩⟩
      unfold degIn; rw [hnbr, hsh2c]
    have hFilt3OfComp : ∀ {P : Finset (Fin N)} {sh3' : Finset (Fin N)},
        P ∈ componentsOf G D0 → sh3' ⊆ P →
        (∀ a ∈ sh3', degIn G S0 a = 2 ∧ degIn G V a = 4) →
        (∀ b ∈ P \ sh3', degIn G S0 b = 1 ∧ degIn G V b = 4) →
        sh3' = P.filter (fun x => degIn G D0 x = 2) := by
      intro P sh3' _ hsub h3d h2d
      ext x; simp only [mem_filter]
      constructor
      · intro hx; refine ⟨hsub hx, ?_⟩
        have hsp := degIn_split_sdiff G hSt0.1 x; have := h3d x hx; unfold D0; omega
      · rintro ⟨hxP, hx2⟩
        by_contra hnot
        have hsp := degIn_split_sdiff G hSt0.1 x; have := h2d x (mem_sdiff.mpr ⟨hxP, hnot⟩); unfold D0 at hx2; omega
    have hCurFilt : Pcur ≠ Q0 → Acur = Pcur.filter (fun x => degIn G D0 x = 2) := fun hPne => by
      rcases hCur with ⟨h0, _⟩ | ⟨_, _, _, hQpe, hAB, _, _, _, _, _, _, _, hAd2, hBd1, _, _⟩
      · exact (hPne h0).elim
      · apply hFilt3OfComp (hVisComp Pcur hPvis) (hAB ▸ subset_union_left)
        · intro a ha; exact ⟨hAd2 a ha, (hQcurDeg a (hQpe ▸ mem_insert_of_mem (hAB ▸ mem_union_left Bcur ha))).1⟩
        · intro b hb
          have hbB : b ∈ Bcur := (mem_union.mp (hAB.symm ▸ (mem_sdiff.mp hb).1)).resolve_left (mem_sdiff.mp hb).2
          exact ⟨hBd1 b hbB, (hQcurDeg b (hQpe ▸ mem_insert_of_mem (hAB ▸ mem_union_right Acur hbB))).1⟩
    by_cases hMeetCur : (P' ∩ Qcur.erase v).Nonempty
    · obtain ⟨z0, hz0⟩ := hMeetCur
      have ⟨hz0P', hz0Q⟩ := mem_inter.mp hz0
      have hQremSub : Qcur.erase v ⊆ (V \ S).erase v := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, hQcurD (mem_erase.mp hx).2⟩
      have hQremCl : ∀ x ∈ Qcur.erase v, ∀ y ∈ (V \ S).erase v, G.Adj x y → y ∈ Qcur.erase v :=
        fun x hx y hy hxy => mem_erase.mpr ⟨(mem_erase.mp hy).1, hQcurCl x (mem_erase.mp hx).2 y (mem_of_mem_erase hy) hxy⟩
      have hP'eqCur : P' = Qcur.erase v :=
        comp_eq_of_closed_conn G hP'subD hQremSub hP'clD hQremCl hP'conn (k33_remnant_connected G hKcur hvQ) hz0P' hz0Q
      rcases hCur with ⟨hP0, _, hQ0e, _, _, _, _, _⟩ | ⟨hPne, p, _, hQpe, hAB, hDisjAB, hAc, _, _, _, hJoinAB, hpJoinA, hAd2, _, _, _⟩
      · have hvA0 : v ∈ A0 := by simpa [hP0] using hvProp
        have hsh3_B0 : sh3 = B0 := eq_of_subset_of_card_le (fun x hx => by
          have hxQ0 : x ∈ Q0.erase v := hQ0e ▸ hP'eqCur ▸ hshEq ▸ mem_union_left sh2 hx
          rcases mem_union.mp (hAB0.symm ▸ (mem_erase.mp hxQ0).2) with hxA | hxB
          · exfalso
            have h3 : 3 ≤ degIn G P' x := hB0c ▸ card_le_card fun b hb =>
              (mem_nbrsIn G).mpr ⟨hP'eqCur.symm ▸ hQ0e ▸ mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp hDisj0 hvA0 (e ▸ hb), hAB0 ▸ mem_union_right A0 hb⟩, hJoin0 x hxA b hb⟩
            have := hdegSh3 x hx; omega
          · exact hxB) (by rw [hB0c, hsh3c])
        have hP'notComp : P' ∉ componentsOf G D0 := fun hm => by
          have hP'card : P'.card = 5 := by rw [← hshEq, card_union_of_disjoint hshDisj, hsh3c, hsh2c]
          have hP'neQ0 : P' ≠ Q0 := fun e => by have := hK0.2.1; rw [← e] at this; omega
          have hpw := (componentsOf_spec G D0).2.1
          obtain ⟨i, hi, hPi⟩ := List.getElem_of_mem hm
          obtain ⟨j, hj, hQj⟩ := List.getElem_of_mem hQ0comp
          have hij : i ≠ j := fun e => by subst e; exact hP'neQ0 (hPi.symm.trans hQj)
          have hdisj : Disjoint P' Q0 := by
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact hPi ▸ hQj ▸ List.pairwise_iff_getElem.mp hpw i j hi hj hlt
            · exact (hPi ▸ hQj ▸ List.pairwise_iff_getElem.mp hpw j i hj hi hgt).symm
          obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B0.card)
          exact Finset.disjoint_left.mp hdisj (hshEq ▸ mem_union_left sh2 (hsh3_B0.symm ▸ hb0)) (hAB0 ▸ mem_union_right A0 hb0)
        exact ⟨Q', hQ'mem, hcQ', hcS0, Pcur, hVisComp Pcur hPvis, Or.inl ⟨hPvis, Or.inr hP'notComp⟩, sh3,
          hP0.symm ▸ hsh3_B0.symm ▸ (hAB0 ▸ subset_union_right),
          hsh3c, fun _ => hsh3_B0, fun h => (h hP0).elim, hcNbrV, hvNotSh3⟩
      · have hvB : v ∈ Bcur := by simpa [hPne] using hvProp
        have hsh3_A : sh3 = Acur := eq_of_subset_of_card_le (fun x hx => by
          have hxQ : x ∈ insert p Pcur := hQpe ▸ (mem_erase.mp (hP'eqCur ▸ hshEq ▸ mem_union_left sh2 hx)).2
          rcases mem_insert.mp hxQ with rfl | hxP
          · exfalso
            have h3 : 3 ≤ degIn G P' x := hAc ▸ card_le_card fun a ha =>
              (mem_nbrsIn G).mpr ⟨hP'eqCur.symm ▸ mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp hDisjAB (e ▸ ha) hvB, hQpe ▸ mem_insert_of_mem (hAB ▸ mem_union_left Bcur ha)⟩, hpJoinA a ha⟩
            have := hdegSh3 x hx; omega
          · rcases mem_union.mp (hAB.symm ▸ hxP) with hxA | hxB
            · exact hxA
            · exfalso
              have h3 : 3 ≤ degIn G P' x := hAc ▸ card_le_card fun a ha =>
                (mem_nbrsIn G).mpr ⟨hP'eqCur.symm ▸ mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp hDisjAB (e ▸ ha) hvB, hQpe ▸ mem_insert_of_mem (hAB ▸ mem_union_left Bcur ha)⟩, (hJoinAB a ha x hxB).symm⟩
              have := hdegSh3 x hx; omega) (by rw [hAc, hsh3c])
        have hP'notComp : P' ∉ componentsOf G D0 := fun hm => by
          have hpP' : p ∈ P' := hP'eqCur.symm ▸ mem_erase.mpr ⟨fun e => by
            have := (mem_sdiff.mp hvD0).2 (e ▸ hIns (by assumption))
            exact this, hQpe ▸ mem_insert_self p Pcur⟩
          exact (mem_sdiff.mp (((componentsOf_spec G D0).1 P' hm).1 hpP')).2 (hIns (by assumption))
        exact ⟨Q', hQ'mem, hcQ', hcS0, Pcur, hVisComp Pcur hPvis, Or.inl ⟨hPvis, Or.inr hP'notComp⟩, sh3,
          hsh3_A.symm ▸ (hAB ▸ subset_union_left),
          hsh3c, fun h => (hPne h).elim, fun _ => ⟨hsh3_A.trans (hCurFilt hPne), fun a ha => hAd2 a (hsh3_A ▸ ha)⟩, hcNbrV, hvNotSh3⟩
    by_cases hMeetOld : ∃ P_old ∈ visited, P_old ≠ Pcur ∧ ∃ R, OldRem S P_old R ∧ (P' ∩ R).Nonempty
    · obtain ⟨P_old, hPoVis, _, R, ⟨sh3o, sh2o, hReq, hDo, h3o, h2o, h3oP, hoSub, hJoinO, hClO, hO0, hOne⟩, ⟨z0, hz0⟩⟩ := hMeetOld
      have ⟨hz0P', hz0o⟩ := mem_inter.mp hz0
      have hvNotR : v ∉ R := fun hvR => by
        have hQsub : Qcur ⊆ R := fun y hy => by
          have hstay : ∀ {u w}, ReachIn G Qcur u w → u ∈ R → w ∈ R := by
            intro u w hr; induction hr with | refl => exact id | step _ hw hadj ih => intro hu; exact hClO _ (ih hu) _ (hQcurD hw) hadj
          exact hstay (hQcurConn v hvQ y hy) hvR
        have := card_le_card hQsub; rw [hReq, card_union_of_disjoint hDo, hKcur.2.1] at this; omega
      have hoSub' : R ⊆ (V \ S).erase v := fun x hx => mem_erase.mpr ⟨fun e => hvNotR (e ▸ hx), hoSub hx⟩
      have hoCl' : ∀ x ∈ R, ∀ y ∈ (V \ S).erase v, G.Adj x y → y ∈ R := fun x hx y hy hxy => hClO x hx y (mem_of_mem_erase hy) hxy
      have hoConn : ∀ x ∈ R, ∀ y ∈ R, ReachIn G R x y := fun x hx y hy => by
        obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < sh3o.card)
        obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < sh2o.card)
        have hto : ∀ u ∈ R, ReachIn G R a0 u := fun u hu => by
          rcases mem_union.mp (hReq ▸ hu) with hu3 | hu2
          · exact ReachIn.step (ReachIn.step (ReachIn.refl (hReq.symm ▸ mem_union_left _ ha0)) (hReq.symm ▸ mem_union_right _ hb0) (hJoinO a0 ha0 b0 hb0)) hu (hJoinO u hu3 b0 hb0).symm
          · exact ReachIn.step (ReachIn.refl (hReq.symm ▸ mem_union_left _ ha0)) hu (hJoinO a0 ha0 u hu2)
        exact reachIn_trans (reachIn_symm (hto x hx)) (hto y hy)
      have hP'eqR : P' = R := comp_eq_of_closed_conn G hP'subD hoSub' hP'clD hoCl' hP'conn hoConn hz0P' hz0o
      have hsh3_eq_o : sh3 = sh3o := eq_of_subset_of_card_le (fun x hx => by
        rcases mem_union.mp (hReq ▸ hP'eqR ▸ hshEq ▸ mem_union_left sh2 hx) with hx3 | hx2
        · exact hx3
        · exfalso
          have h3 : 3 ≤ degIn G P' x := h3o ▸ card_le_card fun a ha =>
            (mem_nbrsIn G).mpr ⟨hP'eqR.symm ▸ hReq.symm ▸ mem_union_left sh2o ha, (hJoinO a ha x hx2).symm⟩
          have := hdegSh3 x hx; omega) (by rw [h3o, hsh3c])
      have hP'skip : P' ∈ visited ∨ P' ∉ componentsOf G D0 := by
        by_cases hEqPo : P' = P_old
        · exact Or.inl (hEqPo ▸ hPoVis)
        · right; intro hm
          have hPoComp := hVisComp P_old hPoVis
          have hpw := (componentsOf_spec G D0).2.1
          obtain ⟨i, hi, hPi⟩ := List.getElem_of_mem hm
          obtain ⟨j, hj, hPj⟩ := List.getElem_of_mem hPoComp
          have hij : i ≠ j := fun e => by subst e; exact hEqPo (hPi.symm.trans hPj)
          have hdisj : Disjoint P' P_old := by
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact hPi ▸ hPj ▸ List.pairwise_iff_getElem.mp hpw i j hi hj hlt
            · exact (hPi ▸ hPj ▸ List.pairwise_iff_getElem.mp hpw j i hj hi hgt).symm
          obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < sh3o.card)
          exact Finset.disjoint_left.mp hdisj (hP'eqR.symm ▸ hReq.symm ▸ mem_union_left sh2o ha0) (h3oP ha0)
      exact ⟨Q', hQ'mem, hcQ', hcS0, P_old, hVisComp P_old hPoVis, Or.inl ⟨hPoVis, hP'skip⟩, sh3, hsh3_eq_o.symm ▸ h3oP, hsh3c,
        fun h => hsh3_eq_o.trans (hO0 h),
        fun hNe => ⟨hsh3_eq_o.trans (hOne hNe).1, fun a ha => (hOne hNe).2 a (hsh3_eq_o ▸ ha)⟩, hcNbrV, hvNotSh3⟩
    have hP'subD0 : P' ⊆ D0 := fun x hx => by
      have hxD : x ∈ V \ S := mem_of_mem_erase (hP'subD hx)
      by_cases hxS0 : x ∈ S0
      · exfalso
        have hxIns : x ∈ ins := by
          by_contra hni; exact (mem_sdiff.mp hxD).2 (hSeq ▸ mem_union_left _ (mem_sdiff.mpr ⟨hxS0, hni⟩))
        rcases hInsCov x hxIns with hxQ | ⟨Po, hPoV, hPoNe, R, hOR, hxR⟩
        · exact hMeetCur ⟨x, mem_inter.mpr ⟨hx, mem_erase.mpr ⟨(mem_erase.mp (hP'subD hx)).1, hxQ⟩⟩⟩
        · exact hMeetOld ⟨Po, hPoV, hPoNe, R, hOR, ⟨x, mem_inter.mpr ⟨hx, hxR⟩⟩⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hxD).1, hxS0⟩
    have hP'disjDep : Disjoint P' dep := Finset.disjoint_left.mpr fun x hxP' hxDep =>
      (mem_sdiff.mp (mem_of_mem_erase (hP'subD hxP'))).2 (hSeq ▸ mem_union_right _ hxDep)
    have hP'clD0 : ∀ x ∈ P', ∀ y ∈ D0, G.Adj x y → y ∈ P' := fun x hx y hy hxy => by
      by_cases hyDep : y ∈ dep
      · exfalso
        rcases hDepNbr y hyDep x (mem_of_mem_erase (hP'subD hx)) hxy.symm with hxQ | ⟨Po, hPoV, hPoNe, R, hOR, hxR⟩
        · exact hMeetCur ⟨x, mem_inter.mpr ⟨hx, mem_erase.mpr ⟨(mem_erase.mp (hP'subD hx)).1, hxQ⟩⟩⟩
        · exact hMeetOld ⟨Po, hPoV, hPoNe, R, hOR, ⟨x, mem_inter.mpr ⟨hx, hxR⟩⟩⟩
      · by_cases hyv : y = v
        · exfalso; subst y
          have hxQ : x ∈ Qcur := hQcurCl v hvQ x (mem_of_mem_erase (hP'subD hx)) hxy.symm
          exact hMeetCur ⟨x, mem_inter.mpr ⟨hx, mem_erase.mpr ⟨(mem_erase.mp (hP'subD hx)).1, hxQ⟩⟩⟩
        · have hyD : y ∈ (V \ S).erase v := mem_erase.mpr ⟨hyv, mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun hyS => by
            rw [hSeq] at hyS
            rcases mem_union.mp hyS with h1 | h2
            · exact (mem_sdiff.mp hy).2 (mem_sdiff.mp h1).1
            · exact hyDep h2⟩⟩
          exact hP'clD x hx y hyD hxy
    have hP'card5 : P'.card = 5 := by rw [← hshEq, card_union_of_disjoint hshDisj, hsh3c, hsh2c]
    have hP'ne : P'.Nonempty := card_pos.mp (by omega)
    have hP'comp : P' ∈ componentsOf G D0 := mem_componentsOf_of_closed_conn' G hP'subD0 hP'ne hP'clD0 hP'conn
    have hP'neQ0 : P' ≠ Q0 := fun e => by have := hK0.2.1; rw [← e] at this; omega
    have hP'notVis : P' ∉ visited := fun hP'vis => by
      by_cases hEqCur : P' = Pcur
      · rcases hCur with ⟨h0, _⟩ | ⟨_, _, _, hQpe, _, _, _, _, _, _, _, _, _, _, _, _⟩
        · exact hP'neQ0 (hEqCur.trans h0)
        · obtain ⟨z0, hz0⟩ := hP'ne
          exact hMeetCur ⟨z0, mem_inter.mpr ⟨hz0, mem_erase.mpr ⟨fun e => hvNotP' (e ▸ hz0), hQpe ▸ mem_insert_of_mem (hEqCur ▸ hz0)⟩⟩⟩
      · obtain ⟨R, hOR⟩ := hOldRem P' hP'vis hEqCur
        have hOR' : OldRem S P' R := hOR
        obtain ⟨sh3o, _, hReq, _, h3o, _, h3oP, _, _, _, _, _⟩ := hOR
        obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < sh3o.card)
        exact hMeetOld ⟨P', hP'vis, hEqCur, R, hOR', ⟨a0, mem_inter.mpr ⟨h3oP ha0, hReq.symm ▸ mem_union_left _ ha0⟩⟩⟩
    have hsh3S0 : ∀ a ∈ sh3, degIn G S0 a = 2 := fun a ha => by
      have hsp := degIn_split_sdiff G hSt0.1 a
      have ha4 : degIn G V a = 4 := (hQ'deg a (mem_of_mem_erase (hshEq ▸ mem_union_left sh2 ha))).1
      have haD0 : degIn G D0 a = 2 := by
        have hnbr : nbrsIn G D0 a = nbrsIn G P' a := by
          ext y; simp only [mem_nbrsIn]
          exact ⟨fun ⟨hyD0, hay⟩ => ⟨hP'clD0 a (hshEq ▸ mem_union_left sh2 ha) y hyD0 hay, hay⟩, fun ⟨hyP', hay⟩ => ⟨hP'subD0 hyP', hay⟩⟩
        unfold degIn; rw [hnbr]; exact hdegSh3 a ha
      unfold D0 at haD0; omega
    have hsh2S0 : ∀ b ∈ sh2, degIn G S0 b = 1 := fun b hb => by
      have hsp := degIn_split_sdiff G hSt0.1 b
      have hb4 : degIn G V b = 4 := (hQ'deg b (mem_of_mem_erase (hshEq ▸ mem_union_right sh3 hb))).1
      have hbD0 : degIn G D0 b = 3 := by
        have hnbr : nbrsIn G D0 b = sh3 := by
          ext y; simp only [mem_nbrsIn]
          constructor
          · rintro ⟨hyD0, hby⟩
            have hyP' := hP'clD0 b (hshEq ▸ mem_union_right sh3 hb) y hyD0 hby
            exact (mem_union.mp (hshEq.symm ▸ hyP')).resolve_right fun hy2 => hsh2i b hb y hy2 hby
          · intro hy3; exact ⟨hP'subD0 (hshEq ▸ mem_union_left sh2 hy3), (hshJoin y hy3 b hb).symm⟩
        unfold degIn; rw [hnbr, hsh3c]
      unfold D0 at hbD0; omega
    have hsh3Filt : sh3 = P'.filter (fun x => degIn G D0 x = 2) :=
      hFilt3OfComp hP'comp (hshEq ▸ subset_union_left)
        (fun a ha => ⟨hsh3S0 a ha, (hQ'deg a (mem_of_mem_erase (hshEq ▸ mem_union_left sh2 ha))).1⟩)
        (fun b hb => by
          have hb2 : b ∈ sh2 := (mem_union.mp (hshEq.symm ▸ (mem_sdiff.mp hb).1)).resolve_left (mem_sdiff.mp hb).2
          exact ⟨hsh2S0 b hb2, (hQ'deg b (mem_of_mem_erase (hshEq ▸ mem_union_right sh3 hb2))).1⟩)
    have hOldRemLift : ∀ Po ∈ visited, Po ≠ Pcur → ∀ R, OldRem S Po R → OldRem S' Po R := by
      intro Po hPoV hPoNe R hOR
      have hOR_save : OldRem S Po R := hOR
      obtain ⟨sh3o, sh2o, hReq, hDo, h3o, h2o, h3oP, hoSub, hJoinO, hClO, hO0, hOne⟩ := hOR
      have hvNotR : v ∉ R := fun hvR => by
        have hQsub : Qcur ⊆ R := fun y hy => by
          have hstay : ∀ {u w}, ReachIn G Qcur u w → u ∈ R → w ∈ R := by
            intro u w hr; induction hr with | refl => exact id | step _ hw hadj ih => intro hu; exact hClO _ (ih hu) _ (hQcurD hw) hadj
          exact hstay (hQcurConn v hvQ y hy) hvR
        have := card_le_card hQsub; rw [hReq, card_union_of_disjoint hDo, hKcur.2.1] at this; omega
      have hSub' : R ⊆ V \ S' := fun x hx => by rw [hD'eq]; exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hvNotR (e ▸ hx), hoSub hx⟩)
      have hCl' : ∀ x ∈ R, ∀ y ∈ V \ S', G.Adj x y → y ∈ R := fun x hx y hy hxy => by
        rcases mem_insert.mp (by rw [← hD'eq]; exact hy) with rfl | hyE
        · exfalso
          have hxQ' : x ∈ Q' := hQ'cl y hcQ' x (hSub' hx) hxy.symm
          have hxc : x ≠ y := fun e => (mem_sdiff.mp (hoSub hx)).2 (e ▸ hcS)
          exact hMeetOld ⟨Po, hPoV, hPoNe, R, hOR_save, ⟨x, mem_inter.mpr ⟨mem_erase.mpr ⟨hxc, hxQ'⟩, hx⟩⟩⟩
        · exact hClO x hx y (mem_of_mem_erase hyE) hxy
      exact ⟨sh3o, sh2o, hReq, hDo, h3o, h2o, h3oP, hSub', hJoinO, hCl', hO0, hOne⟩
    have hCurRem : OldRem S' Pcur (Qcur.erase v) := by
      have hSub' : Qcur.erase v ⊆ V \ S' := fun x hx => by rw [hD'eq]; exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hx).1, hQcurD (mem_erase.mp hx).2⟩)
      have hCl' : ∀ x ∈ Qcur.erase v, ∀ y ∈ V \ S', G.Adj x y → y ∈ Qcur.erase v := fun x hx y hy hxy => by
        rcases mem_insert.mp (by rw [← hD'eq]; exact hy) with rfl | hyE
        · exfalso
          have hxQ' : x ∈ Q' := hQ'cl y hcQ' x (hSub' hx) hxy.symm
          have hxc : x ≠ y := fun e => (mem_sdiff.mp (hQcurD (mem_of_mem_erase hx))).2 (e ▸ hcS)
          exact hMeetCur ⟨x, mem_inter.mpr ⟨mem_erase.mpr ⟨hxc, hxQ'⟩, hx⟩⟩
        · exact mem_erase.mpr ⟨(mem_erase.mp hyE).1, hQcurCl x (mem_of_mem_erase hx) y (mem_of_mem_erase hyE) hxy⟩
      rcases hCur with ⟨rfl, _, rfl, _, _, _, _, _⟩ | ⟨hPne, p, hpIns, hQpe, hAB, hDisjAB, hAc, hBc, _, _, hJoinAB, hpJoinA, hAd2, _, _, _⟩
      · have hvA0 : v ∈ A0 := by simpa using hvProp
        refine ⟨B0, A0.erase v, ?_, Disjoint.mono_right (erase_subset _ _) hDisj0.symm, hB0c,
          by rw [card_erase_of_mem hvA0, hA0c], hAB0 ▸ subset_union_right, hSub',
          fun b hb a ha => (hJoin0 a (mem_of_mem_erase ha) b hb).symm, hCl', fun _ => rfl, fun h => (h rfl).elim⟩
        ext x; simp only [mem_erase, mem_union, ← hAB0]
        by_cases hxv : x = v
        · subst x; simp [Finset.disjoint_left.mp hDisj0 hvA0]
        · simp [hxv, or_comm]
      · have hvB : v ∈ Bcur := by simpa [hPne] using hvProp
        have hpNotB : p ∉ Bcur := fun hpB =>
          (mem_sdiff.mp (((componentsOf_spec G D0).1 Pcur (hVisComp Pcur hPvis)).1 (hAB ▸ mem_union_right Acur hpB))).2 (hIns hpIns)
        have hpeq : Qcur.erase v = Acur ∪ insert p (Bcur.erase v) := by
          ext x; simp only [hQpe, mem_erase, mem_insert, mem_union, ← hAB]
          by_cases hxv : x = v
          · subst x; simp [Finset.disjoint_right.mp hDisjAB hvB, show v ≠ p from fun e => hpNotB (e ▸ hvB)]
          · simp [hxv]; tauto
        refine ⟨Acur, insert p (Bcur.erase v), hpeq,
          Finset.disjoint_right.mpr fun x hx => by
            rcases mem_insert.mp hx with rfl | hxB
            · intro hpA; exact (mem_sdiff.mp (((componentsOf_spec G D0).1 Pcur (hVisComp Pcur hPvis)).1 (hAB ▸ mem_union_left Bcur hpA))).2 (hIns hpIns)
            · exact Finset.disjoint_right.mp hDisjAB (mem_of_mem_erase hxB),
          hAc, by rw [card_insert_of_notMem (fun h => hpNotB (mem_of_mem_erase h)), card_erase_of_mem hvB, hBc],
          hAB ▸ subset_union_left, hSub', fun a ha b hb => by
            rcases mem_insert.mp hb with rfl | hb'
            · exact (hpJoinA a ha).symm
            · exact hJoinAB a ha b (mem_of_mem_erase hb'),
          hCl', fun h => (hPne h).elim, fun _ => ⟨hCurFilt hPne, hAd2⟩⟩
    have hS'eq : S' = (S0 \ insert c ins) ∪ insert v dep := by
      ext x; simp only [S', hSeq, mem_insert, mem_erase, mem_union, mem_sdiff]
      by_cases hxv : x = v
      · subst x; simp
      · by_cases hxc : x = c
        · subst x; simp [hxv, show c ∉ dep from fun h => (mem_sdiff.mp (hDep h)).2 hcS0]
        · simp [hxv, hxc]
    refine ⟨Q', hQ'mem, hcQ', hcS0, P', hP'comp, Or.inr ⟨rfl, sh3, sh2, hP'notVis, hshEq, hshDisj, hsh3c, hsh2c, hsh3i, hsh2i, hcJoin3, ?_⟩, sh3, hshEq ▸ subset_union_left, hsh3c,
      fun h => (hP'neQ0 h).elim, fun _ => ⟨hsh3Filt, hsh3S0⟩, hcNbrV, hvNotSh3⟩
    rw [hQ'eqIns]
    refine ⟨hSt', hQ'eqIns ▸ hQ'mem, mem_insert_self P' visited, fun P hP => by
        rcases mem_insert.mp hP with rfl | hP'; exact hP'comp; exact hVisComp P hP',
      insert_subset hcS0 hIns, insert_subset hvD0 hDep,
      fun x hx => by rcases mem_insert.mp hx with rfl | hx'; exact hcDeg4; exact hIns4 x hx',
      fun x hx => by rcases mem_insert.mp hx with rfl | hx'; exact hvDeg4; exact hDep4 x hx',
      hS'eq, fun K hK => ?_, fun Po hPo hPoNe => ?_, fun q hq => ?_, fun d hd' z hz hdz => ?_, Or.inr ?_⟩
    · by_cases hcK : c ∈ K
      · left
        have hEqKQ : K = Q' := by
          by_contra hne
          have hdisj : Disjoint K Q' := by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hK
            obtain ⟨j, hj, hQj⟩ := List.getElem_of_mem hQ'mem
            have hij : i ≠ j := fun e => by subst e; exact hne hQj
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact hQj ▸ List.pairwise_iff_getElem.mp hks'.2.2.1 i j hi hj hlt
            · exact (hQj ▸ List.pairwise_iff_getElem.mp hks'.2.2.1 j i hj hi hgt).symm
          exact Finset.disjoint_left.mp hdisj hcK hcQ'
        exact hEqKQ.trans hQ'eqIns
      · right
        have ⟨hKm, hKne⟩ := hOldK K hK hcK
        rcases hKcls K hKm with rfl | ⟨hK0m, hK0ne, hKnv⟩
        · exact (hKne rfl).elim
        · exact ⟨hK0m, hK0ne, fun h => by
            rcases mem_insert.mp h with hEqP | h'
            · have := (hks0.1 K hK0m).2.2.1.2.1; rw [hEqP] at this; omega
            · exact hKnv h'⟩
    · have hPoV : Po ∈ visited := (mem_insert.mp hPo).resolve_left hPoNe
      by_cases hEq : Po = Pcur
      · subst hEq; exact ⟨Qcur.erase v, hCurRem⟩
      · obtain ⟨R, hOR⟩ := hOldRem Po hPoV hEq; exact ⟨R, hOldRemLift Po hPoV hEq R hOR⟩
    · rcases mem_insert.mp hq with hqc | hq'
      · exact Or.inl (hqc ▸ mem_insert_self c P')
      · rcases hInsCov q hq' with hqQ | ⟨Po, hPoV, hPoNe, R, hOR, hqR⟩
        · right; refine ⟨Pcur, mem_insert_of_mem hPvis, fun e => hP'notVis (e ▸ hPvis), Qcur.erase v, hCurRem,
            mem_erase.mpr ⟨fun e => (mem_sdiff.mp hvD0).2 (e ▸ hIns hq'), hqQ⟩⟩
        · right; refine ⟨Po, mem_insert_of_mem hPoV, fun e => hP'notVis (e ▸ hPoV), R, hOldRemLift Po hPoV hPoNe R hOR, hqR⟩
    · rcases mem_insert.mp (by rw [← hD'eq]; exact hz) with hzc | hzE
      · exact Or.inl (hzc ▸ mem_insert_self c P')
      · rcases mem_insert.mp hd' with hdv | hdOld
        · rw [hdv] at hdz
          right; refine ⟨Pcur, mem_insert_of_mem hPvis, fun e => hP'notVis (e ▸ hPvis), Qcur.erase v, hCurRem,
            mem_erase.mpr ⟨(mem_erase.mp hzE).1, hQcurCl v hvQ z (mem_of_mem_erase hzE) hdz⟩⟩
        · rcases hDepNbr d hdOld z (mem_of_mem_erase hzE) hdz with hzQ | ⟨Po, hPoV, hPoNe, R, hOR, hzR⟩
          · right; refine ⟨Pcur, mem_insert_of_mem hPvis, fun e => hP'notVis (e ▸ hPvis), Qcur.erase v, hCurRem,
              mem_erase.mpr ⟨(mem_erase.mp hzE).1, hzQ⟩⟩
          · right; refine ⟨Po, mem_insert_of_mem hPoV, fun e => hP'notVis (e ▸ hPoV), R, hOldRemLift Po hPoV hPoNe R hOR, hzR⟩
    · refine ⟨hP'neQ0, c, mem_insert_self c ins, rfl, hshEq, hshDisj, hsh3c, hsh2c, hsh3i, hsh2i, hshJoin, hcJoin3,
        hsh3S0, hsh2S0, fun x hx => by rw [hD'eq]; exact mem_insert_of_mem (hP'subD hx),
        Finset.disjoint_right.mpr fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'; exact hvNotP'; exact Finset.disjoint_right.mp hP'disjDep hx'⟩
  -- ==================== COUNTING CONTRADICTION FOR ANY CLOSED `R` ====================
  have hClosedContra : ∀ (R : Finset (Finset (Fin N))),
      R ⊆ (componentsOf G D0).toFinset → Q0 ∈ R →
      (∀ P ∈ R, ∃ S Qcur Acur Bcur visited ins dep,
        BranchInv S Qcur P Acur Bcur visited ins dep ∧
        ∀ v ∈ (if P = Q0 then A0 else Bcur),
          ∃ c ∈ S0, ∃ P' ∈ R,
            ∃ sh3 : Finset (Fin N), sh3 ⊆ P' ∧ sh3.card = 3 ∧
              (P' = Q0 → sh3 = B0) ∧
              (P' ≠ Q0 → sh3 = P'.filter (fun x => degIn G D0 x = 2) ∧ ∀ a ∈ sh3, degIn G S0 a = 2) ∧
              nbrsIn G V c = insert v sh3 ∧ v ∉ sh3) →
      False := by
    intro R hRsub hQ0R hRwit
    let propDeps (P : Finset (Fin N)) : Finset (Fin N) :=
      if hP : P ∈ R then
        if P = Q0 then A0 else (hRwit P hP).choose_spec.choose_spec.choose_spec.choose
      else ∅
    have hPropSpec : ∀ P ∈ R, propDeps P ⊆ P ∧ (if P = Q0 then (propDeps P).card = 3 else (propDeps P).card = 2) ∧
        ∀ v ∈ propDeps P, ∃ c ∈ S0, ∃ P' ∈ R,
          (∃ sh3 : Finset (Fin N), sh3 ⊆ P' ∧ sh3.card = 3 ∧
            (P' = Q0 → sh3 = B0) ∧
            (P' ≠ Q0 → sh3 = P'.filter (fun x => degIn G D0 x = 2) ∧ ∀ a ∈ sh3, degIn G S0 a = 2) ∧
            nbrsIn G V c = insert v sh3 ∧ v ∉ sh3) := by
      intro P hP
      have hSpec := (hRwit P hP).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      set Bcur := (hRwit P hP).choose_spec.choose_spec.choose_spec.choose
      have hInv := hSpec.1
      have hpdEq : propDeps P = if P = Q0 then A0 else Bcur := by simp only [propDeps, dite_eq_left hP]; rfl
      refine ⟨?_, ?_, fun v hv => hSpec.2 v (hpdEq ▸ hv)⟩
      · rw [hpdEq]; split_ifs with h0
        · subst h0; exact hAB0 ▸ subset_union_left
        · rcases hInv.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨h0', _⟩ | ⟨_, _, _, _, hAB, _⟩
          · exact (h0 h0').elim
          · exact hAB ▸ subset_union_right
      · rw [hpdEq]; split_ifs with h0
        · exact hA0c
        · rcases hInv.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨h0', _⟩ | ⟨_, _, _, _, _, _, _, hBc, _⟩
          · exact (h0 h0').elim
          · exact hBc
    have hDisjR : Set.PairwiseDisjoint (↑R : Set (Finset (Fin N))) propDeps := by
      intro P1 hP1 P2 hP2 hne
      have hpw := (componentsOf_spec G D0).2.1
      obtain ⟨i, hi, hPi⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hRsub hP1))
      obtain ⟨j, hj, hPj⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hRsub hP2))
      have hij : i ≠ j := fun e => by subst e; exact hne (hPi.symm.trans hPj)
      have hDisjP : Disjoint P1 P2 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hPi ▸ hPj ▸ List.pairwise_iff_getElem.mp hpw i j hi hj hlt
        · exact (hPi ▸ hPj ▸ List.pairwise_iff_getElem.mp hpw j i hj hi hgt).symm
      exact Disjoint.mono (hPropSpec P1 hP1).1 (hPropSpec P2 hP2).1 hDisjP
    set Dom := R.biUnion propDeps
    have hDomCard : Dom.card = 3 + 2 * (R.card - 1) := by
      rw [card_biUnion hDisjR, ← add_sum_erase R _ hQ0R]
      have h1 : (propDeps Q0).card = 3 := by simpa using (hPropSpec Q0 hQ0R).2.1
      have h2 : ∑ P ∈ R.erase Q0, (propDeps P).card = ∑ _P ∈ R.erase Q0, 2 :=
        sum_congr rfl fun P hP => by have := (hPropSpec P (mem_of_mem_erase hP)).2.1; simpa [(mem_erase.mp hP).1] using this
      rw [h1, h2, sum_const, smul_eq_mul, card_erase_of_mem hQ0R, Nat.mul_comm]
    let canonSh3 (P' : Finset (Fin N)) : Finset (Fin N) :=
      if P' = Q0 then B0 else P'.filter (fun x => degIn G D0 x = 2)
    have hMapEx : ∀ v ∈ Dom, ∃ P' ∈ R, ∃ c ∈ S0,
        nbrsIn G V c = insert v (canonSh3 P') ∧ v ∉ canonSh3 P' ∧
        (P' = Q0 → ∀ b ∈ B0, G.Adj c b) ∧
        (P' ≠ Q0 → (canonSh3 P').Nonempty ∧ ∀ a ∈ canonSh3 P', degIn G S0 a = 2 ∧ G.Adj c a) := by
      intro v hv
      obtain ⟨P, hPR, hvP⟩ := mem_biUnion.mp hv
      obtain ⟨c, hcS0, P', hP'R, sh3, _, hsh3c, h0, hNe, hNbr, hvNot⟩ := (hPropSpec P hPR).2.2 v hvP
      have hEqSh : sh3 = canonSh3 P' := by
        unfold canonSh3; split_ifs with hEq; exact h0 hEq; exact (hNe hEq).1
      refine ⟨P', hP'R, c, hcS0, hEqSh ▸ hNbr, hEqSh ▸ hvNot, fun hEq b hb => ?_, fun hNe' => ?_⟩
      · exact ((mem_nbrsIn G).mp (by rw [hNbr, h0 hEq]; exact mem_insert_of_mem hb)).2
      · refine ⟨hEqSh ▸ card_pos.mp (by omega : 0 < sh3.card), fun a ha => ⟨(hNe hNe').2 a (hEqSh.symm ▸ ha), ?_⟩⟩
        exact ((mem_nbrsIn G).mp (by rw [hNbr, hEqSh]; exact mem_insert_of_mem ha)).2
    let allowedC (P' : Finset (Fin N)) : Finset (Fin N) :=
      S0.filter (fun c => ∀ a ∈ canonSh3 P', G.Adj c a)
    let Tgt : Finset (Finset (Fin N) × Fin N) :=
      R.biUnion (fun P' => (allowedC P').image (fun c => (P', c)))
    have hTgtCard : Tgt.card ≤ 1 + 2 * (R.card - 1) := by
      have hle1 : Tgt.card ≤ ∑ P' ∈ R, ((allowedC P').image (fun c => (P', c))).card := card_biUnion_le
      have hle2 : ∑ P' ∈ R, ((allowedC P').image (fun c => (P', c))).card ≤ ∑ P' ∈ R, (allowedC P').card :=
        sum_le_sum fun _ _ => card_image_le
      have hQ0bnd : (allowedC Q0).card ≤ 1 := by
        obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B0.card)
        have hsub : allowedC Q0 ⊆ nbrsIn G S0 b0 := fun c hc => by
          obtain ⟨hcS0, hall⟩ := mem_filter.mp hc
          exact (mem_nbrsIn G).mpr ⟨hcS0, (hall b0 (by simp [canonSh3, hb0])).symm⟩
        have hb01 := (hQ0deg b0 (hAB0 ▸ mem_union_right A0 hb0)).2.2
        exact (card_le_card hsub).trans (by unfold degIn at hb01; omega)
      have hOtherBnd : ∀ P' ∈ R.erase Q0, (allowedC P').card ≤ 2 := fun P' hP' => by
        have hP'R := mem_of_mem_erase hP'
        have hP'ne := (mem_erase.mp hP').1
        obtain ⟨S1, Q1, A1, B1, v1, i1, d1, hI1, _⟩ := hRwit P' hP'R
        rcases hI1.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨h0, _⟩ | ⟨_, _, _, hQ1, hAB1, _, hA1c, _, _, _, _, _, hA1d2, hB1d1, _, _⟩
        · exact (hP'ne h0).elim
        · have hA1eq : A1 = canonSh3 P' := by
            unfold canonSh3; rw [ite_eq_right (fun h => (hP'ne h).elim)]
            have hks1 := k33Comps_spec_fourOre G hOre hDeg5 hI1.1
            have hQ1deg := (hks1.1 Q1 hI1.2.1).2.2.2.1
            ext x; simp only [mem_filter]
            constructor
            · intro hx; refine ⟨hAB1 ▸ mem_union_left B1 hx, ?_⟩
              have hsp := degIn_split_sdiff G hSt0.1 x
              have hx4 := (hQ1deg x (hQ1 ▸ mem_insert_of_mem (hAB1 ▸ mem_union_left B1 hx))).1
              have hx2 := hA1d2 x hx; unfold D0; omega
            · rintro ⟨hxP', hx2⟩
              rcases mem_union.mp (hAB1.symm ▸ hxP') with hxA | hxB
              · exact hxA
              · exfalso
                have hsp := degIn_split_sdiff G hSt0.1 x
                have hx4 := (hQ1deg x (hQ1 ▸ mem_insert_of_mem (hAB1 ▸ mem_union_right A1 hxB))).1
                have hx1 := hB1d1 x hxB; unfold D0 at hx2; omega
          obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A1.card)
          have hsub : allowedC P' ⊆ nbrsIn G S0 a0 := fun c hc => by
            obtain ⟨hcS0, hall⟩ := mem_filter.mp hc
            exact (mem_nbrsIn G).mpr ⟨hcS0, (hall a0 (hA1eq ▸ ha0)).symm⟩
          have ha02 := hA1d2 a0 ha0
          exact (card_le_card hsub).trans (by unfold degIn at ha02; omega)
      calc Tgt.card ≤ ∑ P' ∈ R, (allowedC P').card := hle1.trans hle2
        _ = (allowedC Q0).card + ∑ P' ∈ R.erase Q0, (allowedC P').card := (add_sum_erase R _ hQ0R).symm
        _ ≤ 1 + ∑ _P' ∈ R.erase Q0, 2 := Nat.add_le_add hQ0bnd (sum_le_sum hOtherBnd)
        _ = 1 + 2 * (R.card - 1) := by rw [sum_const, smul_eq_mul, card_erase_of_mem hQ0R, Nat.mul_comm]
    let fMap : Fin N → Finset (Fin N) × Fin N := fun v =>
      if hv : v ∈ Dom then ((hMapEx v hv).choose, (hMapEx v hv).choose_spec.2.choose) else (∅, v)
    have hfMaps : ∀ v ∈ Dom, fMap v ∈ Tgt := fun v hv => by
      have h1 := (hMapEx v hv).choose_spec
      have h2 := h1.2.choose_spec
      simp only [fMap, dite_eq_left hv, Tgt, mem_biUnion, mem_image, allowedC, mem_filter]
      refine ⟨(hMapEx v hv).choose, h1.1, (hMapEx v hv).choose_spec.2.choose, ⟨h2.1, fun a ha => ?_⟩, rfl⟩
      by_cases h0 : (hMapEx v hv).choose = Q0
      · exact h2.2.2.2.1 h0 a (by simpa [canonSh3, h0] using ha)
      · exact ((h2.2.2.2.2 h0).2 a ha).2
    have hfInj : Set.InjOn fMap (↑Dom : Set (Fin N)) := by
      intro v1 hv1 v2 hv2 heq
      have hv1' : v1 ∈ Dom := hv1
      have hv2' : v2 ∈ Dom := hv2
      simp only [fMap, dite_eq_left hv1', dite_eq_left hv2', Prod.mk.injEq] at heq
      obtain ⟨hPeq, hCeq⟩ := heq
      have h1 := (hMapEx v1 hv1').choose_spec.2.choose_spec.2
      have h2 := (hMapEx v2 hv2').choose_spec.2.choose_spec.2
      have hSetEq : insert v1 (canonSh3 (hMapEx v1 hv1').choose) = insert v2 (canonSh3 (hMapEx v1 hv1').choose) := by
        rw [← h1.1, hCeq, h2.1, hPeq]
      exact (mem_insert.mp (hSetEq ▸ mem_insert_self _ _)).resolve_right h1.2.1
    have hCardLe : Dom.card ≤ Tgt.card := card_le_card_of_injOn fMap hfMaps hfInj
    omega
  -- ==================== COMPUTABLE BFS INVARIANT ====================
  let ResOk : ((Fin N → Fin 4) ⊕ Finset (Fin N)) → Prop := fun res =>
    match res with
    | Sum.inl g =>
        IsEqualOn G V 4 g ∨
        ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 2 ≤ (accessibleClasses G V 4 g iS).card
    | Sum.inr S' =>
        CleanState G V s S' ∧ cleanPotA1 G V S' < cleanPotA1 G V S0
  let NodeOk (seen : Finset (Finset (Fin N)))
      (it : Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × Finset (Fin N)) : Prop :=
    it.2.2.1 ∈ seen ∧
    ∃ Acur Bcur visited ins dep,
      BranchInv it.1 it.2.1 it.2.2.1 Acur Bcur visited ins dep ∧
      visited ⊆ seen ∧
      it.2.2.2 = (if it.2.2.1 = Q0 then A0 else Bcur)
  let DoneOk (seen : Finset (Finset (Fin N))) (P : Finset (Fin N)) : Prop :=
    ∃ S Qcur Acur Bcur visited ins dep,
      BranchInv S Qcur P Acur Bcur visited ins dep ∧
      ∀ v ∈ (if P = Q0 then A0 else Bcur),
        ∃ c ∈ S0, ∃ P' ∈ seen,
          ∃ sh3 : Finset (Fin N), sh3 ⊆ P' ∧ sh3.card = 3 ∧
            (P' = Q0 → sh3 = B0) ∧
            (P' ≠ Q0 → sh3 = P'.filter (fun x => degIn G D0 x = 2) ∧ ∀ a ∈ sh3, degIn G S0 a = 2) ∧
            nbrsIn G V c = insert v sh3 ∧ v ∉ sh3
  have hTrySpec : ∀ {S Qcur Pcur Acur Bcur visited ins dep}
      (hInv : BranchInv S Qcur Pcur Acur Bcur visited ins dep)
      (vs : List (Fin N)) (seen : Finset (Finset (Fin N)))
      (acc : List (Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × Finset (Fin N))),
      (∀ v ∈ vs, if Pcur = Q0 then v ∈ A0 else v ∈ Bcur) →
      seen ⊆ (componentsOf G D0).toFinset →
      visited ⊆ seen →
      (∀ it ∈ acc, NodeOk seen it) →
      (acc.map (fun it => it.2.2.1)).Nodup →
      match cleanEpochA1_tryVerts G V S0 S Qcur iS vs seen acc with
      | Sum.inl res => ResOk res
      | Sum.inr (seen', acc') =>
          seen ⊆ seen' ∧
          seen' ⊆ (componentsOf G D0).toFinset ∧
          (∀ it ∈ acc, it ∈ acc') ∧
          (∀ it ∈ acc', NodeOk seen' it) ∧
          (acc'.map (fun it => it.2.2.1)).Nodup ∧
          (∀ it ∈ acc', it ∈ acc ∨ it.2.2.1 ∈ seen' \ seen) ∧
          (∀ P ∈ seen' \ seen, ∃ it ∈ acc', it.2.2.1 = P) ∧
          ∀ v ∈ vs, ∃ c ∈ S0, ∃ P' ∈ seen',
            ∃ sh3 : Finset (Fin N), sh3 ⊆ P' ∧ sh3.card = 3 ∧
              (P' = Q0 → sh3 = B0) ∧
              (P' ≠ Q0 → sh3 = P'.filter (fun x => degIn G D0 x = 2) ∧ ∀ a ∈ sh3, degIn G S0 a = 2) ∧
              nbrsIn G V c = insert v sh3 ∧ v ∉ sh3 := by
    intro S Qcur Pcur Acur Bcur visited ins dep hInv vs
    induction vs with
    | nil =>
        intro seen acc _ hseenSub _ haccOk haccNd
        simp only [cleanEpochA1_tryVerts]
        refine ⟨Subset.rfl, hseenSub, fun _ h => h, haccOk, haccNd, fun _ h => Or.inl h,
          fun _ h => by simp at h, (fun _ h => by cases h)⟩
    | cons v rest ih =>
        intro seen acc hvs hseenSub hvisSub haccOk haccNd
        simp only [cleanEpochA1_tryVerts]
        have hvProp : if Pcur = Q0 then v ∈ A0 else v ∈ Bcur := hvs v List.mem_cons_self
        have hvQ : v ∈ Qcur := by
          rcases hInv.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨rfl, _, rfl, _, _, _, _, _⟩ | ⟨hPne, _, _, rfl, hAB, _⟩
          · simp only [↓reduceIte] at hvProp; exact hAB0 ▸ mem_union_left B0 hvProp
          · simp only [hPne, ↓reduceIte] at hvProp; exact mem_insert_of_mem (hAB ▸ mem_union_right Acur hvProp)
        have hks := k33Comps_spec_fourOre G hOre hDeg5 hInv.1
        obtain ⟨_, hQcurD, _, hQcurDeg, _⟩ := hks.1 Qcur hInv.2.1
        have hvD : v ∈ V \ S := hQcurD hvQ
        have hvS1 : degIn G S v = 1 := (hQcurDeg v hvQ).2.2
        cases hcf : (List.finRange N).find? (fun c => decide (c ∈ S ∧ G.Adj v c)) with
        | none =>
            exfalso
            obtain ⟨c0, hc0⟩ := card_pos.mp (by unfold degIn at hvS1; omega : 0 < (nbrsIn G S v).card)
            have ⟨hc0S, hvc0⟩ := (mem_nbrsIn G).mp hc0
            have hb := List.find?_eq_none.mp hcf c0 (List.mem_finRange c0)
            simp [hc0S, hvc0] at hb
        | some c =>
            dsimp only
            have ⟨hcS, hvc⟩ : c ∈ S ∧ G.Adj v c := by have := List.find?_some hcf; simpa using this
            have hvsol : IsSoloAt G S v c := ⟨hcS, hvc, hvS1⟩
            cases hwf : (List.finRange N).find? (fun w => decide (w ∈ (V \ S).erase v ∧ ¬ G.Adj v w ∧ c ∈ S ∧ G.Adj w c ∧ degIn G S w = 1)) with
            | some w =>
                dsimp only [ResOk]
                have ⟨hwE, hna, hwS, hwc, hw1⟩ : w ∈ (V \ S).erase v ∧ ¬ G.Adj v w ∧ c ∈ S ∧ G.Adj w c ∧ degIn G S w = 1 := by
                  have := List.find?_some hwf; simpa using this
                have hwsol : IsSoloAt G S w c := ⟨hwS, hwc, hw1⟩
                obtain ⟨f, hfsome, hfEq⟩ := balance_fourOre_del_fn_spec G hcard hOre hDeg5 hK4 hInv.1 hvD (Or.inr ⟨Qcur, hInv.2.1, hvQ⟩)
                have hsize : ((V \ S).erase v).card = 3 * s := by
                  rw [card_erase_of_mem hvD, card_sdiff_of_subset hInv.1.1, hcard]; have := hInv.1.2.1; omega
                rw [hfsome]; dsimp only [Option.getD_some]
                exact soloExitFourA1_fn_spec G (iS := iS) hs hOre hDeg5 hInv.1 hvD (mem_of_mem_erase hwE)
                  (mem_erase.mp hwE).1.symm hna hvsol hwsol hsize hfEq
            | none =>
                dsimp only
                have hNoPartner : ∀ w ∈ (V \ S).erase v, ¬ G.Adj v w → ¬ IsSoloAt G S w c := fun w hw hna hwsol => by
                  have hb := List.find?_eq_none.mp hwf w (List.mem_finRange w)
                  simp [hw, hna, hwsol.1, hwsol.2.1, hwsol.2.2] at hb
                set S' := insert v (S.erase c)
                by_cases hdrop : cleanPotA1 G V S' < cleanPotA1 G V S0
                · rw [ite_eq_left hdrop]
                  dsimp only [ResOk]
                  exact ⟨(cleanSwapA1_state G hInv.1 hvD hvsol hNoPartner).1, hdrop⟩
                · rw [ite_eq_right hdrop]
                  obtain ⟨Q', hQ'mem, hcQ', hcS0, P_tgt, hPtComp, hBr, hSh3⟩ :=
                    hStep hInv hvProp hcS hvc hNoPartner hdrop
                  have hSt' := (cleanSwapA1_state G hInv.1 hvD hvsol hNoPartner).1
                  have hks' := k33Comps_spec_fourOre G hOre hDeg5 hSt'
                  cases hQf : (k33Comps G (V \ S')).find? (fun K => decide (c ∈ K)) with
                  | none =>
                      exfalso
                      have hb := List.find?_eq_none.mp hQf Q' hQ'mem
                      simp [hcQ'] at hb
                  | some Q'f =>
                      dsimp only
                      have hQ'fMem : Q'f ∈ k33Comps G (V \ S') := List.mem_of_find?_eq_some hQf
                      have hcQ'f : c ∈ Q'f := by have := List.find?_some hQf; simpa using this
                      have hQ'eq : Q'f = Q' := by
                        by_contra hne
                        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hQ'fMem
                        obtain ⟨j, hj, hQj⟩ := List.getElem_of_mem hQ'mem
                        have hij : i ≠ j := fun e => by subst e; exact hne hQj
                        have hdisj : Disjoint (k33Comps G (V \ S'))[i] Q' := by
                          rcases lt_or_gt_of_ne hij with hlt | hgt
                          · exact hQj ▸ List.pairwise_iff_getElem.mp hks'.2.2.1 i j hi hj hlt
                          · exact (hQj ▸ List.pairwise_iff_getElem.mp hks'.2.2.1 j i hj hi hgt).symm
                        exact Finset.disjoint_left.mp hdisj hcQ'f hcQ'
                      subst Q'f
                      set P' := Q'.erase c
                      by_cases hNew : P' ∈ componentsOf G D0 ∧ P' ∉ seen
                      · rw [ite_eq_left (show Q'.erase c ∈ componentsOf G (V \ S0) ∧ Q'.erase c ∉ seen from hNew)]
                        have hBrNew : P_tgt = P' ∧ ∃ A' B', P' ∉ visited ∧
                            A' ∪ B' = P' ∧ Disjoint A' B' ∧ A'.card = 3 ∧ B'.card = 2 ∧
                            IsIndep G A' ∧ IsIndep G B' ∧ (∀ a ∈ A', G.Adj c a) ∧
                            BranchInv S' Q' P' A' B' (insert P' visited) (insert c ins) (insert v dep) := by
                          rcases hBr with ⟨_, hskip⟩ | h2
                          · exfalso; rcases hskip with h1 | h2
                            · exact hNew.2 (hvisSub h1)
                            · exact h2 hNew.1
                          · exact ⟨h2.1, h2.1 ▸ h2.2⟩
                        obtain ⟨hPtEq, A', B', _, hAB', hDisj', hA'c, hB'c, hA'i, hB'i, hcJoin', hInv'⟩ := hBrNew
                        have hQ'conn : ∀ x ∈ Q', ∀ y ∈ Q', ReachIn G Q' x y :=
                          ((componentsOf_spec G (V \ S')).1 Q' (hks'.1 Q' hQ'mem).1).2.2.2
                        have hbs' := bipartiteShores_spec G hQ'conn
                        have hcNotP' : c ∉ P' := fun hm => (mem_erase.mp hm).1 rfl
                        have hcNotA' : c ∉ A' := fun hm => hcNotP' (hAB' ▸ mem_union_left B' hm)
                        have hcNotB' : c ∉ B' := fun hm => hcNotP' (hAB' ▸ mem_union_right A' hm)
                        have hBipQ' : Disjoint A' (insert c B') ∧ A' ∪ insert c B' = Q' ∧ IsIndep G A' ∧ IsIndep G (insert c B') := by
                          refine ⟨Finset.disjoint_right.mpr fun x hx => by
                              rcases mem_insert.mp hx with rfl | hxB; exact hcNotA'; exact Finset.disjoint_right.mp hDisj' hxB,
                            ?_, hA'i, ?_⟩
                          · ext x; simp only [mem_union, mem_insert]
                            by_cases hxc : x = c
                            · subst x; simp [hcQ']
                            · have : x ∈ Q' ↔ x ∈ P' := by simp [P', mem_erase, hxc]
                              rw [this, ← hAB', mem_union]; simp [hxc]
                          · intro x hx y hy hxy
                            rcases mem_insert.mp hx with hxc | hxB <;> rcases mem_insert.mp hy with hyc | hyB
                            · rw [hxc, hyc] at hxy; exact G.loopless.irrefl _ hxy
                            · subst hxc
                              have hQ'deg := (hks'.1 Q' hQ'mem).2.2.2.1 x hcQ'
                              have hcDeg3 : degIn G (V \ S') x = 3 := hQ'deg.2.1
                              have hsub : insert y A' ⊆ nbrsIn G (V \ S') x := by
                                intro z hz; rcases mem_insert.mp hz with rfl | hzA
                                · exact (mem_nbrsIn G).mpr ⟨(hks'.1 Q' hQ'mem).2.1 (mem_of_mem_erase (hAB' ▸ mem_union_right A' hyB)), hxy⟩
                                · exact (mem_nbrsIn G).mpr ⟨(hks'.1 Q' hQ'mem).2.1 (mem_of_mem_erase (hAB' ▸ mem_union_left B' hzA)), hcJoin' z hzA⟩
                              have := card_le_card hsub
                              rw [card_insert_of_notMem (Finset.disjoint_right.mp hDisj' hyB), hA'c] at this
                              unfold degIn at hcDeg3; omega
                            · subst hyc
                              have hQ'deg := (hks'.1 Q' hQ'mem).2.2.2.1 y hcQ'
                              have hcDeg3 : degIn G (V \ S') y = 3 := hQ'deg.2.1
                              have hsub : insert x A' ⊆ nbrsIn G (V \ S') y := by
                                intro z hz; rcases mem_insert.mp hz with rfl | hzA
                                · exact (mem_nbrsIn G).mpr ⟨(hks'.1 Q' hQ'mem).2.1 (mem_of_mem_erase (hAB' ▸ mem_union_right A' hxB)), hxy.symm⟩
                                · exact (mem_nbrsIn G).mpr ⟨(hks'.1 Q' hQ'mem).2.1 (mem_of_mem_erase (hAB' ▸ mem_union_left B' hzA)), hcJoin' z hzA⟩
                              have := card_le_card hsub
                              rw [card_insert_of_notMem (Finset.disjoint_right.mp hDisj' hxB), hA'c] at this
                              unfold degIn at hcDeg3; omega
                            · exact hB'i x hxB y hyB hxy
                        cases hsh' : bipartiteShores G Q' with
                        | none =>
                            rw [hsh'] at hbs'; exact (hbs' ⟨A', insert c B', hBipQ'⟩).elim
                        | some AB1 =>
                            rcases AB1 with ⟨A1, B1⟩
                            rw [hsh'] at hbs'
                            dsimp only
                            have hB'eq : (if c ∈ A1 then A1.erase c else B1.erase c) = B' := by
                              rcases hbs'.2.2.2.2 A' (insert c B') hBipQ'.1 hBipQ'.2.1 hBipQ'.2.2.1 hBipQ'.2.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                              · rw [ite_eq_right hcNotA', erase_insert hcNotB']
                              · rw [ite_eq_left (mem_insert_self c B'), erase_insert hcNotB']
                            rw [hB'eq]
                            have hP'c5 : P'.card = 5 := by rw [← hAB', card_union_of_disjoint hDisj', hA'c, hB'c]
                            have hP'neQ0 : P' ≠ Q0 := fun e => by have := hK0.2.1; rw [← e] at this; omega
                            set seen1 := insert P' seen
                            have hNodeNew : NodeOk seen1 (S', Q', P', B') :=
                              ⟨mem_insert_self P' seen, A', B', insert P' visited, insert c ins, insert v dep,
                               hInv', insert_subset_insert P' hvisSub, by rw [ite_eq_right hP'neQ0]⟩
                            have hAcc1Ok : ∀ it ∈ (S', Q', P', B') :: acc, NodeOk seen1 it := by
                              intro it hit
                              rcases List.mem_cons.mp hit with rfl | hitA
                              · exact hNodeNew
                              · obtain ⟨hm, A1', B1', vis1, ins1, dep1, hI1, hvis1, hdv1⟩ := haccOk it hitA
                                exact ⟨mem_insert_of_mem hm, A1', B1', vis1, ins1, dep1, hI1, Subset.trans hvis1 (subset_insert P' seen), hdv1⟩
                            have hAcc1Nd : (((S', Q', P', B') :: acc).map (fun it => it.2.2.1)).Nodup := by
                              rw [List.map_cons, List.nodup_cons]
                              refine ⟨fun hm => ?_, haccNd⟩
                              obtain ⟨it, hitA, hEqP⟩ := List.mem_map.mp hm
                              dsimp only at hEqP
                              exact hNew.2 (hEqP ▸ (haccOk it hitA).1)
                            have hih := ih seen1 ((S', Q', P', B') :: acc)
                              (fun u hu => hvs u (List.mem_cons_of_mem v hu))
                              (insert_subset (List.mem_toFinset.mpr hNew.1) hseenSub)
                              (Subset.trans hvisSub (subset_insert P' seen)) hAcc1Ok hAcc1Nd
                            cases hrec : cleanEpochA1_tryVerts G V S0 S Qcur iS rest seen1 ((S', Q', P', B') :: acc) with
                            | inl res => rw [hrec] at hih; exact hih
                            | inr p =>
                                rw [hrec] at hih
                                obtain ⟨hsub1, hsubD0, haccSub, hok', hnd', hsrc, hcov, hallR⟩ := hih
                                refine ⟨Subset.trans (subset_insert P' seen) hsub1, hsubD0,
                                  fun it hit => haccSub it (List.mem_cons_of_mem _ hit),
                                  hok', hnd', fun it hit => ?_, fun Po hPo => ?_, fun u hu => ?_⟩
                                · rcases hsrc it hit with hitC | hnew
                                  · rcases List.mem_cons.mp hitC with rfl | hitA
                                    · exact Or.inr (mem_sdiff.mpr ⟨hsub1 (mem_insert_self P' seen), hNew.2⟩)
                                    · exact Or.inl hitA
                                  · exact Or.inr (mem_sdiff.mpr ⟨(mem_sdiff.mp hnew).1, fun hm => (mem_sdiff.mp hnew).2 (mem_insert_of_mem hm)⟩)
                                · by_cases hEqP : Po = P'
                                  · subst Po
                                    exact ⟨(S', Q', P', B'), haccSub _ List.mem_cons_self, rfl⟩
                                  · exact hcov Po (mem_sdiff.mpr ⟨(mem_sdiff.mp hPo).1, fun hm => by
                                      rcases mem_insert.mp hm with rfl | hmS; exact hEqP rfl; exact (mem_sdiff.mp hPo).2 hmS⟩)
                                · rcases List.mem_cons.mp hu with rfl | huR
                                  · exact ⟨c, hcS0, P_tgt, hPtEq ▸ hsub1 (mem_insert_self P' seen), hSh3⟩
                                  · exact hallR u huR
                      · rw [ite_eq_right (show ¬(Q'.erase c ∈ componentsOf G (V \ S0) ∧ Q'.erase c ∉ seen) from hNew)]
                        have hPtSeen : P_tgt ∈ seen := by
                          rcases hBr with ⟨hPtVis, _⟩ | ⟨hPtEq, _⟩
                          · exact hvisSub hPtVis
                          · rw [hPtEq] at hPtComp ⊢
                            by_contra hnot; exact hNew ⟨hPtComp, hnot⟩
                        have hih := ih seen acc (fun u hu => hvs u (List.mem_cons_of_mem v hu))
                          hseenSub hvisSub haccOk haccNd
                        cases hrec : cleanEpochA1_tryVerts G V S0 S Qcur iS rest seen acc with
                        | inl res => rw [hrec] at hih; exact hih
                        | inr p =>
                            rw [hrec] at hih
                            obtain ⟨hsub1, hsubD0, haccSub, hok', hnd', hsrc, hcov, hallR⟩ := hih
                            refine ⟨hsub1, hsubD0, haccSub, hok', hnd', hsrc, hcov, fun u hu => ?_⟩
                            rcases List.mem_cons.mp hu with rfl | huR
                            · exact ⟨c, hcS0, P_tgt, hsub1 hPtSeen, hSh3⟩
                            · exact hallR u huR
  -- Prove `cleanEpochA1_tryVerts` preserves `acc` (1-line auxiliary fact for `hcov` above)
  -- Actually let's fold `∀ it ∈ acc, it ∈ acc'` directly into `hTrySpec`!
  -- Now prove BFS invariant by induction on `fuel`!
  have hCompLenLeN : (componentsOf G D0).length ≤ N := by
    have haux : ∀ (ls : List (Finset (Fin N))),
        (∀ C ∈ ls, C.Nonempty) → ls.Pairwise Disjoint →
        ls.length ≤ (ls.foldr (fun a b => a ∪ b) ∅).card := by
      intro ls; induction ls with
      | nil => intro _ _; simp
      | cons C rest ih =>
          intro hne hpw
          rw [List.pairwise_cons] at hpw
          have hdisj : Disjoint C (rest.foldr (fun a b => a ∪ b) ∅) := by
            rw [Finset.disjoint_left]; intro x hxC hxF
            have : ∀ (rs : List (Finset (Fin N))), (∀ K ∈ rs, Disjoint C K) → x ∉ rs.foldr (fun a b => a ∪ b) ∅ := by
              intro rs; induction rs with
              | nil => intro _; simp
              | cons K tl ihtl =>
                  intro hK hm; rcases mem_union.mp hm with h1 | h2
                  · exact Finset.disjoint_left.mp (hK K List.mem_cons_self) hxC h1
                  · exact ihtl (fun M hM => hK M (List.mem_cons_of_mem K hM)) h2
            exact this rest hpw.1 hxF
          simp only [List.foldr_cons, List.length_cons]
          rw [card_union_of_disjoint hdisj]
          have h1 : 1 ≤ C.card := card_pos.mpr (hne C List.mem_cons_self)
          have h2 := ih (fun K hK => hne K (List.mem_cons_of_mem C hK)) hpw.2
          omega
    have hleD0 := haux (componentsOf G D0) (fun C hC => ((componentsOf_spec G D0).1 C hC).2.1) (componentsOf_spec G D0).2.1
    rw [(componentsOf_spec G D0).2.2] at hleD0
    have := card_le_univ D0; rw [Fintype.card_fin] at this; omega
  have hBfsSpec : ∀ (fuel : ℕ) (seen done : Finset (Finset (Fin N)))
      (queue : List (Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × Finset (Fin N))),
      seen ⊆ (componentsOf G D0).toFinset →
      Q0 ∈ seen →
      done ⊆ seen →
      (∀ P ∈ done, DoneOk seen P) →
      (∀ it ∈ queue, NodeOk seen it ∧ it.2.2.1 ∉ done) →
      (∀ P ∈ seen \ done, ∃ it ∈ queue, it.2.2.1 = P) →
      (queue.map (fun it => it.2.2.1)).Nodup →
      (componentsOf G D0).length + 1 - done.card ≤ fuel →
      match cleanEpochA1_bfs G V S0 iS fuel seen queue with
      | some res => ResOk res
      | none => False := by
    intro fuel
    induction fuel with
    | zero =>
        intro seen done _ hseenSub _ hdoneSub _ _ _ _ hfuel
        have h1 : done.card ≤ (componentsOf G D0).toFinset.card := card_le_card (Subset.trans hdoneSub hseenSub)
        have h2 : (componentsOf G D0).toFinset.card ≤ (componentsOf G D0).length := List.toFinset_card_le _
        omega
    | succ fuel ih =>
        intro seen done queue hseenSub hQ0seen hdoneSub hdoneOk hqOk hqCov hqNd hfuel
        cases queue with
        | nil =>
            dsimp only [cleanEpochA1_bfs]
            have hEq : done = seen := by
              refine Subset.antisymm hdoneSub fun P hP => ?_
              by_contra hn
              obtain ⟨it, hit, _⟩ := hqCov P (mem_sdiff.mpr ⟨hP, hn⟩)
              cases hit
            subst hEq
            exact hClosedContra done hseenSub hQ0seen hdoneOk
        | cons item qrest =>
            rcases item with ⟨S, Qcur, Pcur, depVerts⟩
            dsimp only [cleanEpochA1_bfs]
            have ⟨⟨hPcurSeen, Acur, Bcur, visited, ins, dep, hInv, hvisSub, hdepEq⟩, hPcurNotDone⟩ :=
              hqOk (S, Qcur, Pcur, depVerts) List.mem_cons_self
            dsimp only at hPcurSeen hInv hvisSub hdepEq hPcurNotDone
            set vs := (List.finRange N).filter (fun v => decide (v ∈ depVerts))
            have hvsSpec : ∀ v ∈ vs, if Pcur = Q0 then v ∈ A0 else v ∈ Bcur := fun v hv => by
              have hvD : v ∈ depVerts := by have := (List.mem_filter.mp hv).2; simpa using this
              rw [hdepEq] at hvD; split_ifs at hvD ⊢ <;> exact hvD
            have htry := hTrySpec hInv vs seen [] hvsSpec hseenSub hvisSub (fun _ h => by cases h) (by simp)
            cases ht : cleanEpochA1_tryVerts G V S0 S Qcur iS vs seen [] with
            | inl res => rw [ht] at htry; exact htry
            | inr p =>
                rcases p with ⟨seen', newItems⟩
                rw [ht] at htry
                obtain ⟨hseenSub', hseen'D0, _, hnewOk, hnewNd, hnewSrc, hnewCov, hallVs⟩ := htry
                set done' := insert Pcur done
                have hdone'Sub : done' ⊆ seen' := insert_subset (hseenSub' hPcurSeen) (Subset.trans hdoneSub hseenSub')
                have hdone'Card : done'.card = done.card + 1 := card_insert_of_notMem hPcurNotDone
                have hdone'Ok : ∀ P ∈ done', DoneOk seen' P := fun P hP => by
                  rcases mem_insert.mp hP with rfl | hPd
                  · refine ⟨S, Qcur, Acur, Bcur, visited, ins, dep, hInv, fun v hv => ?_⟩
                    apply hallVs v
                    refine List.mem_filter.mpr ⟨List.mem_finRange v, ?_⟩
                    simp only [decide_eq_true_eq]
                    rw [hdepEq]; split_ifs at hv ⊢ <;> exact hv
                  · obtain ⟨S1, Q1, A1, B1, v1, i1, d1, hI1, htr1⟩ := hdoneOk P hPd
                    exact ⟨S1, Q1, A1, B1, v1, i1, d1, hI1, fun v hv =>
                      let ⟨c, hc, P', hP', hsh⟩ := htr1 v hv; ⟨c, hc, P', hseenSub' hP', hsh⟩⟩
                have hqrestNd : (qrest.map (fun it => it.2.2.1)).Nodup := (List.nodup_cons.mp hqNd).2
                have hPcurNotQrest : Pcur ∉ qrest.map (fun it => it.2.2.1) := (List.nodup_cons.mp hqNd).1
                have hq'Ok : ∀ it ∈ qrest ++ newItems, NodeOk seen' it ∧ it.2.2.1 ∉ done' := by
                  intro it hit
                  rcases List.mem_append.mp hit with hitR | hitN
                  · obtain ⟨⟨hm, A1, B1, v1, i1, d1, hI1, hvis1, hdv1⟩, hnd⟩ := hqOk it (List.mem_cons_of_mem _ hitR)
                    refine ⟨⟨hseenSub' hm, A1, B1, v1, i1, d1, hI1, Subset.trans hvis1 hseenSub', hdv1⟩, fun hmD => ?_⟩
                    rcases mem_insert.mp hmD with hEq | hOld
                    · exact hPcurNotQrest (List.mem_map.mpr ⟨it, hitR, hEq⟩)
                    · exact hnd hOld
                  · refine ⟨hnewOk it hitN, fun hmD => ?_⟩
                    have hNotSeen : it.2.2.1 ∉ seen := by
                      rcases hnewSrc it hitN with h1 | h2; cases h1; exact (mem_sdiff.mp h2).2
                    rcases mem_insert.mp hmD with hEq | hOld
                    · exact hNotSeen (hEq ▸ hPcurSeen)
                    · exact hNotSeen (hdoneSub hOld)
                have hq'Cov : ∀ P ∈ seen' \ done', ∃ it ∈ qrest ++ newItems, it.2.2.1 = P := by
                  intro P hP
                  obtain ⟨hPs', hPnD'⟩ := mem_sdiff.mp hP
                  have hPneCur : P ≠ Pcur := fun e => hPnD' (e ▸ mem_insert_self Pcur done)
                  have hPnD : P ∉ done := fun hm => hPnD' (mem_insert_of_mem hm)
                  by_cases hPs : P ∈ seen
                  · obtain ⟨it, hit, hEq⟩ := hqCov P (mem_sdiff.mpr ⟨hPs, hPnD⟩)
                    rcases List.mem_cons.mp hit with rfl | hitR
                    · exact (hPneCur hEq.symm).elim
                    · exact ⟨it, List.mem_append_left _ hitR, hEq⟩
                  · obtain ⟨it, hitN, hEq⟩ := hnewCov P (mem_sdiff.mpr ⟨hPs', hPs⟩)
                    exact ⟨it, List.mem_append_right _ hitN, hEq⟩
                have hq'Nd : ((qrest ++ newItems).map (fun it => it.2.2.1)).Nodup := by
                  rw [List.map_append, List.nodup_append]
                  refine ⟨hqrestNd, hnewNd, fun P1 hPR P2 hPN hPeq => ?_⟩
                  obtain ⟨itR, hitR, rfl⟩ := List.mem_map.mp hPR
                  obtain ⟨itN, hitN, hEq⟩ := List.mem_map.mp hPN
                  have hInSeen : itR.2.2.1 ∈ seen := (hqOk itR (List.mem_cons_of_mem _ hitR)).1.1
                  rcases hnewSrc itN hitN with h1 | h2
                  · cases h1
                  · exact (mem_sdiff.mp h2).2 (hEq ▸ hPeq ▸ hInSeen)
                exact ih seen' done' (qrest ++ newItems) hseen'D0 (hseenSub' hQ0seen) hdone'Sub
                  hdone'Ok hq'Ok hq'Cov hq'Nd (by omega)
  have hBaseInv : BranchInv S0 Q0 Q0 A0 B0 {Q0} ∅ ∅ := by
    refine ⟨hSt0, hQ0mem, mem_singleton_self Q0, fun P hP => (mem_singleton.mp hP) ▸ hQ0comp,
      empty_subset _, empty_subset _, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim,
      by simp, fun K hK => by by_cases h : K = Q0; exact Or.inl h; exact Or.inr ⟨hK, h, by simp [h]⟩,
      fun P hP hne => (hne (mem_singleton.mp hP)).elim,
      fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim,
      Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hFinal := hBfsSpec (N + 1) {Q0} ∅ [(S0, Q0, Q0, A0)]
    (singleton_subset_iff.mpr (List.mem_toFinset.mpr hQ0comp)) (mem_singleton_self Q0)
    (empty_subset _) (fun _ h => by cases h)
    (fun it hit => by
      rcases List.mem_cons.mp hit with rfl | h2
      · exact ⟨⟨mem_singleton_self Q0, A0, B0, {Q0}, ∅, ∅, hBaseInv, Subset.rfl, by simp⟩, notMem_empty _⟩
      · cases h2)
    (fun P hP => ⟨(S0, Q0, Q0, A0), List.mem_cons_self, (mem_singleton.mp (mem_sdiff.mp hP).1).symm⟩)
    (by simp) (by simp; omega)
  cases hres : cleanEpochA1_bfs G V S0 iS (N + 1) {Q0} [(S0, Q0, Q0, A0)] with
  | none => rw [hres] at hFinal; exact hFinal
  | some r =>
      rw [hres] at hFinal
      cases r with
      | inl g => exact hFinal
      | inr S' => exact hFinal

/-- **Lemma 8.8 (`lem:epoch`) for `(r, a, b) = (4, 1, 3)` under `Θ ≤ 8, Δ ≤ 5, K_4`-free** (existential wrapper). -/
theorem cleanEpochFourA1 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S0 : Finset (Fin N)} {s : ℕ} {iS : Fin 4}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s) (hOre : HasOreOn G V 8)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5) (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hSt0 : CleanState G V s S0) (hNe0 : k33Comps G (V \ S0) ≠ []) :
    (∃ g : Fin N → Fin 4, IsEqualOn G V 4 g ∨
      ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 2 ≤ (accessibleClasses G V 4 g iS).card) ∨
    (∃ S' : Finset (Fin N), CleanState G V s S' ∧ cleanPotA1 G V S' < cleanPotA1 G V S0) := by
  have h := cleanEpochFourA1_fn_spec G (iS := iS) hs hcard hOre hDeg5 hK4 hSt0 hNe0
  cases hres : cleanEpochFourA1_fn G V S0 iS with
  | none => rw [hres] at h; exact h.elim
  | some r =>
      rw [hres] at h
      cases r with
      | inl g => exact Or.inl ⟨g, h⟩
      | inr S' => exact Or.inr ⟨S', h⟩

/-- Computable fuel-bounded loop for `a = 1` four-color repair under `Θ ≤ 8, Δ ≤ 5, K_4`-free. -/
def solveOneAccFourOre_loop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (iS : Fin 4) : ℕ → Finset (Fin N) → Fin N → Fin 4
  | 0, _ => fun _ => 0
  | m + 1, S =>
      let D := V \ S
      if k33Comps G D ≠ [] then
        match cleanEpochFourA1_fn G V S iS with
        | some (Sum.inl g) => g
        | some (Sum.inr S') => solveOneAccFourOre_loop G V iS m S'
        | none => fun _ => 0
      else
        match (List.finRange N).findSome? (fun v =>
            if v ∈ D then
              (List.finRange N).findSome? (fun w =>
                if w ∈ D.erase v ∧ ¬ G.Adj v w then
                  ((List.finRange N).find? (fun c => decide (c ∈ S ∧ G.Adj v c ∧ degIn G S v = 1 ∧ G.Adj w c ∧ degIn G S w = 1))).map
                    (fun c => (v, w, c))
                else none)
            else none) with
        | some (v, w, c) =>
            let f := (BicliqueTransfer.solveDisconnectedThree G (D.erase v)).1.getD (fun _ => 0)
            soloExitFourA1_fn G V S iS v w c f
        | none =>
            match (List.finRange N).findSome? (fun v =>
                if v ∈ D then
                  ((List.finRange N).find? (fun c => decide (c ∈ S ∧ G.Adj v c ∧ degIn G S v = 1 ∧ degIn G V c = 5))).map
                    (fun c => (v, c))
                else none) with
            | some (v, c) => solveOneAccFourOre_loop G V iS m (insert v (S.erase c))
            | none => fun _ => 0

/-- Computable `a = 1` four-color repair under `Θ ≤ 8, Δ ≤ 5, K_4`-free (`Section 8.8`). -/
def solveOneAccFourOre_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S0 : Finset (Fin N)) (iS : Fin 4) : Fin N → Fin 4 :=
  solveOneAccFourOre_loop G V iS (cleanPotA1 G V S0) S0

private lemma findSome?_eq_none_forall' {α β : Type*} {f : α → Option β} {l : List α}
    (h : l.findSome? f = none) : ∀ x ∈ l, f x = none := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a rest ih =>
      simp only [List.findSome?_cons] at h
      cases hfa : f a with
      | some _ => rw [hfa] at h; cases h
      | none =>
          rw [hfa] at h
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxR
          · exact hfa
          · exact ih h x hxR

/-- Specification of computable `solveOneAccFourOre_fn` (`Section 8.8`). -/
theorem solveOneAccFourOre_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S0 : Finset (Fin N)} {s : ℕ} {iS : Fin 4}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s) (hOre : HasOreOn G V 8)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5) (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hSt0 : CleanState G V s S0) :
    let g := solveOneAccFourOre_fn G V S0 iS
    IsEqualOn G V 4 g ∨
      ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 2 ≤ (accessibleClasses G V 4 g iS).card := by
  classical
  unfold solveOneAccFourOre_fn
  suffices hInd : ∀ m : ℕ, ∀ S : Finset (Fin N), CleanState G V s S → cleanPotA1 G V S ≤ m →
      let g := solveOneAccFourOre_loop G V iS m S
      IsEqualOn G V 4 g ∨
        ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 2 ≤ (accessibleClasses G V 4 g iS).card by
    exact hInd (cleanPotA1 G V S0) S0 hSt0 le_rfl
  intro m
  induction m with
  | zero =>
    intro S hSt hm0
    exfalso
    have hLcard : (largePayersA1 G V S).card = V.card := by
      unfold cleanPotA1 at hm0
      have : (largePayersA1 G V S).card ≤ V.card :=
        card_le_card (Subset.trans (filter_subset (fun x => degIn G V x = 5) (V \ S)) sdiff_subset)
      omega
    have hSempty : S = ∅ := by
      have h1 : (V \ S).card = V.card := le_antisymm (card_le_card sdiff_subset) (hLcard ▸ card_le_card (filter_subset _ _))
      rw [card_sdiff_of_subset hSt.1] at h1
      have : S.card = 0 := by have := card_le_card hSt.1; omega
      exact card_eq_zero.mp this
    obtain ⟨u, hu⟩ := card_pos.mp (by rw [hSempty, sdiff_empty, hcard]; omega : 0 < (V \ S).card)
    have := hSt.2.2.2 u hu; rw [hSempty] at this; simp [degIn, nbrsIn] at this
  | succ m ih =>
    intro S hSt hPotLe
    dsimp only [solveOneAccFourOre_loop]
    set D := V \ S
    by_cases hK33 : k33Comps G D ≠ []
    · rw [ite_eq_left hK33]
      have hep := cleanEpochFourA1_fn_spec G (iS := iS) hs hcard hOre hDeg5 hK4 hSt hK33
      cases hres : cleanEpochFourA1_fn G V S iS with
      | none => rw [hres] at hep; exact hep.elim
      | some r =>
          rw [hres] at hep
          cases r with
          | inl g => exact hep
          | inr S' => exact ih S' hep.1 (by omega)
    · rw [ite_eq_right hK33]
      push Not at hK33
      cases hpf : (List.finRange N).findSome? (fun v =>
          if v ∈ D then
            (List.finRange N).findSome? (fun w =>
              if w ∈ D.erase v ∧ ¬ G.Adj v w then
                ((List.finRange N).find? (fun c => decide (c ∈ S ∧ G.Adj v c ∧ degIn G S v = 1 ∧ G.Adj w c ∧ degIn G S w = 1))).map
                  (fun c => (v, w, c))
              else none)
          else none) with
      | some vwc =>
          rcases vwc with ⟨v, w, c⟩
          dsimp only
          obtain ⟨v0, _, hv0⟩ := List.exists_of_findSome?_eq_some hpf
          by_cases hv0D : v0 ∈ D
          · rw [ite_eq_left hv0D] at hv0
            obtain ⟨w0, _, hw0⟩ := List.exists_of_findSome?_eq_some hv0
            by_cases hw0C : w0 ∈ D.erase v0 ∧ ¬ G.Adj v0 w0
            · rw [ite_eq_left hw0C] at hw0
              cases hcf : (List.finRange N).find? (fun c => decide (c ∈ S ∧ G.Adj v0 c ∧ degIn G S v0 = 1 ∧ G.Adj w0 c ∧ degIn G S w0 = 1)) with
              | none => rw [hcf] at hw0; simp at hw0
              | some c0 =>
                  rw [hcf] at hw0; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hw0
                  obtain ⟨rfl, rfl, rfl⟩ := hw0
                  have ⟨hcS, hvc, hv1, hwc, hw1⟩ : c0 ∈ S ∧ G.Adj v0 c0 ∧ degIn G S v0 = 1 ∧ G.Adj w0 c0 ∧ degIn G S w0 = 1 := by
                    have := List.find?_some hcf; simpa using this
                  have hvsol : IsSoloAt G S v0 c0 := ⟨hcS, hvc, hv1⟩
                  have hwsol : IsSoloAt G S w0 c0 := ⟨hcS, hwc, hw1⟩
                  obtain ⟨f, hfsome, hf⟩ := balance_fourOre_del_fn_spec G hcard hOre hDeg5 hK4 hSt hv0D (Or.inl hK33)
                  have hsize : (D.erase v0).card = 3 * s := by
                    rw [card_erase_of_mem hv0D, card_sdiff_of_subset hSt.1, hcard]; have := hSt.2.1; omega
                  rw [hfsome]; dsimp only [Option.getD_some]
                  exact soloExitFourA1_fn_spec G (iS := iS) hs hOre hDeg5 hSt hv0D (mem_of_mem_erase hw0C.1)
                    (mem_erase.mp hw0C.1).1.symm hw0C.2 hvsol hwsol hsize hf
            · rw [ite_eq_right hw0C] at hw0; cases hw0
          · rw [ite_eq_right hv0D] at hv0; cases hv0
      | none =>
          dsimp only
          have hPair : ¬ ∃ v ∈ D, ∃ w ∈ D.erase v, ∃ c ∈ S,
              ¬ G.Adj v w ∧ IsSoloAt G S v c ∧ IsSoloAt G S w c := by
            rintro ⟨v, hvD, w, hwE, c, hcS, hna, hvsol, hwsol⟩
            have h1 := findSome?_eq_none_forall' hpf v (List.mem_finRange v)
            rw [ite_eq_left hvD] at h1
            have h2 := findSome?_eq_none_forall' h1 w (List.mem_finRange w)
            rw [ite_eq_left ⟨hwE, hna⟩] at h2
            cases hcf : (List.finRange N).find? (fun c => decide (c ∈ S ∧ G.Adj v c ∧ degIn G S v = 1 ∧ G.Adj w c ∧ degIn G S w = 1)) with
            | some _ => rw [hcf] at h2; simp at h2
            | none =>
                have hb := List.find?_eq_none.mp hcf c (List.mem_finRange c)
                simp [hcS, hvsol.2.1, hvsol.2.2, hwsol.2.1, hwsol.2.2] at hb
          cases hlf : (List.finRange N).findSome? (fun v =>
              if v ∈ D then
                ((List.finRange N).find? (fun c => decide (c ∈ S ∧ G.Adj v c ∧ degIn G S v = 1 ∧ degIn G V c = 5))).map
                  (fun c => (v, c))
              else none) with
          | some vc =>
              rcases vc with ⟨v, c⟩
              dsimp only
              obtain ⟨v0, _, hv0⟩ := List.exists_of_findSome?_eq_some hlf
              by_cases hv0D : v0 ∈ D
              · rw [ite_eq_left hv0D] at hv0
                cases hcf : (List.finRange N).find? (fun c => decide (c ∈ S ∧ G.Adj v0 c ∧ degIn G S v0 = 1 ∧ degIn G V c = 5)) with
                | none => rw [hcf] at hv0; simp at hv0
                | some c0 =>
                    rw [hcf] at hv0; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv0
                    obtain ⟨rfl, rfl⟩ := hv0
                    have ⟨hcS, hvc, hv1, hc5⟩ : c0 ∈ S ∧ G.Adj v0 c0 ∧ degIn G S v0 = 1 ∧ degIn G V c0 = 5 := by
                      have := List.find?_some hcf; simpa using this
                    have hvsol : IsSoloAt G S v0 c0 := ⟨hcS, hvc, hv1⟩
                    have hNoP : ∀ w ∈ D.erase v0, ¬ G.Adj v0 w → ¬ IsSoloAt G S w c0 := fun w hw hna hwsol =>
                      hPair ⟨v0, hv0D, w, hw, c0, hcS, hna, hvsol, hwsol⟩
                    have ⟨hSt', hD'eq⟩ := cleanSwapA1_state G hSt hv0D hvsol hNoP
                    set S' := insert v0 (S.erase c0)
                    have hvDeg3 : degIn G V v0 ≤ 3 := by
                      have := hOre v0 (mem_sdiff.mp hv0D).1 c0 (hSt.1 hcS) hvsol.2.1; omega
                    have hks' := k33Comps_spec_fourOre G hOre hDeg5 hSt'
                    have hK33' : k33Comps G (V \ S') = [] := by
                      by_contra hne
                      obtain ⟨Q, hQ⟩ : ∃ Q, Q ∈ k33Comps G (V \ S') := by
                        cases h : k33Comps G (V \ S') with | nil => exact (hne h).elim | cons q _ => exact ⟨q, List.mem_cons_self⟩
                      obtain ⟨_, hQD', hKK, hQdeg, _⟩ := hks'.1 Q hQ
                      have hcNotQ : c0 ∉ Q := fun hcQ => by have := (hQdeg c0 hcQ).1; omega
                      have hQsubD : Q ⊆ D := fun x hx =>
                        mem_of_mem_erase ((mem_insert.mp (show x ∈ insert c0 (D.erase v0) by rw [← hD'eq]; exact hQD' hx)).resolve_left fun e => hcNotQ (e ▸ hx))
                      have hQm := (k33Comps_spec_fourOre G hOre hDeg5 hSt).2.1 Q hQsubD hKK.1
                      rw [hK33] at hQm; cases hQm
                    have hLargeInc : largePayersA1 G V S' = insert c0 (largePayersA1 G V S) := by
                      ext x; simp only [largePayersA1, mem_filter, mem_insert, hD'eq]
                      by_cases hxc : x = c0
                      · subst x; simp [hc5]
                      · simp only [hxc, false_or, mem_erase]
                        by_cases hxv : x = v0
                        · subst x; simp [show degIn G V v0 ≠ 5 by omega]
                        · simp [hxv]
                    have hcNotL : c0 ∉ largePayersA1 G V S := fun hm => (mem_sdiff.mp (mem_filter.mp hm).1).2 hcS
                    have hLleV : (largePayersA1 G V S').card ≤ V.card := card_le_card (Subset.trans (filter_subset _ _) sdiff_subset)
                    rw [hLargeInc, card_insert_of_notMem hcNotL] at hLleV
                    have hPotLt : cleanPotA1 G V S' < cleanPotA1 G V S := by
                      unfold cleanPotA1; rw [hLargeInc, card_insert_of_notMem hcNotL, hK33', hK33]; simp; omega
                    exact ih S' hSt' (by omega)
              · rw [ite_eq_right hv0D] at hv0; cases hv0
          | none =>
              exfalso
              have hLargeSolo : ¬ ∃ v ∈ D, ∃ c ∈ S, IsSoloAt G S v c ∧ degIn G V c = 5 := by
                rintro ⟨v, hvD, c, hcS, hvsol, hc5⟩
                have h1 := findSome?_eq_none_forall' hlf v (List.mem_finRange v)
                rw [ite_eq_left hvD] at h1
                cases hcf : (List.finRange N).find? (fun c => decide (c ∈ S ∧ G.Adj v c ∧ degIn G S v = 1 ∧ degIn G V c = 5)) with
                | some _ => rw [hcf] at h1; simp at h1
                | none =>
                    have hb := List.find?_eq_none.mp hcf c (List.mem_finRange c)
                    simp [hcS, hvsol.2.1, hvsol.2.2, hc5] at hb
              set T := D.filter (fun u => degIn G S u = 1)
              have hPay : 2 * D.card ≤ ∑ c ∈ S, (degIn G D c + degIn G T c) := by
                have h1 := FixedCounting.payments G D S hSt.2.2.2
                unfold crossEdges at h1
                rwa [← sum_add_distrib] at h1
              have hEachLe6 : ∀ c ∈ S, degIn G D c + degIn G T c ≤ 6 := fun c hcS => by
                by_cases hc5 : degIn G V c = 5
                · have hT0 : degIn G T c = 0 := by
                    by_contra hpos
                    obtain ⟨v, hv⟩ := card_pos.mp (by unfold degIn at hpos; omega : 0 < (nbrsIn G T c).card)
                    obtain ⟨hvT, hcv⟩ := (mem_nbrsIn G).mp hv
                    obtain ⟨hvD, hv1⟩ := mem_filter.mp hvT
                    exact hLargeSolo ⟨v, hvD, c, hcS, ⟨hcS, hcv.symm, hv1⟩, hc5⟩
                  have hDle5 : degIn G D c ≤ 5 := (degIn_mono G sdiff_subset c).trans (hDeg5 c (hSt.1 hcS))
                  omega
                · have hDle4 : degIn G D c ≤ 4 := by
                    have h1 : degIn G D c ≤ degIn G V c := degIn_mono G sdiff_subset c
                    have h2 := hDeg5 c (hSt.1 hcS); omega
                  have hTle2 : degIn G T c ≤ 2 := by
                    by_contra hge3; push Not at hge3
                    obtain ⟨Q3, hQ3sub, hQ3card⟩ := exists_subset_card_eq (by unfold degIn at hge3; omega : 3 ≤ (nbrsIn G T c).card)
                    have hcNotQ3 : c ∉ Q3 := fun hm => (mem_sdiff.mp (mem_filter.mp ((mem_nbrsIn G).mp (hQ3sub hm)).1).1).2 hcS
                    refine hK4 (insert c Q3) (insert_subset (hSt.1 hcS) fun x hx =>
                        (mem_sdiff.mp (mem_filter.mp ((mem_nbrsIn G).mp (hQ3sub hx)).1).1).1)
                      (by rw [card_insert_of_notMem hcNotQ3, hQ3card]) ?_
                    intro x hx y hy hxy
                    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
                    · exact (hxy rfl).elim
                    · exact ((mem_nbrsIn G).mp (hQ3sub hy')).2
                    · exact ((mem_nbrsIn G).mp (hQ3sub hx')).2.symm
                    · by_contra hna
                      have ⟨hxT, hcx⟩ := (mem_nbrsIn G).mp (hQ3sub hx')
                      have ⟨hyT, hcy⟩ := (mem_nbrsIn G).mp (hQ3sub hy')
                      exact hPair ⟨x, (mem_filter.mp hxT).1, y, mem_erase.mpr ⟨hxy.symm, (mem_filter.mp hyT).1⟩,
                        c, hcS, hna, ⟨hcS, hcx.symm, (mem_filter.mp hxT).2⟩, ⟨hcS, hcy.symm, (mem_filter.mp hyT).2⟩⟩
                  omega
              have hSumLe : ∑ c ∈ S, (degIn G D c + degIn G T c) ≤ 6 * S.card := by
                calc ∑ c ∈ S, (degIn G D c + degIn G T c) ≤ ∑ _c ∈ S, 6 := sum_le_sum hEachLe6
                  _ = 6 * S.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
              have hDcard : D.card = 3 * s + 1 := by
                rw [card_sdiff_of_subset hSt.1, hcard]; have := hSt.2.1; omega
              have hScard : S.card = s - 1 := by have := hSt.2.1; omega
              omega

/-- Existential wrapper preserving the original `solveOneAccFourOre` signature. -/
theorem solveOneAccFourOre (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S0 : Finset (Fin N)} {s : ℕ} {iS : Fin 4}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s) (hOre : HasOreOn G V 8)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5) (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hSt0 : CleanState G V s S0) :
    ∃ g : Fin N → Fin 4, IsEqualOn G V 4 g ∨
      ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 2 ≤ (accessibleClasses G V 4 g iS).card :=
  ⟨solveOneAccFourOre_fn G V S0 iS, solveOneAccFourOre_fn_spec G hs hcard hOre hDeg5 hK4 hSt0⟩

end KKMS.FourOreClean
