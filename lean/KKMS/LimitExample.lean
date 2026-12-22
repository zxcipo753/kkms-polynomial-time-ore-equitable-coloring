module

public import KKMS.Spec
public import KKMS.SpecGate

@[expose] public section

/-!
# Proposition 7.10 (`prop:example`, 12-Vertex Limit Example)

Proves `KKMS.SpecGate.Proposition7_10_LimitExampleStmt` completely via kernel reduction:
`limitExampleGraph` is connected, `K_4`-free, has `Δ = 4`, `Θ = 8`,
its initial coloring is a near 4-coloring, neither `X = {6,7,8}` nor `Y = {9,10,11}` can be
kept as a class in any equal 4-coloring, yet shifting vertex `6` into `S` yields the explicit
equal 4-coloring `{0,1,6}`, `{2,3,4}`, `{5,7,9}`, `{8,10,11}`.
-/

namespace KKMS

open SimpleGraph Finset

section LimitExample

private abbrev G12 := limitExampleGraph

private lemma adj12 (a b : Fin 12) (h : limitExampleAdj a b = true) : G12.Adj a b := h

private lemma reach_9 (v : Fin 12) : G12.Reachable v 9 := by
  fin_cases v
  · exact (adj12 0 2 rfl).reachable.trans (adj12 2 9 rfl).reachable
  · exact (adj12 1 11 rfl).reachable.trans ((adj12 11 6 rfl).reachable.trans (adj12 6 9 rfl).reachable)
  · exact (adj12 2 9 rfl).reachable
  · exact (adj12 3 9 rfl).reachable
  · exact (adj12 4 9 rfl).reachable
  · exact (adj12 5 11 rfl).reachable.trans ((adj12 11 6 rfl).reachable.trans (adj12 6 9 rfl).reachable)
  · exact (adj12 6 9 rfl).reachable
  · exact (adj12 7 2 rfl).reachable.trans (adj12 2 9 rfl).reachable
  · exact (adj12 8 5 rfl).reachable.trans ((adj12 5 11 rfl).reachable.trans ((adj12 11 6 rfl).reachable.trans (adj12 6 9 rfl).reachable))
  · exact SimpleGraph.Reachable.refl 9
  · exact (adj12 10 2 rfl).reachable.trans (adj12 2 9 rfl).reachable
  · exact (adj12 11 6 rfl).reachable.trans (adj12 6 9 rfl).reachable

private lemma g12_connected : G12.Connected :=
  ⟨fun u v => (reach_9 u).trans (reach_9 v).symm⟩

/-- Explicit 3-coloring of `limitExampleGraph` (which immediately implies `CliqueFree 4`!). -/
private def g12ThreeColor (v : Fin 12) : Fin 3 :=
  match v.val with
  | 0 | 1 | 9 | 10 => 0
  | 2 | 3 | 4 | 5 | 6 => 1
  | _ => 2  -- 7, 8, 11

private lemma g12ThreeColor_proper : ∀ u v : Fin 12, G12.Adj u v → g12ThreeColor u ≠ g12ThreeColor v := by
  decide

private lemma g12_cliqueFree4 : G12.CliqueFree 4 := by
  intro t ht
  have hinj : Set.InjOn g12ThreeColor (t : Set (Fin 12)) := by
    intro u hu v hv hcol
    by_contra hne
    exact g12ThreeColor_proper u v (ht.1 hu hv hne) hcol
  have hcard : (t.image g12ThreeColor).card = t.card := Finset.card_image_of_injOn hinj
  have hle : (t.image g12ThreeColor).card ≤ 3 :=
    le_trans (Finset.card_le_univ _) (by simp)
  have ht4 : t.card = 4 := ht.2
  omega

private lemma g12_deg_eq : ∀ v : Fin 12, G12.degree v =
    (Finset.univ.filter (fun u : Fin 12 => limitExampleAdj v u = true)).card := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext u
  simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]
  rfl

private lemma g12_deg_le4 : ∀ v : Fin 12, G12.degree v ≤ 4 := by
  intro v; rw [g12_deg_eq]
  revert v; decide

private lemma g12_deg_0 : G12.degree 0 = 4 := by
  rw [g12_deg_eq]; decide

private lemma g12_deg_2 : G12.degree 2 = 4 := by
  rw [g12_deg_eq]; decide

private lemma g12_maxDegree : G12.maxDegree = 4 := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := G12.exists_maximal_degree_vertex
    rw [hv]
    exact g12_deg_le4 v
  · rw [← g12_deg_0]
    exact G12.degree_le_maxDegree 0

private lemma g12_ore8 : HasOreDegreeLe G12 8 := by
  intro u v _
  have := g12_deg_le4 u
  have := g12_deg_le4 v
  omega

private lemma g12_init_near : IsNearColoring G12 4 limitExampleInitColor := by
  refine ⟨?_, 3, 0, 1, by decide, ?_, ?_, ?_⟩
  · unfold IsProperColoring; decide
  · show (colorClass limitExampleInitColor 0).card + 1 = 3; decide
  · show (colorClass limitExampleInitColor 1).card = 3 + 1; decide
  · intro i hi0 hi1
    fin_cases i
    · exact absurd rfl hi0
    · exact absurd rfl hi1
    · show (colorClass limitExampleInitColor 2).card = 3; decide
    · show (colorClass limitExampleInitColor 3).card = 3; decide

/-- Helper: a triangle `{a, b, d}` cannot be properly colored with only 2 available colors
(i.e. avoiding 2 distinct forbidden colors `i, j : Fin 4`). -/
private lemma no_two_color_triangle {c : Fin 12 → Fin 4}
    (hprop : IsProperColoring G12 4 c)
    {a b d : Fin 12} (hab : G12.Adj a b) (had : G12.Adj a d) (hbd : G12.Adj b d)
    {i j : Fin 4} (hij : i ≠ j)
    (ha : c a ≠ i ∧ c a ≠ j) (hb : c b ≠ i ∧ c b ≠ j) (hd : c d ≠ i ∧ c d ≠ j) :
    False := by
  have h1 : c a ≠ c b := hprop a b hab
  have h2 : c a ≠ c d := hprop a d had
  have h3 : c b ≠ c d := hprop b d hbd
  have hca := (c a).isLt; have hcb := (c b).isLt; have hcd := (c d).isLt
  have hi := i.isLt; have hj := j.isLt
  have hne1 : (c a).val ≠ (c b).val := fun h => h1 (Fin.ext h)
  have hne2 : (c a).val ≠ (c d).val := fun h => h2 (Fin.ext h)
  have hne3 : (c b).val ≠ (c d).val := fun h => h3 (Fin.ext h)
  have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hai : (c a).val ≠ i.val := fun h => ha.1 (Fin.ext h)
  have haj : (c a).val ≠ j.val := fun h => ha.2 (Fin.ext h)
  have hbi : (c b).val ≠ i.val := fun h => hb.1 (Fin.ext h)
  have hbj : (c b).val ≠ j.val := fun h => hb.2 (Fin.ext h)
  have hdi : (c d).val ≠ i.val := fun h => hd.1 (Fin.ext h)
  have hdj : (c d).val ≠ j.val := fun h => hd.2 (Fin.ext h)
  omega

/-- Helper: if `S` has cardinality 3 and `∀ v ∈ S, c v = j` while `(colorClass c j).card = 3`,
then `colorClass c j = S`, so any `u ∉ S` has `c u ≠ j`. -/
private lemma ne_color_of_full_triple {c : Fin 12 → Fin 4} {j : Fin 4}
    (hcard3 : (colorClass c j).card = 3)
    {x y z : Fin 12} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : c x = j) (hy : c y = j) (hz : c z = j)
    {u : Fin 12} (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z) :
    c u ≠ j := by
  have hsub : ({x, y, z} : Finset (Fin 12)) ⊆ colorClass c j := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    simp only [colorClass, mem_filter, mem_univ, true_and]
    rcases hw with rfl | rfl | rfl <;> assumption
  have h3 : ({x, y, z} : Finset (Fin 12)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have heq : ({x, y, z} : Finset (Fin 12)) = colorClass c j :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  intro hcu
  have hmem : u ∈ ({x, y, z} : Finset (Fin 12)) := by
    rw [heq]; simp [colorClass, hcu]
  simp [hux, huy, huz] at hmem

private lemma equal_card_three {c : Fin 12 → Fin 4} (heq : IsEqualColoring G12 4 c) (t : Fin 4) :
    (colorClass c t).card = 3 := by
  have hsum : ∑ i : Fin 4, (colorClass c i).card = 12 := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin 12)))
      (t := (Finset.univ : Finset (Fin 4))) (g := c)
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
    simpa [colorClass] using h1
  have hconst : ∑ i : Fin 4, (colorClass c i).card = ∑ _i : Fin 4, (colorClass c t).card :=
    Finset.sum_congr rfl (fun i _ => heq.2 i t)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hconst
  omega

private lemma g12_no_keep_X :
    ∀ c : Fin 12 → Fin 4, IsEqualColoring G12 4 c →
      ∀ i : Fin 4, colorClass c i ≠ colorClass limitExampleInitColor 2 := by
  intro c heq i hX
  have hcard : ∀ t : Fin 4, (colorClass c t).card = 3 := equal_card_three heq
  have hnot_i : ∀ v : Fin 12, v.val ≠ 6 → v.val ≠ 7 → v.val ≠ 8 → c v ≠ i := by
    intro v h6 h7 h8 hci
    have hmem : v ∈ colorClass limitExampleInitColor 2 := by
      rw [← hX]; simp [colorClass, hci]
    have hval : limitExampleInitColor v = 2 := (Finset.mem_filter.mp hmem).2
    fin_cases v <;> simp_all [limitExampleInitColor]
  have h234_vs_0910 : ∀ u ∈ ({2, 3, 4} : Finset (Fin 12)),
      ∀ w ∈ ({0, 9, 10} : Finset (Fin 12)), c u ≠ c w := by
    intro u hu w hw
    apply heq.1 u w
    fin_cases u <;> fin_cases w <;> simp at hu hw <;> decide
  by_cases h234_same : c 2 = c 3 ∧ c 2 = c 4
  · -- `{2, 3, 4}` fills color `j = c 2 ≠ i`, leaving only 2 colors for triangle `{1, 5, 11}`!
    set j := c 2
    have hij : i ≠ j := Ne.symm (hnot_i 2 (by decide) (by decide) (by decide))
    have hnot_j : ∀ u : Fin 12, u ≠ 2 → u ≠ 3 → u ≠ 4 → c u ≠ j := fun u h2 h3 h4 =>
      ne_color_of_full_triple (hcard j) (by decide) (by decide) (by decide)
        rfl h234_same.1.symm h234_same.2.symm h2 h3 h4
    exact no_two_color_triangle heq.1 (a := 1) (b := 5) (d := 11)
      (adj12 1 5 rfl) (adj12 1 11 rfl) (adj12 5 11 rfl) hij
      ⟨hnot_i 1 (by decide) (by decide) (by decide), hnot_j 1 (by decide) (by decide) (by decide)⟩
      ⟨hnot_i 5 (by decide) (by decide) (by decide), hnot_j 5 (by decide) (by decide) (by decide)⟩
      ⟨hnot_i 11 (by decide) (by decide) (by decide), hnot_j 11 (by decide) (by decide) (by decide)⟩
  · -- `{2, 3, 4}` uses at least 2 distinct colors ≠ `i`, forcing `{0, 9, 10}` into the 1 remaining color `j`!
    obtain ⟨u₁, u₂, hu₁, hu₂, hne_u⟩ : ∃ u₁ u₂ : Fin 12,
        u₁ ∈ ({2, 3, 4} : Finset (Fin 12)) ∧ u₂ ∈ ({2, 3, 4} : Finset (Fin 12)) ∧ c u₁ ≠ c u₂ := by
      by_cases h23 : c 2 = c 3
      · refine ⟨2, 4, by decide, by decide, fun h => h234_same ⟨h23, h⟩⟩
      · exact ⟨2, 3, by decide, by decide, h23⟩
    have hu1_ni : c u₁ ≠ i := by
      fin_cases u₁ <;> simp at hu₁ <;> exact hnot_i _ (by decide) (by decide) (by decide)
    have hu2_ni : c u₂ ≠ i := by
      fin_cases u₂ <;> simp at hu₂ <;> exact hnot_i _ (by decide) (by decide) (by decide)
    have h0910_same : c 0 = c 9 ∧ c 0 = c 10 := by
      have hsame : ∀ w ∈ ({0, 9, 10} : Finset (Fin 12)), c w = c 0 := by
        intro w hw
        have hwi : c w ≠ i := by
          fin_cases w <;> simp at hw <;> exact hnot_i _ (by decide) (by decide) (by decide)
        have h0i : c 0 ≠ i := hnot_i 0 (by decide) (by decide) (by decide)
        have hw1 : c w ≠ c u₁ := (h234_vs_0910 u₁ hu₁ w hw).symm
        have hw2 : c w ≠ c u₂ := (h234_vs_0910 u₂ hu₂ w hw).symm
        have h01 : c 0 ≠ c u₁ := (h234_vs_0910 u₁ hu₁ 0 (by decide)).symm
        have h02 : c 0 ≠ c u₂ := (h234_vs_0910 u₂ hu₂ 0 (by decide)).symm
        apply Fin.ext
        have := (c w).isLt; have := (c 0).isLt; have := (c u₁).isLt; have := (c u₂).isLt; have := i.isLt
        have : (c w).val ≠ i.val := fun h => hwi (Fin.ext h)
        have : (c 0).val ≠ i.val := fun h => h0i (Fin.ext h)
        have : (c u₁).val ≠ i.val := fun h => hu1_ni (Fin.ext h)
        have : (c u₂).val ≠ i.val := fun h => hu2_ni (Fin.ext h)
        have : (c u₁).val ≠ (c u₂).val := fun h => hne_u (Fin.ext h)
        have : (c w).val ≠ (c u₁).val := fun h => hw1 (Fin.ext h)
        have : (c w).val ≠ (c u₂).val := fun h => hw2 (Fin.ext h)
        have : (c 0).val ≠ (c u₁).val := fun h => h01 (Fin.ext h)
        have : (c 0).val ≠ (c u₂).val := fun h => h02 (Fin.ext h)
        omega
      exact ⟨(hsame 9 (by decide)).symm, (hsame 10 (by decide)).symm⟩
    set j := c 0
    have hij : i ≠ j := Ne.symm (hnot_i 0 (by decide) (by decide) (by decide))
    have hnot_j : ∀ u : Fin 12, u ≠ 0 → u ≠ 9 → u ≠ 10 → c u ≠ j := fun u h0 h9 h10 =>
      ne_color_of_full_triple (hcard j) (by decide) (by decide) (by decide)
        rfl h0910_same.1.symm h0910_same.2.symm h0 h9 h10
    exact no_two_color_triangle heq.1 (a := 1) (b := 5) (d := 11)
      (adj12 1 5 rfl) (adj12 1 11 rfl) (adj12 5 11 rfl) hij
      ⟨hnot_i 1 (by decide) (by decide) (by decide), hnot_j 1 (by decide) (by decide) (by decide)⟩
      ⟨hnot_i 5 (by decide) (by decide) (by decide), hnot_j 5 (by decide) (by decide) (by decide)⟩
      ⟨hnot_i 11 (by decide) (by decide) (by decide), hnot_j 11 (by decide) (by decide) (by decide)⟩

private lemma g12_no_keep_Y :
    ∀ c : Fin 12 → Fin 4, IsEqualColoring G12 4 c →
      ∀ i : Fin 4, colorClass c i ≠ colorClass limitExampleInitColor 3 := by
  intro c heq i hY
  have hcard : ∀ t : Fin 4, (colorClass c t).card = 3 := equal_card_three heq
  have hnot_i : ∀ v : Fin 12, v.val ≠ 9 → v.val ≠ 10 → v.val ≠ 11 → c v ≠ i := by
    intro v h9 h10 h11 hci
    have hmem : v ∈ colorClass limitExampleInitColor 3 := by
      rw [← hY]; simp [colorClass, hci]
    have hval : limitExampleInitColor v = 3 := (Finset.mem_filter.mp hmem).2
    fin_cases v <;> simp_all [limitExampleInitColor]
  have h07 : c 0 ≠ c 7 := heq.1 0 7 (adj12 0 7 rfl)
  have h0i : c 0 ≠ i := hnot_i 0 (by decide) (by decide) (by decide)
  have h7i : c 7 ≠ i := hnot_i 7 (by decide) (by decide) (by decide)
  -- Each of `2, 3, 4` is adjacent to both `0` and `7`, and not in `Y`, so `c 2 = c 3 = c 4`!
  have h234_eq : ∀ u ∈ ({2, 3, 4} : Finset (Fin 12)), c u = c 2 := by
    intro u hu
    have hui : c u ≠ i := by fin_cases u <;> simp at hu <;> exact hnot_i _ (by decide) (by decide) (by decide)
    have h2i : c 2 ≠ i := hnot_i 2 (by decide) (by decide) (by decide)
    have hu0 : c u ≠ c 0 := by fin_cases u <;> simp at hu <;> exact (heq.1 0 _ (adj12 0 _ rfl)).symm
    have hu7 : c u ≠ c 7 := by fin_cases u <;> simp at hu <;> exact heq.1 _ 7 (adj12 _ 7 rfl)
    have h20 : c 2 ≠ c 0 := (heq.1 0 2 (adj12 0 2 rfl)).symm
    have h27 : c 2 ≠ c 7 := heq.1 2 7 (adj12 2 7 rfl)
    apply Fin.ext
    have := (c u).isLt; have := (c 2).isLt; have := (c 0).isLt; have := (c 7).isLt; have := i.isLt
    have : (c u).val ≠ i.val := fun h => hui (Fin.ext h)
    have : (c 2).val ≠ i.val := fun h => h2i (Fin.ext h)
    have : (c 0).val ≠ i.val := fun h => h0i (Fin.ext h)
    have : (c 7).val ≠ i.val := fun h => h7i (Fin.ext h)
    have : (c 0).val ≠ (c 7).val := fun h => h07 (Fin.ext h)
    have : (c u).val ≠ (c 0).val := fun h => hu0 (Fin.ext h)
    have : (c u).val ≠ (c 7).val := fun h => hu7 (Fin.ext h)
    have : (c 2).val ≠ (c 0).val := fun h => h20 (Fin.ext h)
    have : (c 2).val ≠ (c 7).val := fun h => h27 (Fin.ext h)
    omega
  set j := c 2
  have hij : i ≠ j := Ne.symm (hnot_i 2 (by decide) (by decide) (by decide))
  have hnot_j : ∀ u : Fin 12, u ≠ 2 → u ≠ 3 → u ≠ 4 → c u ≠ j := fun u h2 h3 h4 =>
    ne_color_of_full_triple (hcard j) (by decide) (by decide) (by decide)
      rfl (h234_eq 3 (by decide)) (h234_eq 4 (by decide)) h2 h3 h4
  exact no_two_color_triangle heq.1 (a := 1) (b := 5) (d := 8)
    (adj12 1 5 rfl) (adj12 1 8 rfl) (adj12 5 8 rfl) hij
    ⟨hnot_i 1 (by decide) (by decide) (by decide), hnot_j 1 (by decide) (by decide) (by decide)⟩
    ⟨hnot_i 5 (by decide) (by decide) (by decide), hnot_j 5 (by decide) (by decide) (by decide)⟩
    ⟨hnot_i 8 (by decide) (by decide) (by decide), hnot_j 8 (by decide) (by decide) (by decide)⟩

/-- Explicit equal 4-coloring obtained by shifting vertex `6` into `S`:
`{0,1,6}`, `{2,3,4}`, `{5,7,9}`, `{8,10,11}`. -/
def limitExampleEqualColor (v : Fin 12) : Fin 4 :=
  match v.val with
  | 0 | 1 | 6 => 0
  | 2 | 3 | 4 => 1
  | 5 | 7 | 9 => 2
  | _ => 3

private lemma g12_equal_exists : ∃ c : Fin 12 → Fin 4, IsEqualColoring G12 4 c := by
  refine ⟨limitExampleEqualColor, ?_, ?_⟩
  · unfold IsProperColoring; decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

/-- **Proposition 7.10 (`prop:example`)**: Complete verification of the 12-vertex limit example. -/
theorem proposition7_10_limitExample : KKMS.SpecGate.Proposition7_10_LimitExampleStmt :=
  ⟨g12_connected, g12_cliqueFree4, g12_maxDegree, g12_ore8,
   ⟨0, 2, adj12 0 2 rfl, by rw [g12_deg_0, g12_deg_2]⟩,
   g12_init_near, g12_no_keep_X, g12_no_keep_Y, g12_equal_exists⟩

end LimitExample

end KKMS
