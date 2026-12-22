module

public import KKOre.Basic
public import KKOre.KNExtension

/-!
# Existence of a Near Coloring (Section 2, Lemma 2.1 `hole`)

Proves `exists_nearColoring`: every minimal counterexample `IsMinCounterexample r s G`
admits a near `r`-coloring `IsNearColoring G r s c iS iL`.
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate

namespace KKOre

section HoleLemma
open Classical

/-- Deleting one edge `s(u, v)` strictly decreases the edge count of a finite simple graph. -/
private lemma card_edgeSet_deleteEdges_lt {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    Nat.card (G.deleteEdges {s(u, v)}).edgeSet < Nat.card G.edgeSet := by
  have hsub : (G.deleteEdges {s(u, v)}).edgeSet ⊂ G.edgeSet := by
    refine ⟨SimpleGraph.edgeSet_mono (G.deleteEdges_le {s(u, v)}), fun hge => ?_⟩
    have hmem : s(u, v) ∈ G.edgeSet := huv
    have hmem' : s(u, v) ∈ (G.deleteEdges {s(u, v)}).edgeSet := hge hmem
    simp [SimpleGraph.mem_edgeSet] at hmem'
  have : Fintype G.edgeSet := Fintype.ofFinite _
  have : Fintype (G.deleteEdges {s(u, v)}).edgeSet := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Set.card_lt_card hsub

/-- Lemma 2.1 (`hole`): Every minimal counterexample `G` has a near `r`-coloring. -/
theorem exists_nearColoring {r s : ℕ} {V : Type} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample r s G) :
    ∃ (c : V → Fin r) (iS iL : Fin r), IsNearColoring G r s c iS iL := by
  -- Step 1: `G` has at least one edge (an edgeless graph of order `r * s` is equal-colorable).
  have hexEdge : ∃ u v : V, G.Adj u v := by
    by_contra hno
    push Not at hno
    apply hmin.hfail
    have eV : V ≃ Fin r × Fin s :=
      (Fintype.equivFinOfCardEq hmin.hcard).trans finProdFinEquiv.symm
    let c : V → Fin r := fun v => (eV v).1
    refine ⟨c, fun u v huv => False.elim (hno u v huv), fun i j => ?_⟩
    have hcard : ∀ k : Fin r, (Finset.univ.filter (fun v => c v = k)).card = s := by
      intro k
      have eFib : {v : V // c v = k} ≃ Fin s :=
        { toFun := fun ⟨v, _⟩ => (eV v).2
          invFun := fun t => ⟨eV.symm (k, t), by simp [c]⟩
          left_inv := fun ⟨v, hv⟩ => by
            apply Subtype.ext
            dsimp only
            have h1 : (eV v).1 = k := hv
            have h2 : (k, (eV v).2) = eV v := Prod.ext h1.symm rfl
            rw [h2, Equiv.symm_apply_apply]
          right_inv := fun t => by simp }
      rw [← Fintype.card_subtype, Fintype.card_congr eFib, Fintype.card_fin]
    rw [hcard i, hcard j]
    omega
  -- Step 2: Helper — given any edge `u ~ v`, deleting `s(u, v)` gives an equal coloring with `c u = c v`,
  -- leaving a hole coloring on `V \ {v}` where `c u` has size `s - 1` and other classes have size `s`.
  have hhole_of_edge : ∀ {u v : V}, G.Adj u v →
      ∃ (c₀ : {x : V // x ≠ v} → Fin r) (i₀ : Fin r),
        (∀ a b, (G.induce {x : V | x ≠ v}).Adj a b → c₀ a ≠ c₀ b) ∧
        (Finset.univ.filter (fun x => c₀ x = i₀)).card + 1 = s ∧
        ∀ j : Fin r, j ≠ i₀ → (Finset.univ.filter (fun x => c₀ x = j)).card = s := by
    intro u v huv
    let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
    have hle : G' ≤ G := G.deleteEdges_le {s(u, v)}
    have hr1 : 1 ≤ r := by have := hmin.hr; omega
    have hadm' : IsAdmissible r G' := hmin.hadm.of_le hr1 hle
    have hlt : Nat.card G'.edgeSet < Nat.card G.edgeSet := card_edgeSet_deleteEdges_lt G huv
    obtain ⟨c, hc_eq⟩ := hmin.hmin_e G' hlt hadm'
    have hc_equal : IsEqualColoring G' r s c :=
      isEqualColoring_of_equitablyColorableFin (by omega) hmin.hcard hc_eq
    -- `c u = c v`, else `c` would be a proper equal coloring of `G`.
    have hcuv : c u = c v := by
      by_contra hne
      apply hmin.hfail
      refine ⟨c, ?_, hc_eq.2⟩
      intro a b hab
      by_cases hpair : s(a, b) = s(u, v)
      · rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact Ne.symm hne
      · exact hc_equal.1 a b (SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa using hpair⟩)
    refine ⟨fun x => c x.1, c v, ?_, ?_, ?_⟩
    · intro a b hab
      have hne_pair : s(a.1, b.1) ≠ s(u, v) := by
        intro hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact b.2 hb
        · exact a.2 ha
      exact hc_equal.1 a.1 b.1 (SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa using hne_pair⟩)
    · have hcard_full : (colorClass c (c v)).card = s := hc_equal.2 (c v)
      have hv_mem : v ∈ colorClass c (c v) := by simp [colorClass]
      have hcard_er : ((colorClass c (c v)).erase v).card + 1 = s := by
        rw [Finset.card_erase_add_one hv_mem, hcard_full]
      have hbij : (Finset.univ.filter (fun x : {x : V // x ≠ v} => c x.1 = c v)).card =
          ((colorClass c (c v)).erase v).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_erase.mpr ⟨x.2, by simp [colorClass, hx]⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro y hy
          rcases Finset.mem_erase.mp hy with ⟨hne, hmem⟩
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact ⟨⟨y, hne⟩, by simp [hmem], rfl⟩
      change (Finset.univ.filter (fun x : {x : V // x ≠ v} => c x.1 = c v)).card + 1 = s
      rw [hbij]
      exact hcard_er
    · intro j hj
      have hcard_full : (colorClass c j).card = s := hc_equal.2 j
      have hbij : (Finset.univ.filter (fun x : {x : V // x ≠ v} => c x.1 = j)).card =
          (colorClass c j).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp [colorClass, hx]
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro y hy
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hne : y ≠ v := fun hEq => hj (hy.symm.trans (congrArg c hEq))
          exact ⟨⟨y, hne⟩, by simp [hy], rfl⟩
      rw [hbij, hcard_full]
  -- Step 3: Split into Case A (there is a large vertex) and Case B (`Δ(G) ≤ r`).
  by_cases hlarge : ∃ u : V, IsLarge G r u
  · -- Case A: pick a large vertex `u`, an edge `u ~ v`; then `v` is low (`deg v < r`), so `v` has a free color.
    rcases hlarge with ⟨u, hu⟩
    have hu_pos : 0 < G.degree u := by unfold IsLarge at hu; have := hmin.hr; omega
    have hne_u : (G.neighborFinset u).Nonempty :=
      Finset.card_pos.mp (by rwa [SimpleGraph.card_neighborFinset_eq_degree])
    rcases hne_u with ⟨v, hv⟩
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    have hv_low : G.degree v < r := ore_neighbor_low hmin.hadm.1 huv hu
    obtain ⟨c₀, i₀, hc₀_prop, hc₀_i0, hc₀_other⟩ := hhole_of_edge huv
    -- Colors used by neighbors of `v` form a finset of size `≤ G.degree v < r`.
    let usedColors : Finset (Fin r) :=
      (G.neighborFinset v).attach.image (fun x => c₀ ⟨x.1, ((G.mem_neighborFinset v x.1).mp x.2).ne.symm⟩)
    have hused_lt : usedColors.card < (Finset.univ : Finset (Fin r)).card := by
      have h1 : usedColors.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
      rw [Finset.card_attach, SimpleGraph.card_neighborFinset_eq_degree] at h1
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hne_free : ((Finset.univ : Finset (Fin r)) \ usedColors).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin r)) ⊆ usedColors := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      omega
    rcases hne_free with ⟨k, hk⟩
    have hk_not : k ∉ usedColors := (Finset.mem_sdiff.mp hk).2
    let c : V → Fin r := fun x => if hx : x = v then k else c₀ ⟨x, hx⟩
    have hc_prop : IsProper G c := by
      intro a b hab
      by_cases ha : a = v
      · subst ha
        have hb : b ≠ a := hab.ne.symm
        simp only [c, dite_eq_left, dite_eq_right, hb, not_false_eq_true]
        intro hEq
        apply hk_not
        exact Finset.mem_image.mpr ⟨⟨b, (G.mem_neighborFinset a b).mpr hab⟩, Finset.mem_attach _ _, hEq.symm⟩
      · by_cases hb : b = v
        · subst hb
          simp only [c, ha, ↓reduceDIte]
          intro hEq
          apply hk_not
          exact Finset.mem_image.mpr ⟨⟨a, (G.mem_neighborFinset b a).mpr hab.symm⟩, Finset.mem_attach _ _, hEq⟩
        · simp only [c, ha, hb, ↓reduceDIte]
          exact hc₀_prop ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hcard_k : (colorClass c k).card = (Finset.univ.filter (fun x : {x : V // x ≠ v} => c₀ x = k)).card + 1 := by
      have hv_in : v ∈ colorClass c k := by simp [colorClass, c]
      rw [← Finset.card_erase_add_one hv_in]
      congr 1
      refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_erase.mp hy).1⟩) ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hne, hmem⟩
        simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c, hne, ↓reduceDIte] at hmem
        simp [hmem]
      · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨x.1, Finset.mem_erase.mpr ⟨x.2, by simp [colorClass, c, x.2, hx]⟩, rfl⟩
    have hcard_ne : ∀ j : Fin r, j ≠ k →
        (colorClass c j).card = (Finset.univ.filter (fun x : {x : V // x ≠ v} => c₀ x = j)).card := by
      intro j hjk
      refine Finset.card_bij (fun y hy => ⟨y, by
        intro hEq; subst hEq
        simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c, ↓reduceDIte] at hy
        exact hjk hy.symm⟩) ?_ ?_ ?_
      · intro y hy
        have hne : y ≠ v := by
          intro hEq; subst hEq
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c, ↓reduceDIte] at hy
          exact hjk hy.symm
        simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c, hne, ↓reduceDIte] at hy
        simp [hy]
      · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨x.1, by simp [colorClass, c, x.2, hx], rfl⟩
    by_cases hki0 : k = i₀
    · exfalso
      apply hmin.hfail
      refine IsEqualColoring.equitablyColorableFin (s := s) ⟨hc_prop, fun j => ?_⟩
      by_cases hjk : j = k
      · subst hjk; rw [hcard_k, hki0]; exact hc₀_i0
      · rw [hcard_ne j hjk]; exact hc₀_other j (by rwa [← hki0])
    · refine ⟨c, i₀, k, Ne.symm hki0, hc_prop, ?_, ?_, ?_⟩
      · rw [hcard_ne i₀ (Ne.symm hki0)]; exact hc₀_i0
      · rw [hcard_k, hc₀_other k hki0]
      · intro j hj1 hj2; rw [hcard_ne j hj2]; exact hc₀_other j hj1
  · -- Case B: `Δ(G) ≤ r`. Apply the Kostochka–Nakprasit vertex extension lemma directly!
    push Not at hlarge
    have hmax : G.maxDegree ≤ r := G.maxDegree_le_of_forall_degree_le r (fun v => Nat.le_of_not_lt (hlarge v))
    have hr1 : 1 ≤ r := by have := hmin.hr; omega
    have hcf : G.CliqueFree (r + 1) := hmin.hadm.cliqueFree hr1
    rcases hexEdge with ⟨u, v, huv⟩
    obtain ⟨c₀, i₀, hc₀_prop, hc₀_i0, hc₀_other⟩ := hhole_of_edge huv
    have hres := KKOre.KNExtension.kn_vertex_extension G hmin.hr (by have := hmin.hs; omega)
      hmin.hcard hmax hcf v ⟨c₀, hc₀_prop, i₀, hc₀_i0, hc₀_other⟩
    rcases hres with heq | hnear
    · exact False.elim (hmin.hfail heq)
    · exact hnear

end HoleLemma

end KKOre
