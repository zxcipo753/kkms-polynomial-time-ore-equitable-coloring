module

public import KKMS.StrictSpace

@[expose] public section

namespace KKMS

open SimpleGraph Finset

lemma factor_charges {n k m : ℕ} {c : StrictSpaceCost}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 2 * m ≤ n ^ 2) (hv : c.Valid n k m) :
    n ^ 2 + c.space_words n k ≤ 600 * n ^ 2 ∧
    n ^ 2 + c.indexedWork n k ≤ 4801 * k * n ^ 2 := by
  obtain ⟨_, _, hw, _, _, ht⟩ := hv
  have hs : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hn
  refine ⟨by omega, ?_⟩
  have h1 : n ^ 2 ≤ k * n ^ 2 := Nat.le_mul_of_pos_left _ hk
  have h2 : 4800 * min k n * n ^ 2 ≤ 4800 * k * n ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (min_le_left _ _))
  calc _ ≤ k * n ^ 2 + 4800 * k * n ^ 2 := Nat.add_le_add h1 (ht.trans h2)
       _ = _ := by ring

theorem corollary1_2_cliqueFactorSpace : SpecGate.Corollary1_2_CliqueFactorSpaceStmt := by
  refine ⟨fun k s hk hs J _ => strictOreSpace (k * s) k (Nat.mul_pos hk hs) hk Jᶜ, ?_⟩
  intro k s hk hs J _ hdegJ
  have hn : 1 ≤ k * s := Nat.mul_pos hk hs
  have hdegC : ∀ u : Fin (k * s), Jᶜ.degree u + J.degree u = k * s - 1 := by
    intro u
    classical
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (Jᶜ.neighborFinset u) (J.neighborFinset u) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rw [SimpleGraph.mem_neighborFinset] at h1 h2
      exact h1.2 h2
    have hunion : Jᶜ.neighborFinset u ∪ J.neighborFinset u = Finset.univ.erase u := by
      ext v
      simp only [mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj, mem_erase, mem_univ, and_true]
      by_cases huv : u = v
      · subst huv; simp
      · by_cases hadj : J.Adj u v <;> simp [huv, Ne.symm huv, hadj]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
  have hOreC : HasOreDegreeLe Jᶜ (2 * k - 1) := by
    intro u v huv
    have hne : u ≠ v := huv.1
    have hnadj : ¬ J.Adj u v := huv.2
    have hu := hdegC u
    have hv := hdegC v
    have hJ := hdegJ u v hne hnadj
    omega
  obtain ⟨heq, hfc, hv⟩ := strictOreSpace_spec (k * s) k hn hk Jᶜ hOreC
  have hdiv : (k * s) / k = s := Nat.mul_div_right s (by omega)
  have hceil : (k * s + k - 1) / k = s := by
    have : k * s + k - 1 = k * s + (k - 1) := by omega
    rw [this, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt (by omega : k - 1 < k), add_zero]
  have hm := rowVolume_le Jᶜ
  rw [rowVolume_eq] at hm
  refine ⟨⟨?_, ?_⟩, hv, ?_, factor_charges hn hk hm hv⟩
  · intro i
    have h := hfc.2 i
    rw [Fintype.card_fin, hdiv, hceil] at h
    exact h.elim id id
  · intro u v hne hcol
    by_contra hnadj
    exact heq.1 u v ⟨hne, hnadj⟩ hcol
  · by_cases hd : k * s ≤ k
    · simp only [strictOreSpace, indexedColor_eq, strictOreColor, dite_eq_left hd]
    · exact (hv.2.2.2.2.1 (by omega)).1.trans (congrArg (k * ·) hceil)

lemma backEdgeCount {n : ℕ} (D : LooplessDigraph (Fin n)) [DecidableRel D.adj]
    (ord : Fin n → Fin n) :
    (backArcGraph D ord).edgeFinset.card = totalBackArcs D ord := by
  have hd (v : Fin n) : (backArcGraph D ord).degree v = backInc D ord v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hrow : (backArcGraph D ord).neighborFinset v =
        Finset.univ.filter (fun u => D.adj v u ∧ (ord u).val < (ord v).val) ∪
        Finset.univ.filter (fun u => D.adj u v ∧ (ord v).val < (ord u).val) := by
      ext u
      rw [SimpleGraph.mem_neighborFinset]
      simp only [mem_union, mem_filter, mem_univ, true_and]
      rfl
    unfold backInc
    rw [hrow, card_union_of_disjoint]
    exact disjoint_left.mpr (fun _ h h' => lt_asymm (mem_filter.mp h).2.2 (mem_filter.mp h').2.2)
  have hin : (∑ v : Fin n, (Finset.univ.filter
      (fun u => D.adj u v ∧ (ord v).val < (ord u).val)).card) = totalBackArcs D ord := by
    unfold totalBackArcs
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have h := rowVolume_eq (backArcGraph D ord)
  unfold rowVolume at h
  simp_rw [hd, backInc] at h
  rw [Finset.sum_add_distrib, hin] at h
  change totalBackArcs D ord + totalBackArcs D ord = _ at h
  omega

def digraphSpace (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] :
    (Fin n → Fin k) × ℕ × (Fin n → Fin n) × StrictSpaceCost :=
  let (ord, moves) := reorderLoop hn D (n ^ 2) id 0
  let (c, cost) := strictOreSpace n k hn (by omega) (backArcGraph D ord)
  (c, moves, ord, cost)

theorem corollary1_3_digraphOHS1 : SpecGate.Corollary1_3_DigraphOHS1Stmt := by
  refine ⟨digraphSpace, ?_⟩
  intro n k hn hk D _ hmu
  unfold digraphSpace
  have hre := reorderLoop_spec hn D (n ^ 2) id 0 Function.injective_id (totalBackArcs_le_sq D id)
  cases hres1 : reorderLoop hn D (n ^ 2) id 0 with
  | mk ord moves =>
    rw [hres1] at hre
    dsimp only
    obtain ⟨hinj, hback_le, hmoves_le⟩ := hre
    set Gback := backArcGraph D ord
    have hdeg_le : ∀ v : Fin n, Gback.degree v ≤ D.mu v := by
      intro v
      classical
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : Gback.neighborFinset v ⊆
          Finset.univ.filter (fun u => D.adj v u ∧ (ord u).val < (ord v).val) ∪
          Finset.univ.filter (fun u => D.adj u v ∧ (ord v).val < (ord u).val) := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        simp only [mem_union, mem_filter, mem_univ, true_and]
        exact hu
      have hle : (Gback.neighborFinset v).card ≤ backInc D ord v :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      exact le_trans hle (hback_le v)
    have hOreB : HasOreDegreeLe Gback (2 * k - 1) := by
      intro x y hxy
      have hdx := hdeg_le x
      have hdy := hdeg_le y
      rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := hmu x y h1; omega
      · have := hmu y x h1; omega
    have hcol := strictOreSpace_spec n k hn (by omega) Gback hOreB
    cases hres2 : strictOreSpace n k hn (by omega) Gback with
    | mk c cost =>
      rw [hres2] at hcol
      dsimp only
      obtain ⟨heq, _, hval⟩ := hcol
      have hcount : Gback.edgeFinset.card = totalBackArcs D ord := backEdgeCount D ord
      rw [hcount] at hval
      refine ⟨⟨?_, heq.2⟩, hinj, le_trans hmoves_le (by have := totalBackArcs_le_sq D id; omega), hval⟩
      intro i
      -- Every arc inside color class `i` goes strictly forward in `ord`!
      have hfwd : ∀ u v : Fin n, c u = i → c v = i → D.adj u v → (ord u).val < (ord v).val := by
        intro u v hcu hcv huv
        have hne : u ≠ v := fun h => D.loopless u (h ▸ huv)
        have hord_ne : (ord u).val ≠ (ord v).val := fun h => hne (hinj (Fin.ext h))
        by_contra hnot
        have hlt : (ord v).val < (ord u).val := by omega
        exact heq.1 u v (Or.inl ⟨huv, hlt⟩) (hcu.trans hcv.symm)
      -- By induction on `DigraphPathIn`, every directed path inside class `i` strictly increases `ord`!
      have hpath_lt : ∀ {u w : Fin n} {m : ℕ},
          DigraphPathIn D {x : Fin n | c x = i} u w m → (ord u).val < (ord w).val := by
        intro u w m hp
        induction hp with
        | step hu hv huv => exact hfwd _ _ hu hv huv
        | @cons u' v' w' m' hu huv hrest ih =>
          have hv : c v' = i := by
            cases hrest with
            | step hv' _ _ => exact hv'
            | cons hv' _ _ => exact hv'
          exact lt_trans (hfwd u' v' hu hv huv) ih
      intro v m _ hp
      exact lt_irrefl (ord v).val (hpath_lt hp)

lemma biclique_attains {k m : ℕ} (hp : 1 ≤ m) (hlt : m < 2 * k) :
    SpecGate.AttainsOre (completeBipartiteGraph (Fin m) (Fin (2 * k - m))) (2 * k) := by
  refine ⟨⟨Sum.inl ⟨0, hp⟩, Sum.inr ⟨0, by omega⟩, by simp [completeBipartiteGraph]⟩, ?_⟩
  intro u v huv
  cases u <;> cases v
  · simp [completeBipartiteGraph] at huv
  · rw [completeBipartiteGraph_degree_inl, completeBipartiteGraph_degree_inr]; omega
  · rw [completeBipartiteGraph_degree_inr, completeBipartiteGraph_degree_inl]; omega
  · simp [completeBipartiteGraph] at huv

theorem proposition1_4_sharpness : SpecGate.Proposition1_4_SharpnessStmt := by
  refine ⟨proposition1_6_sharpness, ?_⟩
  intro k hk
  refine ⟨?_, fun _ _ hp hlt => biclique_attains hp hlt, biclique_attains (by decide) (by omega)⟩
  have hd (u : Fin (k + 1)) : (completeGraph (Fin (k + 1))).degree u = k := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hs : (completeGraph (Fin (k + 1))).neighborFinset u = univ.erase u := by
      ext v
      simp [ne_comm]
    rw [hs, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
    omega
  refine ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩, fun u v _ => ?_⟩
  · exact fun he => Nat.zero_ne_one (congrArg Fin.val he)
  · rw [hd, hd, two_mul]

end KKMS
