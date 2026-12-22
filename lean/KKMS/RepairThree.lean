module

public import KKMS.EqualityReduce
public import KKMS.TwoColorOrient

@[expose] public section

/-!
# Complete Ordinary Three-Color Construction (`Section 7.3`, Proposition 7.5)

Implements Section 7.3 of the manuscript:
1. **Bipartite subdivision peeling (`excess_core_exists`)**: extracts the minimum-degree-2 core
   `(M_T, M_L)` from any excess component of `G[T ∪ L]` and exhibits two distinct degree-3
   vertices `x, x' ∈ M_T` seeing only `M_L ⊆ L`.
2. **Proposition 7.5 (`prop:three`, `repairNearThree`)**: on any admissible triangle-free graph
   of maximum degree `≤ 3`, every near 3-coloring is repaired to an equal 3-coloring by a move
   path (`findMovePath` + `applyMovePath`) or the bounded three-class search (`threeClassEdits`).
3. **Edge-insertion driver (`solveResidualThree`)** and **complete ordinary 3-color solver
   (`solveOrdinaryThree`)**: wires `solveResidualThree` into `section6Solve 3` to construct an
   equal 3-coloring of every admissible graph on `V` with `|V| = 3 * s`.
-/

namespace KKMS

open SimpleGraph Finset

section RepairThree

variable {N : ℕ}

/-! ### 1. Bipartite Subdivision Peeling Helper -/

/-- Peel vertices of degree `≤ 1` in `(A, B)` (deleting each such `u ∈ A` together with its at most
one neighbor in `B`), preserving `A.card < B.card` and `∀ y ∈ B, degIn G A y = 2`. -/
lemma peel_excess_subdivision (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (A B : Finset (Fin N)),
      A.card ≤ k →
      Disjoint A B →
      A.card < B.card →
      (∀ y ∈ B, degIn G A y = 2) →
      ∃ M_A M_B : Finset (Fin N),
        M_A ⊆ A ∧ M_B ⊆ B ∧
        M_A.card < M_B.card ∧
        (∀ y ∈ M_B, nbrsIn G A y = nbrsIn G M_A y ∧ degIn G M_A y = 2) ∧
        (∀ u ∈ M_A, 2 ≤ degIn G M_B u) := by
  intro k
  induction k with
  | zero =>
    intro A B hAk _ hlt hdeg2
    have hAe : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hAe
    obtain ⟨y, hyB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have h2 := hdeg2 y hyB
    unfold degIn nbrsIn at h2; simp at h2
  | succ k ih =>
    intro A B hAk hdisj hlt hdeg2
    by_cases hex : ∃ u ∈ A, degIn G B u ≤ 1
    · obtain ⟨u, huA, hdu1⟩ := hex
      set A' := A.erase u
      set B' := B \ nbrsIn G B u
      have hA'sub : A' ⊆ A := Finset.erase_subset u A
      have hB'sub : B' ⊆ B := Finset.sdiff_subset
      have hA'card : A'.card = A.card - 1 := Finset.card_erase_of_mem huA
      have hB'card : B.card - 1 ≤ B'.card := by
        have hsub : nbrsIn G B u ⊆ B := fun y hy => ((mem_nbrsIn G).mp hy).1
        rw [Finset.card_sdiff_of_subset hsub]
        unfold degIn at hdu1; omega
      have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u, huA⟩
      have hdeg2' : ∀ y ∈ B', degIn G A' y = 2 := by
        intro y hy
        have ⟨hyB, hynot⟩ := Finset.mem_sdiff.mp hy
        have hnotadj : ¬ G.Adj u y := fun hadj => hynot ((mem_nbrsIn G).mpr ⟨hyB, hadj⟩)
        have hnbr_eq : nbrsIn G A' y = nbrsIn G A y := by
          ext z; simp only [A', mem_nbrsIn, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hzA⟩, hyz⟩; exact ⟨hzA, hyz⟩
          · rintro ⟨hzA, hyz⟩
            exact ⟨⟨fun h => hnotadj (h ▸ hyz.symm), hzA⟩, hyz⟩
        unfold degIn; rw [hnbr_eq]; exact hdeg2 y hyB
      obtain ⟨M_A, M_B, hMA, hMB, hMlt, hMB_nbr, hMA_deg⟩ :=
        ih A' B' (by omega) (Disjoint.mono hA'sub hB'sub hdisj) (by omega) hdeg2'
      refine ⟨M_A, M_B, Subset.trans hMA hA'sub, Subset.trans hMB hB'sub, hMlt, fun y hy => ?_, hMA_deg⟩
      have hyB' := hMB hy
      have ⟨hyB, hynot⟩ := Finset.mem_sdiff.mp hyB'
      have hnotadj : ¬ G.Adj u y := fun hadj => hynot ((mem_nbrsIn G).mpr ⟨hyB, hadj⟩)
      have hnbr_eq : nbrsIn G A' y = nbrsIn G A y := by
        ext z; simp only [A', mem_nbrsIn, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hzA⟩, hyz⟩; exact ⟨hzA, hyz⟩
        · rintro ⟨hzA, hyz⟩; exact ⟨⟨fun h => hnotadj (h ▸ hyz.symm), hzA⟩, hyz⟩
      have h1 := hMB_nbr y hy
      exact ⟨hnbr_eq.symm.trans h1.1, h1.2⟩
    · push Not at hex
      exact ⟨A, B, Subset.rfl, Subset.rfl, hlt, fun y hy => ⟨rfl, hdeg2 y hy⟩, fun u hu => by
        have := hex u hu; omega⟩

/-- Excess-core extraction lemma used twice in Proposition 7.5 (`prop:three`):
given independent `(S₀, T₀, L)` partitioning `V` with sizes `(s - 1, s, s + 1)`, `Δ(G[V]) ≤ 3`,
every `y ∈ L` seeing both `S₀` and `T₀`, `Mov₀ = {u ∈ T₀ | no neighbor in S₀}` nonempty, and
no `m ∈ Mov₀` allowing `(T₀.erase m) ∪ L` to balance in two colors, there exist subsets
`M_T ⊆ T₀`, `M_L ⊆ L` and distinct `x, x' ∈ M_T` such that every `y ∈ M_L` has both its
`T₀`-neighbors in `M_T`, every `u ∈ M_T` has `2 ≤ degIn G M_L u ≤ 3`, and
`degIn G M_L x = degIn G M_L x' = 3`. -/
lemma excess_core_exists (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S0 T0 L : Finset (Fin N)} {s : ℕ}
    (hpart : S0 ∪ T0 ∪ L = V)
    (hST : Disjoint S0 T0) (hSL : Disjoint S0 L) (hTL : Disjoint T0 L)
    (_hSi : IsIndep G S0) (hTi : IsIndep G T0) (hLi : IsIndep G L)
    (_hSc : S0.card + 1 = s) (hTc : T0.card = s) (hLc : L.card = s + 1)
    (hDeg3 : ∀ v ∈ V, degIn G V v ≤ 3)
    (hLseeS : ∀ y ∈ L, ∃ w ∈ S0, G.Adj y w)
    (hLseeT : ∀ y ∈ L, ∃ w ∈ T0, G.Adj y w)
    (hMovNe : (T0.filter (fun u => ∀ w ∈ S0, ¬ G.Adj u w)).Nonempty)
    (hNoBal : ∀ m ∈ T0.filter (fun u => ∀ w ∈ S0, ¬ G.Adj u w),
      ¬ ∃ P : Finset (Fin N), P ⊆ T0.erase m ∪ L ∧ P.card = s ∧
        IsIndep G P ∧ IsIndep G ((T0.erase m ∪ L) \ P)) :
    ∃ M_T M_L : Finset (Fin N),
      M_T ⊆ T0 ∧ M_L ⊆ L ∧
      (∀ y ∈ M_L, nbrsIn G T0 y = nbrsIn G M_T y ∧ degIn G M_T y = 2) ∧
      (∀ u ∈ M_T, 2 ≤ degIn G M_L u ∧ degIn G M_L u ≤ 3) ∧
      ∃ x ∈ M_T, ∃ x' ∈ M_T, x ≠ x' ∧ degIn G M_L x = 3 ∧ degIn G M_L x' = 3 := by
  set Mov := T0.filter (fun u => ∀ w ∈ S0, ¬ G.Adj u w)
  have hS0V : S0 ⊆ V := hpart ▸ Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hT0V : T0 ⊆ V := hpart ▸ Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hLV : L ⊆ V := hpart ▸ Finset.subset_union_right
  -- Every `y ∈ L` sees `S0`, so `1 ≤ degIn G T0 y ≤ 2`!
  have hLdeg : ∀ y ∈ L, 1 ≤ degIn G T0 y ∧ degIn G T0 y ≤ 2 := by
    intro y hy
    obtain ⟨wT, hwT, hywT⟩ := hLseeT y hy
    obtain ⟨wS, hwS, hywS⟩ := hLseeS y hy
    have hge1 : 1 ≤ degIn G T0 y := Finset.card_pos.mpr ⟨wT, (mem_nbrsIn G).mpr ⟨hwT, hywT⟩⟩
    have hsub : insert wS (nbrsIn G T0 y) ⊆ nbrsIn G V y := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (mem_nbrsIn G).mpr ⟨hS0V hwS, hywS⟩
      · exact (mem_nbrsIn G).mpr ⟨hT0V ((mem_nbrsIn G).mp hz').1, ((mem_nbrsIn G).mp hz').2⟩
    have hwSnot : wS ∉ nbrsIn G T0 y := fun hm =>
      Finset.disjoint_left.mp hST hwS ((mem_nbrsIn G).mp hm).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hwSnot] at hle
    refine ⟨hge1, ?_⟩
    have h3 := hDeg3 y (hLV hy); unfold degIn at h3 ⊢; omega
  -- Every `u ∈ T0 \ Mov` sees `S0`, so `degIn G L u ≤ 2`!
  have hImmovDeg : ∀ u ∈ T0 \ Mov, degIn G L u ≤ 2 := by
    intro u hu
    have ⟨huT, huNotM⟩ := Finset.mem_sdiff.mp hu
    have hexS : ∃ w ∈ S0, G.Adj u w := by
      by_contra hno; push Not at hno
      exact huNotM (Finset.mem_filter.mpr ⟨huT, hno⟩)
    obtain ⟨wS, hwS, huwS⟩ := hexS
    have hsub : insert wS (nbrsIn G L u) ⊆ nbrsIn G V u := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (mem_nbrsIn G).mpr ⟨hS0V hwS, huwS⟩
      · exact (mem_nbrsIn G).mpr ⟨hLV ((mem_nbrsIn G).mp hz').1, ((mem_nbrsIn G).mp hz').2⟩
    have hwSnot : wS ∉ nbrsIn G L u := fun hm =>
      Finset.disjoint_left.mp hSL hwS ((mem_nbrsIn G).mp hm).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hwSnot] at hle
    have h3 := hDeg3 u (hT0V huT); unfold degIn at h3 ⊢; omega
  -- Find a component `C* ∈ componentsOf G (T0 ∪ L)` with `(C* ∩ T0).card < (C* ∩ L).card`!
  obtain ⟨hprops, hpw, hcov⟩ := componentsOf_spec G (T0 ∪ L)
  have hex_comp : ∃ C ∈ componentsOf G (T0 ∪ L), (C ∩ T0).card < (C ∩ L).card := by
    by_contra hall_le
    push Not at hall_le
    have hsum_le : ∀ (cs : List (Finset (Fin N))),
        cs.Pairwise Disjoint →
        (∀ C ∈ cs, (C ∩ L).card ≤ (C ∩ T0).card) →
        ((cs.foldr (· ∪ ·) ∅) ∩ L).card ≤ ((cs.foldr (· ∪ ·) ∅) ∩ T0).card := by
      intro cs; induction cs with
      | nil => intro _ _; simp
      | cons C tl ih =>
        intro hpl hle
        have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpl
        have hrec := ih hpt (fun D hD => hle D (List.mem_cons_of_mem C hD))
        have hCdisj : Disjoint C (tl.foldr (· ∪ ·) ∅) := by
          clear hrec ih hle hpt hpl
          induction tl with
          | nil => simp
          | cons D tl' ihd =>
            exact Finset.disjoint_union_right.mpr
              ⟨hph D List.mem_cons_self, ihd (fun E hE => hph E (List.mem_cons_of_mem D hE))⟩
        simp only [List.foldr_cons, Finset.union_inter_distrib_right]
        rw [Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hCdisj),
            Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hCdisj)]
        have h1 := hle C List.mem_cons_self
        omega
    have hle_all := hsum_le (componentsOf G (T0 ∪ L)) hpw hall_le
    rw [hcov] at hle_all
    have h1 : (T0 ∪ L) ∩ L = L := Finset.inter_eq_right.mpr Finset.subset_union_right
    have h2 : (T0 ∪ L) ∩ T0 = T0 := Finset.inter_eq_right.mpr Finset.subset_union_left
    rw [h1, h2] at hle_all; omega
  obtain ⟨C, hCmem, hCexc⟩ := hex_comp
  obtain ⟨hCsub, _, hCcl, hCconn⟩ := hprops C hCmem
  -- By `lem_largepath`, every `y ∈ C ∩ L` has `degIn G T0 y = 2` (and `nbrsIn G T0 y ⊆ C ∩ T0`)!
  have hCdeg2 : ∀ y ∈ C ∩ L, degIn G (C ∩ T0) y = 2 := by
    intro y hy
    have ⟨hyC, hyL⟩ := Finset.mem_inter.mp hy
    have h12 := hLdeg y hyL
    have hne1 : degIn G T0 y ≠ 1 := by
      intro hd1
      have hlp := lem_largepath G hTL hTi hLi (by omega) hLdeg (Finset.filter_subset _ _) hMovNe
        hImmovDeg (fun m hm => by simpa [hTc] using hNoBal m hm) hCsub hCcl hCconn hyC hyL hd1
      omega
    have hd2 : degIn G T0 y = 2 := by omega
    have hnbr_eq : nbrsIn G (C ∩ T0) y = nbrsIn G T0 y := by
      ext z; simp only [mem_nbrsIn, Finset.mem_inter]
      exact ⟨fun ⟨⟨_, hzT⟩, hyz⟩ => ⟨hzT, hyz⟩,
             fun ⟨hzT, hyz⟩ => ⟨⟨hCcl y hyC z (Finset.mem_union_left L hzT) hyz, hzT⟩, hyz⟩⟩
    unfold degIn; rw [hnbr_eq]; exact hd2
  -- Peel `(C ∩ T0, C ∩ L)` to minimum degree `≥ 2` core `(M_T, M_L)`!
  obtain ⟨M_T, M_L, hMT_sub, hML_sub, hMlt, hML_nbr, hMT_deg2⟩ :=
    peel_excess_subdivision G (C ∩ T0).card (C ∩ T0) (C ∩ L) le_rfl
      (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hTL) hCexc hCdeg2
  have hMT_T0 : M_T ⊆ T0 := Subset.trans hMT_sub Finset.inter_subset_right
  have hML_L : M_L ⊆ L := Subset.trans hML_sub Finset.inter_subset_right
  have hML_T0_nbr : ∀ y ∈ M_L, nbrsIn G T0 y = nbrsIn G M_T y ∧ degIn G M_T y = 2 := by
    intro y hy
    have ⟨hyC, hyL⟩ := Finset.mem_inter.mp (hML_sub hy)
    have hCT_eq : nbrsIn G (C ∩ T0) y = nbrsIn G T0 y := by
      ext z; simp only [mem_nbrsIn, Finset.mem_inter]
      exact ⟨fun ⟨⟨_, hzT⟩, hyz⟩ => ⟨hzT, hyz⟩,
             fun ⟨hzT, hyz⟩ => ⟨⟨hCcl y hyC z (Finset.mem_union_left L hzT) hyz, hzT⟩, hyz⟩⟩
    have h1 := hML_nbr y hy
    exact ⟨hCT_eq.symm.trans h1.1, h1.2⟩
  have hMT_deg3 : ∀ u ∈ M_T, degIn G M_L u ≤ 3 := fun u hu =>
    le_trans (degIn_mono G (Subset.trans hML_L hLV) u) (hDeg3 u (hT0V (hMT_T0 hu)))
  -- Edge-count sum: `∑ u ∈ M_T, degIn G M_L u = 2 * M_L.card ≥ 2 * M_T.card + 2`!
  have hsum_eq : ∑ u ∈ M_T, degIn G M_L u = 2 * M_L.card := by
    have hdisjM : Disjoint M_T M_L := Disjoint.mono hMT_T0 hML_L hTL
    have hMTi : IsIndep G M_T := fun x hx y hy => hTi x (hMT_T0 hx) y (hMT_T0 hy)
    have hMLi : IsIndep G M_L := fun x hx y hy => hLi x (hML_L hx) y (hML_L hy)
    have hsym := sum_degIn_bipartite_eq G hdisjM hMTi hMLi
    have hL_side : ∑ y ∈ M_L, degIn G (M_T ∪ M_L) y = 2 * M_L.card := by
      calc ∑ y ∈ M_L, degIn G (M_T ∪ M_L) y
          = ∑ y ∈ M_L, degIn G M_T y := Finset.sum_congr rfl (fun y hy => by
              unfold degIn; congr 1; ext z; simp only [mem_nbrsIn, Finset.mem_union]
              constructor
              · rintro ⟨hzT | hzL, hyz⟩
                · exact ⟨hzT, hyz⟩
                · exact absurd hyz (hMLi y hy z hzL)
              · rintro ⟨hzT, hyz⟩; exact ⟨Or.inl hzT, hyz⟩)
        _ = ∑ _y ∈ M_L, 2 := Finset.sum_congr rfl (fun y hy => (hML_T0_nbr y hy).2)
        _ = 2 * M_L.card := by simp [Nat.mul_comm]
    have hT_side : ∑ u ∈ M_T, degIn G (M_T ∪ M_L) u = ∑ u ∈ M_T, degIn G M_L u := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      unfold degIn; congr 1; ext z; simp only [mem_nbrsIn, Finset.mem_union]
      constructor
      · rintro ⟨hzT | hzL, huz⟩
        · exact absurd huz (hMTi u hu z hzT)
        · exact ⟨hzL, huz⟩
      · rintro ⟨hzL, huz⟩; exact ⟨Or.inr hzL, huz⟩
    omega
  -- Therefore `(M_T.filter (fun u => degIn G M_L u = 3)).card ≥ 2`!
  set Deg3 := M_T.filter (fun u => degIn G M_L u = 3)
  have hDeg3_ge2 : 2 ≤ Deg3.card := by
    have hsum_le : ∑ u ∈ M_T, degIn G M_L u ≤ 2 * M_T.card + Deg3.card := by
      have hsplit : ∑ u ∈ M_T, degIn G M_L u =
          ∑ u ∈ M_T, 2 + ∑ u ∈ M_T, (degIn G M_L u - 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun u hu => (Nat.add_sub_of_le (hMT_deg2 u hu)).symm)
      have hrem : ∑ u ∈ M_T, (degIn G M_L u - 2) ≤ Deg3.card := by
        calc ∑ u ∈ M_T, (degIn G M_L u - 2)
            ≤ ∑ u ∈ M_T, (if degIn G M_L u = 3 then 1 else 0) :=
              Finset.sum_le_sum (fun u hu => by
                have h2 := hMT_deg2 u hu; have h3 := hMT_deg3 u hu
                split_ifs with heq <;> omega)
          _ = Deg3.card := by simp [Deg3]
      have h2m : ∑ _u ∈ M_T, 2 = 2 * M_T.card := by simp [Nat.mul_comm]
      omega
    omega
  obtain ⟨x, hx3, x', hx'3, hxx'⟩ := Finset.one_lt_card.mp (by omega : 1 < Deg3.card)
  exact ⟨M_T, M_L, hMT_T0, hML_L, hML_T0_nbr, fun u hu => ⟨hMT_deg2 u hu, hMT_deg3 u hu⟩,
    x, (Finset.mem_filter.mp hx3).1, x', (Finset.mem_filter.mp hx'3).1, hxx',
    (Finset.mem_filter.mp hx3).2, (Finset.mem_filter.mp hx'3).2⟩

/-! ### 2. Proposition 7.5 (`prop:three`): Repairing Every Near 3-Coloring -/

/-- Turn a 3-way partition `(A, B, C)` of `V` into a coloring `Fin N → Fin 3`. -/
def colorOfThreeSets (A B : Finset (Fin N)) : Fin N → Fin 3 := fun v =>
  if v ∈ A then ⟨0, by decide⟩
  else if v ∈ B then ⟨1, by decide⟩
  else ⟨2, by decide⟩

lemma colorOfThreeSets_spec (G : SimpleGraph (Fin N))
    {V A B C : Finset (Fin N)} {s : ℕ}
    (hcov : A ∪ B ∪ C = V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAc : A.card = s) (hBc : B.card = s) (hCc : C.card = s)
    (hAi : IsIndep G A) (hBi : IsIndep G B) (hCi : IsIndep G C) :
    IsEqualOn G V 3 (colorOfThreeSets A B) := by
  have hcl0 : colorClassOn V (colorOfThreeSets A B) ⟨0, by decide⟩ = A := by
    apply Finset.ext; intro v
    unfold colorClassOn
    rw [Finset.mem_filter]
    simp only [colorOfThreeSets]
    constructor
    · rintro ⟨_, h⟩
      split_ifs at h with h1 h2
      · exact h1
      · simp at h
      · simp at h
    · intro hvA
      exact ⟨hcov ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hvA), by simp [hvA]⟩
  have hcl1 : colorClassOn V (colorOfThreeSets A B) ⟨1, by decide⟩ = B := by
    apply Finset.ext; intro v
    unfold colorClassOn
    rw [Finset.mem_filter]
    simp only [colorOfThreeSets]
    constructor
    · rintro ⟨_, h⟩
      split_ifs at h with h1 h2
      · simp at h
      · exact h2
      · simp at h
    · intro hvB
      have hvNotA : v ∉ A := Finset.disjoint_right.mp hAB hvB
      exact ⟨hcov ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hvB), by simp [hvNotA, hvB]⟩
  have hcl2 : colorClassOn V (colorOfThreeSets A B) ⟨2, by decide⟩ = C := by
    apply Finset.ext; intro v
    unfold colorClassOn
    rw [Finset.mem_filter]
    simp only [colorOfThreeSets]
    constructor
    · rintro ⟨hvV, h⟩
      split_ifs at h with h1 h2
      · simp at h
      · simp at h
      · rcases Finset.mem_union.mp (hcov.symm ▸ hvV) with hABm | hvC
        · rcases Finset.mem_union.mp hABm with hA | hB
          · exact absurd hA h1
          · exact absurd hB h2
        · exact hvC
    · intro hvC
      have hvNotA : v ∉ A := Finset.disjoint_right.mp hAC hvC
      have hvNotB : v ∉ B := Finset.disjoint_right.mp hBC hvC
      exact ⟨hcov ▸ Finset.mem_union_right _ hvC, by simp [hvNotA, hvNotB]⟩
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv heq
    have hmem : ∀ x ∈ V, (colorOfThreeSets A B x = ⟨0, by decide⟩ → x ∈ A) ∧
        (colorOfThreeSets A B x = ⟨1, by decide⟩ → x ∈ B) ∧
        (colorOfThreeSets A B x = ⟨2, by decide⟩ → x ∈ C) := by
      intro x hx
      refine ⟨fun h => hcl0 ▸ Finset.mem_filter.mpr ⟨hx, h⟩,
              fun h => hcl1 ▸ Finset.mem_filter.mpr ⟨hx, h⟩,
              fun h => hcl2 ▸ Finset.mem_filter.mpr ⟨hx, h⟩⟩
    match hcu : colorOfThreeSets A B u with
    | ⟨0, _⟩ => exact hAi u ((hmem u hu).1 hcu) v ((hmem v hv).1 (heq.symm.trans hcu)) huv
    | ⟨1, _⟩ => exact hBi u ((hmem u hu).2.1 hcu) v ((hmem v hv).2.1 (heq.symm.trans hcu)) huv
    | ⟨2, _⟩ => exact hCi u ((hmem u hu).2.2 hcu) v ((hmem v hv).2.2 (heq.symm.trans hcu)) huv
  · have hcards : ∀ i : Fin 3, (colorClassOn V (colorOfThreeSets A B) i).card = s := by
      intro i
      match i with
      | ⟨0, _⟩ => rw [hcl0, hAc]
      | ⟨1, _⟩ => rw [hcl1, hBc]
      | ⟨2, _⟩ => rw [hcl2, hCc]
    intro i j; rw [hcards i, hcards j]

/-- **Proposition 7.5 (`prop:three`)**: Repair a near 3-coloring on `V` (`V.card = 3 * s`)
to an equal 3-coloring by a move path or the bounded three-class edit search. -/
def repairNearThree (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) (c : Fin N → Fin 3) : Fin N → Fin 3 :=
  let cols : List (Fin 3) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  match cols.find? (fun i => decide ((colorClassOn V c i).card + 1 = s)),
        cols.find? (fun i => decide ((colorClassOn V c i).card = s + 1)),
        cols.find? (fun i => decide ((colorClassOn V c i).card = s)) with
  | some iS, some iL, some iX =>
    match findMovePath G V 3 c iL iS with
    | some p => applyMovePath G V c p
    | none =>
      match threeClassEdits G (colorClassOn V c iS) (colorClassOn V c iX) (colorClassOn V c iL) s with
      | some (A, B, _) => colorOfThreeSets A B
      | none => c
  | _, _, _ => c

/-- **Proof of Proposition 7.5 (`prop:three`)**: `repairNearThree` ALWAYS produces an
`IsEqualOn G V 3` coloring on any admissible triangle-free graph of maximum degree `≤ 3`. -/
theorem repairNearThree_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} {c : Fin N → Fin 3}
    (hcard : V.card = 3 * s)
    (hAdm : IsAdmissibleOn G V 3)
    (hDeg3 : ∀ v ∈ V, degIn G V v ≤ 3)
    (hTriFree : ∀ Q : Finset (Fin N), Q ⊆ V → Q.card = 3 → ¬ IsCliqueIn G Q)
    (hnear : IsNearOn G V 3 c) :
    IsEqualOn G V 3 (repairNearThree G V s c) := by
  obtain ⟨iS0, iL0, hSL0_ne, hS0c, hL0c, hrest0⟩ := nearOn_base_card (by omega : 2 ≤ 3) hcard hnear
  -- Identify the unique full color `iX0 : Fin 3`
  have hexX : ∃ iX0 : Fin 3, iX0 ≠ iS0 ∧ iX0 ≠ iL0 := by
    fin_cases iS0 <;> fin_cases iL0
    all_goals first | contradiction | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
  obtain ⟨iX0, hXS0, hXL0⟩ := hexX
  have hX0c : (colorClassOn V c iX0).card = s := hrest0 iX0 hXS0 hXL0
  -- All three `cols.find?` calls return `some iS0`, `some iL0`, `some iX0`!
  set cols : List (Fin 3) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  have hmem_cols : ∀ i : Fin 3, i ∈ cols := fun i => by fin_cases i <;> simp [cols]
  have hfindS : cols.find? (fun i => decide ((colorClassOn V c i).card + 1 = s)) = some iS0 := by
    cases hf : cols.find? (fun i => decide ((colorClassOn V c i).card + 1 = s)) with
    | none =>
      exfalso; have := List.find?_eq_none.mp hf iS0 (hmem_cols iS0); simp [hS0c] at this
    | some j =>
      have hj := List.find?_some hf
      simp only [decide_eq_true_eq] at hj
      congr 1
      by_contra hne
      by_cases hjl : j = iL0
      · subst hjl; omega
      · have := hrest0 j hne hjl; omega
  have hfindL : cols.find? (fun i => decide ((colorClassOn V c i).card = s + 1)) = some iL0 := by
    cases hf : cols.find? (fun i => decide ((colorClassOn V c i).card = s + 1)) with
    | none =>
      exfalso; have := List.find?_eq_none.mp hf iL0 (hmem_cols iL0); simp [hL0c] at this
    | some j =>
      have hj := List.find?_some hf
      simp only [decide_eq_true_eq] at hj
      congr 1
      by_contra hne
      by_cases hjs : j = iS0
      · subst hjs; omega
      · have := hrest0 j hjs hne; omega
  have hfindX : cols.find? (fun i => decide ((colorClassOn V c i).card = s)) = some iX0 := by
    cases hf : cols.find? (fun i => decide ((colorClassOn V c i).card = s)) with
    | none =>
      exfalso; have := List.find?_eq_none.mp hf iX0 (hmem_cols iX0); simp [hX0c] at this
    | some j =>
      have hj := List.find?_some hf
      simp only [decide_eq_true_eq] at hj
      congr 1
      by_contra hne
      by_cases hjs : j = iS0
      · subst hjs; omega
      · by_cases hjl : j = iL0
        · subst hjl; omega
        · have : j = iX0 := Fin.ext (by
            have h1 : j.1 ≠ iS0.1 := fun h => hjs (Fin.ext h)
            have h2 : j.1 ≠ iL0.1 := fun h => hjl (Fin.ext h)
            have h3 : iX0.1 ≠ iS0.1 := fun h => hXS0 (Fin.ext h)
            have h4 : iX0.1 ≠ iL0.1 := fun h => hXL0 (Fin.ext h)
            have h5 : iS0.1 ≠ iL0.1 := fun h => hSL0_ne (Fin.ext h)
            omega)
          exact hne this
  unfold repairNearThree
  dsimp only
  rw [hfindS, hfindL, hfindX]
  dsimp only
  have hAcc := accessibleClasses_spec G V 3 c iS0
  set Acc := accessibleClasses G V 3 c iS0
  cases hmp : findMovePath G V 3 c iL0 iS0 with
  | some p =>
    dsimp only
    have hL_acc : iL0 ∈ Acc := by
      by_contra hnot
      have hloop := moveLayersLoop_spec G V 3 c iS0 3 {iS0} {iS0} [{iS0}] (by simp)
        Subset.rfl (Finset.mem_singleton_self iS0)
        (fun L hL => by rw [List.mem_singleton.mp hL])
        (fun x hx => ⟨{iS0}, List.mem_cons_self, hx⟩)
        (by simp [ValidMoveLayers]) rfl (by simp)
      set res := moveLayersLoop G V 3 c 3 {iS0} {iS0} [{iS0}]
      have hdrop_mp : ∀ ls, ValidMoveLayers G V c iS0 ls →
          findMovePath.dropTo G V 3 c iL0 ls = some p →
          IsMovePath G V c p ∧ ∃ (hp : 1 ≤ p.length), p[0] = iL0 ∧ p[p.length - 1] = iS0 := by
        intro ls; induction ls with
        | nil => intro h; exact False.elim h
        | cons L rest ih =>
          intro hvl hdt
          unfold findMovePath.dropTo at hdt
          split_ifs at hdt with hiL
          · cases hdt
            have hbt := backtrackMoveLayers_spec G V c iS0 (L :: rest) iL0 hvl hiL
            exact ⟨hbt.1, hbt.2.2⟩
          · cases rest with
            | nil => cases hdt
            | cons prev tl => exact ih hvl.2.2 hdt
      obtain ⟨hmp_p, hp1, hp0, hplast⟩ := hdrop_mp res.2 hloop.2.2.1 hmp
      have hall_acc : ∀ k, k < p.length → p[p.length - 1 - k]'(by omega) ∈ Acc := by
        intro k; induction k with
        | zero => intro _; simpa [hplast] using hAcc.1
        | succ k' ihk =>
          intro hk
          have hnext : p[p.length - 1 - k']'(by omega) ∈ Acc := ihk (by omega)
          have harc := hmp_p.2 (p.length - 1 - (k' + 1)) (by omega)
          have hidx : p.length - 1 - (k' + 1) + 1 = p.length - 1 - k' := by omega
          by_contra hnot_k
          obtain ⟨u, _, hu, hno⟩ := harc
          have hnext' : p[p.length - 1 - (k' + 1) + 1]'(by omega) ∈ Acc := by simpa [hidx] using hnext
          obtain ⟨w, hw, huw⟩ := hAcc.2.1 _ hnot_k _ hnext' u hu
          exact hno w hw huw
      have h0acc := hall_acc (p.length - 1) (by omega)
      have : p[p.length - 1 - (p.length - 1)]'(by omega) = iL0 := by
        have h0 : p.length - 1 - (p.length - 1) = 0 := by omega
        simpa [h0] using hp0
      exact hnot (this ▸ h0acc)
    obtain ⟨p', hp'eq, hmp_p, hp1, hp0, hplast⟩ := hAcc.2.2 iL0 hL_acc
    rw [hmp] at hp'eq; cases hp'eq
    have hp2 : 2 ≤ p.length := by
      by_contra hlt
      have hlen1 : p.length = 1 := by omega
      have : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
      rw [hp0, hplast] at this; exact hSL0_ne this.symm
    obtain ⟨hprop', _, hchg⟩ := applyMovePath_spec G hnear.1 hmp_p hp1
    obtain ⟨_, hLdec, hSinc, hrest_eq⟩ := hchg hp2
    rw [hp0] at hLdec hrest_eq
    rw [hplast] at hSinc hrest_eq
    have hcards : ∀ j : Fin 3, (colorClassOn V (applyMovePath G V c p) j).card = s := by
      intro j
      by_cases hjS : j = iS0
      · subst hjS; omega
      · by_cases hjL : j = iL0
        · subst hjL; omega
        · rw [hrest_eq j hjL hjS]; exact hrest0 j hjS hjL
    exact ⟨hprop', fun i j => by rw [hcards i, hcards j]⟩
  | none =>
    dsimp only
    -- `iL0 ∉ Acc`!
    have hL_not_acc : iL0 ∉ Acc := fun hLacc => by
      obtain ⟨p, hp, _⟩ := hAcc.2.2 iL0 hLacc
      rw [hmp] at hp; cases hp
    set S := colorClassOn V c iS0
    set X := colorClassOn V c iX0
    set L := colorClassOn V c iL0
    have hSX : Disjoint S X := Finset.disjoint_left.mpr (fun v h1 h2 =>
      hXS0.symm ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hSL : Disjoint S L := Finset.disjoint_left.mpr (fun v h1 h2 =>
      hSL0_ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hXL : Disjoint X L := Finset.disjoint_left.mpr (fun v h1 h2 =>
      hXL0 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hcovV : S ∪ X ∪ L = V := by
      ext v; simp only [S, X, L, colorClassOn, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
      · intro hv
        have h3 : c v = iS0 ∨ c v = iX0 ∨ c v = iL0 := by
          have h1 : iS0.1 ≠ iL0.1 := fun h => hSL0_ne (Fin.ext h)
          have h2 : iX0.1 ≠ iS0.1 := fun h => hXS0 (Fin.ext h)
          have h3' : iX0.1 ≠ iL0.1 := fun h => hXL0 (Fin.ext h)
          by_cases hS : (c v).1 = iS0.1
          · exact Or.inl (Fin.ext hS)
          · by_cases hX : (c v).1 = iX0.1
            · exact Or.inr (Or.inl (Fin.ext hX))
            · exact Or.inr (Or.inr (Fin.ext (by omega)))
        rcases h3 with h | h | h
        · exact Or.inl (Or.inl ⟨hv, h⟩)
        · exact Or.inl (Or.inr ⟨hv, h⟩)
        · exact Or.inr ⟨hv, h⟩
    have hSi : IsIndep G S := fun u hu v hv hadj =>
      hnear.1 u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    have hXi : IsIndep G X := fun u hu v hv hadj =>
      hnear.1 u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    have hLi : IsIndep G L := fun u hu v hv hadj =>
      hnear.1 u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    -- Suffices to show `(threeClassEdits G S X L s).isSome = true`!
    suffices hed : (threeClassEdits G S X L s).isSome = true by
      cases he : threeClassEdits G S X L s with
      | none => rw [he] at hed; simp at hed
      | some triple =>
        obtain ⟨A, B, C⟩ := triple
        obtain ⟨hABC, hAB, hAC, hBC, hAc, hBc, hCc, hAi, hBi, hCi⟩ :=
          threeClassEdits_sound G hSX hSL hXL hS0c hX0c hL0c he
        rw [hcovV] at hABC
        exact colorOfThreeSets_spec G hABC hAB hAC hBC hAc hBc hCc hAi hBi hCi
    have hSV : S ⊆ V := Finset.filter_subset _ V
    have hXV : X ⊆ V := Finset.filter_subset _ V
    have hLV : L ⊆ V := Finset.filter_subset _ V
    by_cases hXacc : iX0 ∈ Acc
    · -- **Case 2: `iX0` is accessible (`X` has a vertex missing `S`, every `y ∈ L` sees both `S` and `X`)!**
      have hLseeS : ∀ y ∈ L, ∃ w ∈ S, G.Adj y w := hAcc.2.1 iL0 hL_not_acc iS0 hAcc.1
      have hLseeX : ∀ y ∈ L, ∃ w ∈ X, G.Adj y w := hAcc.2.1 iL0 hL_not_acc iX0 hXacc
      -- Since `iX0 ∈ Acc`, `iX0` must have a move arc directly to `iS0` (only other class in `Acc` is `iS0` since `iL0 ∉ Acc`!)
      have hMovX_ne : (X.filter (fun u => ∀ w ∈ S, ¬ G.Adj u w)).Nonempty := by
        obtain ⟨p, _, hmp_p, hp1, hp0, hplast⟩ := hAcc.2.2 iX0 hXacc
        have hp2 : 2 ≤ p.length := by
          by_contra hlt; have h1 : p.length = 1 := by omega
          have : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
          rw [hp0, hplast] at this; exact hXS0 this
        have harc0 := hmp_p.2 0 (by omega)
        rw [hp0] at harc0
        have hp1_eq : p[1]'(by omega) = iS0 := by
          -- `p[1] ≠ iX0` (by `Nodup`) and `p[1] ≠ iL0` (since `iL0 ∉ Acc`, whereas every vertex of `p` reaches `iS0`!)
          have hneX : p[1]'(by omega) ≠ iX0 := by
            intro heq
            have hinj := List.nodup_iff_injective_getElem.mp hmp_p.1
            have := congrArg Fin.val (hinj (a₁ := ⟨1, by omega⟩) (a₂ := ⟨0, by omega⟩) (heq.trans hp0.symm))
            dsimp only at this; omega
          have hneL : p[1]'(by omega) ≠ iL0 := by
            intro heq
            have hall_acc : ∀ k, k < p.length → p[p.length - 1 - k]'(by omega) ∈ Acc := by
              intro k; induction k with
              | zero => intro _; simpa [hplast] using hAcc.1
              | succ k' ihk =>
                intro hk
                have hnext := ihk (by omega)
                have harc := hmp_p.2 (p.length - 1 - (k' + 1)) (by omega)
                have hidx : p.length - 1 - (k' + 1) + 1 = p.length - 1 - k' := by omega
                by_contra hnot_k
                obtain ⟨u, _, hu, hno⟩ := harc
                obtain ⟨w, hw, huw⟩ := hAcc.2.1 _ hnot_k _ (by simpa [hidx] using hnext) u hu
                have hw' : w ∈ colorClassOn V c (p[p.length - 1 - (k' + 1) + 1]'(by omega)) := by simpa [hidx] using hw
                exact hno w hw' huw
            have h1acc := hall_acc (p.length - 2) (by omega)
            have : p[p.length - 1 - (p.length - 2)]'(by omega) = p[1]'(by omega) := by congr 1; omega
            rw [this, heq] at h1acc; exact hL_not_acc h1acc
          exact Fin.ext (by
            have h1 : (p[1]'(by omega)).1 ≠ iX0.1 := fun h => hneX (Fin.ext h)
            have h2 : (p[1]'(by omega)).1 ≠ iL0.1 := fun h => hneL (Fin.ext h)
            have h3 : iX0.1 ≠ iS0.1 := fun h => hXS0 (Fin.ext h)
            have h4 : iX0.1 ≠ iL0.1 := fun h => hXL0 (Fin.ext h)
            have h5 : iS0.1 ≠ iL0.1 := fun h => hSL0_ne (Fin.ext h)
            omega)
        rw [hp1_eq] at harc0
        obtain ⟨u, _, huX, hnoS⟩ := harc0
        exact ⟨u, Finset.mem_filter.mpr ⟨huX, hnoS⟩⟩
      -- Trial 1: if any `m ∈ Mov_X` balances `(X.erase m) ∪ L`, `A := insert m S` is pattern 1 (`fromS1`)!
      by_cases hT1 : ∃ m ∈ X.filter (fun u => ∀ w ∈ S, ¬ G.Adj u w),
          ∃ P : Finset (Fin N), P ⊆ X.erase m ∪ L ∧ P.card = s ∧
            IsIndep G P ∧ IsIndep G ((X.erase m ∪ L) \ P)
      · obtain ⟨m, hm, P, hPsub, hPc, hPi, hPci⟩ := hT1
        have ⟨hmX, hmNoS⟩ := Finset.mem_filter.mp hm
        have hmNotS : m ∉ S := Finset.disjoint_right.mp hSX hmX
        have hdiff : (S ∪ X ∪ L) \ insert m S = X.erase m ∪ L := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨(hS | hX) | hL, hnot⟩
            · exact absurd (Or.inr hS) hnot
            · exact Or.inl ⟨fun h => hnot (Or.inl h), hX⟩
            · exact Or.inr hL
          · rintro (⟨hvm, hvX⟩ | hvL)
            · refine ⟨Or.inl (Or.inr hvX), ?_⟩
              rintro (rfl | hvS)
              · exact hvm rfl
              · exact Finset.disjoint_left.mp hSX hvS hvX
            · refine ⟨Or.inr hvL, ?_⟩
              rintro (rfl | hvS)
              · exact Finset.disjoint_left.mp hXL hmX hvL
              · exact Finset.disjoint_left.mp hSL hvS hvL
        refine threeClassEdits_complete G (A := insert m S) (by rw [Finset.card_insert_of_notMem hmNotS]; omega)
          ?_ (Or.inl ⟨m, Finset.mem_union_left L hmX, rfl⟩) (by rw [hdiff]; exact ⟨P, hPsub, hPc, hPi, hPci⟩)
        intro u hu v hv hadj
        rcases Finset.mem_insert.mp hu with rfl | huS <;> rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact G.loopless.irrefl _ hadj
        · exact hmNoS v hvS hadj
        · exact hmNoS u huS hadj.symm
        · exact hSi u huS v hvS hadj
      · push Not at hT1
        obtain ⟨M_T, M_L, hMT_X, hML_L, hML_nbr, hMT_deg, x, hxMT, x', hx'MT, hxx', hdx3, hdx'3⟩ :=
          excess_core_exists G hcovV hSX hSL hXL hSi hXi hLi hS0c hX0c hL0c hDeg3 hLseeS hLseeX hMovX_ne
            (fun m hm ⟨P, h1, h2, h3, h4⟩ => hT1 m hm P h1 h2 h3 h4)
        -- Both `x` and `x'` see ONLY `M_L ⊆ L` (zero neighbors in `S` or `X`)!
        have honly_L : ∀ u ∈ M_T, degIn G M_L u = 3 → ∀ w ∈ V \ M_L, ¬ G.Adj u w := by
          intro u huM hdu3 w hw huw
          have ⟨hwV, hwNotML⟩ := Finset.mem_sdiff.mp hw
          have hsub : insert w (nbrsIn G M_L u) ⊆ nbrsIn G V u := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact (mem_nbrsIn G).mpr ⟨hwV, huw⟩
            · exact (mem_nbrsIn G).mpr ⟨hLV (hML_L ((mem_nbrsIn G).mp hz').1), ((mem_nbrsIn G).mp hz').2⟩
          have hwnotN : w ∉ nbrsIn G M_L u := fun hm => hwNotML ((mem_nbrsIn G).mp hm).1
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hwnotN] at hle
          have h3 := hDeg3 u (hXV (hMT_X huM)); unfold degIn at hdu3 h3; omega
        have hxX : x ∈ X := hMT_X hxMT
        have hx'X : x' ∈ X := hMT_X hx'MT
        have hxNoS : ∀ w ∈ S, ¬ G.Adj x w := fun w hw =>
          honly_L x hxMT hdx3 w (Finset.mem_sdiff.mpr ⟨hSV hw, fun hm => Finset.disjoint_left.mp hSL hw (hML_L hm)⟩)
        have hx'NoS : ∀ w ∈ S, ¬ G.Adj x' w := fun w hw =>
          honly_L x' hx'MT hdx'3 w (Finset.mem_sdiff.mpr ⟨hSV hw, fun hm => Finset.disjoint_left.mp hSL hw (hML_L hm)⟩)
        -- Trial 2: Move `x` to `S`: `S1 := X.erase x`, `T1 := insert x S`, `L`!
        set S1 := X.erase x
        set T1 := insert x S
        have hxNotS : x ∉ S := Finset.disjoint_right.mp hSX hxX
        have hS1T1 : Disjoint S1 T1 := by
          rw [Finset.disjoint_left]; intro v hvS1 hvT1
          rcases Finset.mem_insert.mp hvT1 with rfl | hvS
          · exact (Finset.mem_erase.mp hvS1).1 rfl
          · exact Finset.disjoint_left.mp hSX hvS (Finset.mem_erase.mp hvS1).2
        have hS1L : Disjoint S1 L := Disjoint.mono_left (Finset.erase_subset _ _) hXL
        have hT1L : Disjoint T1 L := Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp hXL hxX, hSL⟩
        have hcov1 : S1 ∪ T1 ∪ L = V := by
          rw [← hcovV]; ext v; simp only [S1, T1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          by_cases hvx : v = x
          · subst hvx; simp [hxX]
          · simp [hvx, or_comm, or_left_comm]
        have hS1i : IsIndep G S1 := fun u hu v hv => hXi u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2
        have hT1i : IsIndep G T1 := by
          intro u hu v hv hadj
          rcases Finset.mem_insert.mp hu with rfl | huS <;> rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact G.loopless.irrefl _ hadj
          · exact hxNoS v hvS hadj
          · exact hxNoS u huS hadj.symm
          · exact hSi u huS v hvS hadj
        have hS1c : S1.card + 1 = s := by rw [Finset.card_erase_of_mem hxX]; omega
        have hT1c : T1.card = s := by rw [Finset.card_insert_of_notMem hxNotS]; omega
        -- Check direct move `y ∈ L` missing `S1`, or export `m ∈ Mov(T1 → S1)`!
        by_cases hT2a : ∃ y ∈ L, ∀ w ∈ S1, ¬ G.Adj y w
        · obtain ⟨y, hyL, hyNoS1⟩ := hT2a
          have hyNotS1 : y ∉ S1 := Finset.disjoint_right.mp hS1L hyL
          have hdiff : (S ∪ X ∪ L) \ insert y S1 = T1 ∪ L.erase y := by
            rw [hcovV, ← hcov1]
            ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨(hvS1 | hvT1) | hvL, hnot⟩
              · exact absurd (Or.inr hvS1) hnot
              · exact Or.inl hvT1
              · exact Or.inr ⟨fun h => hnot (Or.inl h), hvL⟩
            · rintro (hvT1 | ⟨hvy, hvL⟩)
              · refine ⟨Or.inl (Or.inr hvT1), ?_⟩
                rintro (rfl | hvS1)
                · exact Finset.disjoint_left.mp hT1L hvT1 hyL
                · exact Finset.disjoint_left.mp hS1T1 hvS1 hvT1
              · refine ⟨Or.inr hvL, ?_⟩
                rintro (rfl | hvS1)
                · exact hvy rfl
                · exact Finset.disjoint_left.mp hS1L hvS1 hvL
          have hdiff_T1 : (T1 ∪ L.erase y) \ T1 = L.erase y := by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
            constructor
            · rintro ⟨h | h, hnt⟩
              · exact absurd h hnt
              · exact h
            · intro h; exact ⟨Or.inr h, fun ht => Finset.disjoint_left.mp hT1L ht h.2⟩
          refine threeClassEdits_complete G (A := insert y (X.erase x))
            (by rw [Finset.card_insert_of_notMem hyNotS1]; omega) ?_
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hxX, y, Finset.mem_union_right S hyL, rfl⟩)))) ?_
          · intro u hu v hv hadj
            rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
            · exact G.loopless.irrefl _ hadj
            · exact hyNoS1 v hv1 hadj
            · exact hyNoS1 u hu1 hadj.symm
            · exact hS1i u hu1 v hv1 hadj
          · rw [hdiff]
            exact ⟨T1, Finset.subset_union_left, hT1c, hT1i, by
              rw [hdiff_T1]; exact fun u hu v hv => hLi u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2⟩
        · push Not at hT2a
          by_cases hT2b : ∃ m ∈ T1.filter (fun u => ∀ w ∈ S1, ¬ G.Adj u w),
              ∃ P : Finset (Fin N), P ⊆ T1.erase m ∪ L ∧ P.card = s ∧
                IsIndep G P ∧ IsIndep G ((T1.erase m ∪ L) \ P)
          · obtain ⟨m, hm, P, hPsub, hPc, hPi, hPci⟩ := hT2b
            have ⟨hmT1, hmNoS1⟩ := Finset.mem_filter.mp hm
            have hmNotS1 : m ∉ S1 := Finset.disjoint_right.mp hS1T1 hmT1
            have hdiff : (S ∪ X ∪ L) \ insert m S1 = T1.erase m ∪ L := by
              rw [hcovV, ← hcov1]
              ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨(hvS1 | hvT1) | hvL, hnot⟩
                · exact absurd (Or.inr hvS1) hnot
                · exact Or.inl ⟨fun h => hnot (Or.inl h), hvT1⟩
                · exact Or.inr hvL
              · rintro (⟨hvm, hvT1⟩ | hvL)
                · refine ⟨Or.inl (Or.inr hvT1), ?_⟩
                  rintro (rfl | hvS1)
                  · exact hvm rfl
                  · exact Finset.disjoint_left.mp hS1T1 hvS1 hvT1
                · refine ⟨Or.inr hvL, ?_⟩
                  rintro (rfl | hvS1)
                  · exact Finset.disjoint_left.mp hT1L hmT1 hvL
                  · exact Finset.disjoint_left.mp hS1L hvS1 hvL
            have hpat : (insert m (X.erase x) = X) ∨
                (∃ a ∈ X, ∃ b ∈ S ∪ L, insert m (X.erase x) = insert b (X.erase a)) := by
              rcases Finset.mem_insert.mp hmT1 with rfl | hmS
              · left; exact Finset.insert_erase hxX
              · right; exact ⟨x, hxX, m, Finset.mem_union_left L hmS, rfl⟩
            refine threeClassEdits_complete G (A := insert m (X.erase x))
              (by rw [Finset.card_insert_of_notMem hmNotS1]; omega) ?_
              (by rcases hpat with h | h
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
              (by rw [hdiff]; exact ⟨P, hPsub, hPc, hPi, hPci⟩)
            intro u hu v hv hadj
            rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
            · exact G.loopless.irrefl _ hadj
            · exact hmNoS1 v hv1 hadj
            · exact hmNoS1 u hu1 hadj.symm
            · exact hS1i u hu1 v hv1 hadj
          · push Not at hT2b
            have hLseeT1 : ∀ y ∈ L, ∃ w ∈ T1, G.Adj y w := fun y hy => by
              obtain ⟨w, hwS, hyw⟩ := hLseeS y hy
              exact ⟨w, Finset.mem_insert_of_mem hwS, hyw⟩
            have hMovT1_ne : (T1.filter (fun u => ∀ w ∈ S1, ¬ G.Adj u w)).Nonempty :=
              ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_insert_self x S,
                fun w hw => hXi x hxX w (Finset.mem_erase.mp hw).2⟩⟩
            obtain ⟨M1_T, M1_L, hM1T, hM1L, _, _, z1, hz1, z2, hz2, hz12, hdz1, hdz2⟩ :=
              excess_core_exists G hcov1 hS1T1 hS1L hT1L hS1i hT1i hLi hS1c hT1c hL0c hDeg3
                hT2a hLseeT1 hMovT1_ne (fun m hm ⟨P, h1, h2, h3, h4⟩ => hT2b m hm P h1 h2 h3 h4)
            -- Choose `z ∈ {z1, z2}` with `z ≠ x`, so `z ∈ S` and `degIn G L z = 3`!
            obtain ⟨z, hzM1, hzx, hdz3_M1⟩ : ∃ z ∈ M1_T, z ≠ x ∧ degIn G M1_L z = 3 := by
              by_cases h1 : z1 = x
              · exact ⟨z2, hz2, fun h => hz12 (h1.trans h.symm), hdz2⟩
              · exact ⟨z1, hz1, h1, hdz1⟩
            have hzS : z ∈ S := (Finset.mem_insert.mp (hM1T hzM1)).resolve_left hzx
            have hdzL3 : degIn G L z = 3 := by
              have hle := hDeg3 z (hSV hzS)
              have h1 := degIn_mono G hM1L z
              have h2 := degIn_mono G hLV z
              omega
            have hzOnlyL : ∀ w ∈ V \ L, ¬ G.Adj z w := by
              intro w hw hzw
              have ⟨hwV, hwNotL⟩ := Finset.mem_sdiff.mp hw
              have hsub : insert w (nbrsIn G L z) ⊆ nbrsIn G V z := by
                intro q hq
                rcases Finset.mem_insert.mp hq with rfl | hq'
                · exact (mem_nbrsIn G).mpr ⟨hwV, hzw⟩
                · exact (mem_nbrsIn G).mpr ⟨hLV ((mem_nbrsIn G).mp hq').1, ((mem_nbrsIn G).mp hq').2⟩
              have hwnotN : w ∉ nbrsIn G L z := fun hm => hwNotL ((mem_nbrsIn G).mp hm).1
              have hle := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hwnotN] at hle
              have h3 := hDeg3 z (hSV hzS); unfold degIn at hdzL3 h3; omega
            have hzNoX : ∀ w ∈ X, ¬ G.Adj z w := fun w hw =>
              hzOnlyL w (Finset.mem_sdiff.mpr ⟨hXV hw, Finset.disjoint_left.mp hXL hw⟩)
            -- Trial 3: For each `u ∈ {x, x'}` (`u ∈ M_T`, `degIn G M_L u = 3`), interchanging `z` and `u`
            -- either yields a tested edit OR forces `nbrsIn G M_L u ⊆ nbrsIn G L z`!
            have htrial_u : ∀ u ∈ M_T, degIn G M_L u = 3 →
                (threeClassEdits G S X L s).isSome = true ∨ nbrsIn G M_L u ⊆ nbrsIn G L z := by
              intro u huM hdu3
              have huX : u ∈ X := hMT_X huM
              have huNoS : ∀ w ∈ S, ¬ G.Adj u w := fun w hw =>
                honly_L u huM hdu3 w (Finset.mem_sdiff.mpr ⟨hSV hw, fun hm => Finset.disjoint_left.mp hSL hw (hML_L hm)⟩)
              have huz : u ≠ z := fun h => Finset.disjoint_left.mp hSX hzS (h ▸ huX)
              set Su := insert u (S.erase z)
              set Tu := insert z (X.erase u)
              have huNotSer : u ∉ S.erase z := fun hm => Finset.disjoint_left.mp hSX (Finset.mem_erase.mp hm).2 huX
              have hzNotXer : z ∉ X.erase u := fun hm => Finset.disjoint_left.mp hSX hzS (Finset.mem_erase.mp hm).2
              have hSuTu : Disjoint Su Tu := by
                rw [Finset.disjoint_left]; intro v hvS hvT
                rcases Finset.mem_insert.mp hvS with rfl | hvSer <;>
                  rcases Finset.mem_insert.mp hvT with rfl | hvXer
                · exact huz rfl
                · exact (Finset.mem_erase.mp hvXer).1 rfl
                · exact (Finset.mem_erase.mp hvSer).1 rfl
                · exact Finset.disjoint_left.mp hSX (Finset.mem_erase.mp hvSer).2 (Finset.mem_erase.mp hvXer).2
              have hSuL : Disjoint Su L := Finset.disjoint_insert_left.mpr
                ⟨Finset.disjoint_left.mp hXL huX, Disjoint.mono_left (Finset.erase_subset _ _) hSL⟩
              have hTuL : Disjoint Tu L := Finset.disjoint_insert_left.mpr
                ⟨Finset.disjoint_left.mp hSL hzS, Disjoint.mono_left (Finset.erase_subset _ _) hXL⟩
              have hcovu : Su ∪ Tu ∪ L = V := by
                rw [← hcovV]; ext v; simp only [Su, Tu, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                by_cases hvu : v = u
                · subst hvu; simp [huX]
                · by_cases hvz : v = z
                  · subst hvz; simp [hzS]
                  · simp [hvu, hvz]
              have hSui : IsIndep G Su := by
                intro a ha b hb hadj
                rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact G.loopless.irrefl _ hadj
                · exact huNoS b (Finset.mem_erase.mp hb').2 hadj
                · exact huNoS a (Finset.mem_erase.mp ha').2 hadj.symm
                · exact hSi a (Finset.mem_erase.mp ha').2 b (Finset.mem_erase.mp hb').2 hadj
              have hTui : IsIndep G Tu := by
                intro a ha b hb hadj
                rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact G.loopless.irrefl _ hadj
                · exact hzNoX b (Finset.mem_erase.mp hb').2 hadj
                · exact hzNoX a (Finset.mem_erase.mp ha').2 hadj.symm
                · exact hXi a (Finset.mem_erase.mp ha').2 b (Finset.mem_erase.mp hb').2 hadj
              have hSuc : Su.card + 1 = s := by
                rw [Finset.card_insert_of_notMem huNotSer, Finset.card_erase_of_mem hzS]
                have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z, hzS⟩; omega
              have hTuc : Tu.card = s := by
                rw [Finset.card_insert_of_notMem hzNotXer, Finset.card_erase_of_mem huX]; omega
              -- Check direct move `y ∈ L` missing `Su`!
              by_cases hUa : ∃ y ∈ L, ∀ w ∈ Su, ¬ G.Adj y w
              · left
                obtain ⟨y, hyL, hyNoSu⟩ := hUa
                have hyNotSu : y ∉ Su := Finset.disjoint_right.mp hSuL hyL
                have hyu : y ≠ u := fun h => Finset.disjoint_left.mp hXL huX (h ▸ hyL)
                have hdiff : (S ∪ X ∪ L) \ insert y Su = Tu ∪ L.erase y := by
                  rw [hcovV, ← hcovu]
                  ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro ⟨(h1 | h2) | h3, hnot⟩
                    · exact absurd (Or.inr h1) hnot
                    · exact Or.inl h2
                    · exact Or.inr ⟨fun h => hnot (Or.inl h), h3⟩
                  · rintro (h2 | ⟨hvy, h3⟩)
                    · refine ⟨Or.inl (Or.inr h2), ?_⟩
                      rintro (rfl | h1)
                      · exact Finset.disjoint_left.mp hTuL h2 hyL
                      · exact Finset.disjoint_left.mp hSuTu h1 h2
                    · refine ⟨Or.inr h3, ?_⟩
                      rintro (rfl | h1)
                      · exact hvy rfl
                      · exact Finset.disjoint_left.mp hSuL h1 h3
                have hdiff_Tu : (Tu ∪ L.erase y) \ Tu = L.erase y := by
                  ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
                  constructor
                  · rintro ⟨h | h, hnt⟩
                    · exact absurd h hnt
                    · exact h
                  · intro h; exact ⟨Or.inr h, fun ht => Finset.disjoint_left.mp hTuL ht h.2⟩
                refine threeClassEdits_complete G (A := insert y (insert u (S.erase z)))
                  (by rw [Finset.card_insert_of_notMem hyNotSu]; omega) ?_
                  (Or.inr (Or.inl ⟨z, hzS, y, Finset.mem_union_right X hyL, u, Finset.mem_union_left L huX, hyu, rfl⟩)) ?_
                · intro a ha b hb hadj
                  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
                  · exact G.loopless.irrefl _ hadj
                  · exact hyNoSu b hb' hadj
                  · exact hyNoSu a ha' hadj.symm
                  · exact hSui a ha' b hb' hadj
                · rw [hdiff]
                  exact ⟨Tu, Finset.subset_union_left, hTuc, hTui, by
                    rw [hdiff_Tu]; exact fun a ha b hb => hLi a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2⟩
              · push Not at hUa
                -- Check export `m ∈ Mov(Tu → Su)` balancing `(Tu.erase m) ∪ L`!
                by_cases hUb : ∃ m ∈ Tu.filter (fun w => ∀ q ∈ Su, ¬ G.Adj w q),
                    ∃ P : Finset (Fin N), P ⊆ Tu.erase m ∪ L ∧ P.card = s ∧
                      IsIndep G P ∧ IsIndep G ((Tu.erase m ∪ L) \ P)
                · left
                  obtain ⟨m, hm, P, hPsub, hPc, hPi, hPci⟩ := hUb
                  have ⟨hmTu, hmNoSu⟩ := Finset.mem_filter.mp hm
                  have hmNotSu : m ∉ Su := Finset.disjoint_right.mp hSuTu hmTu
                  have hdiff : (S ∪ X ∪ L) \ insert m Su = Tu.erase m ∪ L := by
                    rw [hcovV, ← hcovu]
                    ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                    constructor
                    · rintro ⟨(h1 | h2) | h3, hnot⟩
                      · exact absurd (Or.inr h1) hnot
                      · exact Or.inl ⟨fun h => hnot (Or.inl h), h2⟩
                      · exact Or.inr h3
                    · rintro (⟨hvm, h2⟩ | h3)
                      · refine ⟨Or.inl (Or.inr h2), ?_⟩
                        rintro (rfl | h1)
                        · exact hvm rfl
                        · exact Finset.disjoint_left.mp hSuTu h1 h2
                      · refine ⟨Or.inr h3, ?_⟩
                        rintro (rfl | h1)
                        · exact Finset.disjoint_left.mp hTuL hmTu h3
                        · exact Finset.disjoint_left.mp hSuL h1 h3
                  have hpat : (∃ v ∈ X ∪ L, insert m Su = insert v S) ∨
                      (∃ c ∈ S, ∃ v ∈ X ∪ L, ∃ w ∈ X ∪ L, v ≠ w ∧ insert m Su = insert v (insert w (S.erase c))) := by
                    rcases Finset.mem_insert.mp hmTu with hmz | hmXer
                    · left; refine ⟨u, Finset.mem_union_left L huX, ?_⟩
                      rw [hmz, show insert z Su = insert u (insert z (S.erase z)) from Finset.insert_comm z u _,
                          Finset.insert_erase hzS]
                    · right
                      have ⟨hmu, hmX⟩ := Finset.mem_erase.mp hmXer
                      exact ⟨z, hzS, m, Finset.mem_union_left L hmX, u, Finset.mem_union_left L huX, hmu, rfl⟩
                  refine threeClassEdits_complete G (A := insert m Su)
                    (by rw [Finset.card_insert_of_notMem hmNotSu]; omega) ?_
                    (by rcases hpat with h | h
                        · exact Or.inl h
                        · exact Or.inr (Or.inl h))
                    (by rw [hdiff]; exact ⟨P, hPsub, hPc, hPi, hPci⟩)
                  intro a ha b hb hadj
                  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
                  · exact G.loopless.irrefl _ hadj
                  · exact hmNoSu b hb' hadj
                  · exact hmNoSu a ha' hadj.symm
                  · exact hSui a ha' b hb' hadj
                · push Not at hUb
                  -- Right branch: `nbrsIn G M_L u ⊆ nbrsIn G L z`!
                  right
                  intro y0 hy0
                  have ⟨hy0ML, huy0⟩ := (mem_nbrsIn G).mp hy0
                  have hy0L : y0 ∈ L := hML_L hy0ML
                  refine (mem_nbrsIn G).mpr ⟨hy0L, ?_⟩
                  by_contra hnotzy0
                  -- `y0` has `degIn G Tu y0 = 1`!
                  have hy0degTu : degIn G Tu y0 = 1 := by
                    have hnbrM := hML_nbr y0 hy0ML
                    have hnbrTu : nbrsIn G Tu y0 = (nbrsIn G M_T y0).erase u := by
                      ext w; simp only [Tu, mem_nbrsIn, Finset.mem_insert, Finset.mem_erase]
                      constructor
                      · rintro ⟨rfl | ⟨hwu, hwX⟩, hyw⟩
                        · exact absurd hyw.symm hnotzy0
                        · have hmemM : w ∈ nbrsIn G M_T y0 := hnbrM.1 ▸ (mem_nbrsIn G).mpr ⟨hwX, hyw⟩
                          exact ⟨hwu, (mem_nbrsIn G).mp hmemM⟩
                      · rintro ⟨hwu, hwMT, hyw⟩
                        exact ⟨Or.inr ⟨hwu, hMT_X hwMT⟩, hyw⟩
                    have huInN : u ∈ nbrsIn G M_T y0 := (mem_nbrsIn G).mpr ⟨huM, huy0.symm⟩
                    unfold degIn; rw [hnbrTu, Finset.card_erase_of_mem huInN]; have := hnbrM.2; unfold degIn at this; omega
                  -- Also check `lem_largepath` hypotheses on `(Tu, L, Mov_u)`!
                  set Movu := Tu.filter (fun w => ∀ q ∈ Su, ¬ G.Adj w q)
                  have hzMovu : z ∈ Movu := Finset.mem_filter.mpr ⟨Finset.mem_insert_self z _,
                    fun q hq => by
                      rcases Finset.mem_insert.mp hq with hqu | hqSer
                      · rw [hqu]; exact hzNoX u huX
                      · exact hSi z hzS q (Finset.mem_erase.mp hqSer).2⟩
                  have hLdeg_u : ∀ y ∈ L, 1 ≤ degIn G Tu y ∧ degIn G Tu y ≤ 2 := by
                    intro y hy
                    obtain ⟨wS, hwS, hywS⟩ := hUa y hy
                    have hsub : insert wS (nbrsIn G Tu y) ⊆ nbrsIn G V y := by
                      intro q hq
                      rcases Finset.mem_insert.mp hq with rfl | hq'
                      · exact (mem_nbrsIn G).mpr ⟨hcovu ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hwS), hywS⟩
                      · exact (mem_nbrsIn G).mpr ⟨hcovu ▸ Finset.mem_union_left _ (Finset.mem_union_right _
                          ((mem_nbrsIn G).mp hq').1), ((mem_nbrsIn G).mp hq').2⟩
                    have hwSnot : wS ∉ nbrsIn G Tu y := fun hm =>
                      Finset.disjoint_left.mp hSuTu hwS ((mem_nbrsIn G).mp hm).1
                    have hle := Finset.card_le_card hsub
                    rw [Finset.card_insert_of_notMem hwSnot] at hle
                    have h3 := hDeg3 y (hLV hy)
                    -- Wait: does every `y ∈ L` see `Tu`?! Check!
                    -- If some `y1 ∈ L` had `degIn G Tu y1 = 0`, then `y1` misses `Tu`, so moving `y1` into `Tu`?
                    -- Wait: `Tu` has size `s`, NOT `s - 1`! Why does every `y ∈ L` see `Tu`?
                    -- Because `y` saw `X` originally! If `y`'s ONLY `X`-neighbor was `u`, wait: `u`'s ONLY neighbors
                    -- are in `M_L`, and EVERY `y ∈ M_L` has `degIn G M_T y = 2`, so `y` ALSO has a neighbor in `M_T.erase u ⊆ Tu`!!
                    have hge1 : 1 ≤ degIn G Tu y := by
                      obtain ⟨wX, hwX, hywX⟩ := hLseeX y hy
                      by_cases hwu : wX = u
                      · rw [hwu] at hywX
                        have hyML : y ∈ M_L := by
                          by_contra hyNotML
                          exact honly_L u huM hdu3 y (Finset.mem_sdiff.mpr ⟨hLV hy, hyNotML⟩) hywX.symm
                        have h2 := (hML_nbr y hyML).2
                        have huIn : u ∈ nbrsIn G M_T y := (mem_nbrsIn G).mpr ⟨huM, hywX⟩
                        obtain ⟨w2, hw2⟩ := Finset.card_pos.mp
                          (by rw [Finset.card_erase_of_mem huIn]; unfold degIn at h2; omega : 0 < ((nbrsIn G M_T y).erase u).card)
                        have ⟨hw2u, hw2N⟩ := Finset.mem_erase.mp hw2
                        have ⟨hw2M, hyw2⟩ := (mem_nbrsIn G).mp hw2N
                        exact Finset.card_pos.mpr ⟨w2, (mem_nbrsIn G).mpr
                          ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw2u, hMT_X hw2M⟩), hyw2⟩⟩
                      · exact Finset.card_pos.mpr ⟨wX, (mem_nbrsIn G).mpr
                          ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwu, hwX⟩), hywX⟩⟩
                    refine ⟨hge1, ?_⟩
                    unfold degIn at h3 ⊢; omega
                  have hImmov_u : ∀ w ∈ Tu \ Movu, degIn G L w ≤ 2 := by
                    intro w hw
                    have ⟨hwT, hwNotM⟩ := Finset.mem_sdiff.mp hw
                    have hexS : ∃ q ∈ Su, G.Adj w q := by
                      by_contra hno; push Not at hno
                      exact hwNotM (Finset.mem_filter.mpr ⟨hwT, hno⟩)
                    obtain ⟨qS, hqS, hwqS⟩ := hexS
                    have hsub : insert qS (nbrsIn G L w) ⊆ nbrsIn G V w := by
                      intro q hq
                      rcases Finset.mem_insert.mp hq with rfl | hq'
                      · exact (mem_nbrsIn G).mpr ⟨hcovu ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hqS), hwqS⟩
                      · exact (mem_nbrsIn G).mpr ⟨hLV ((mem_nbrsIn G).mp hq').1, ((mem_nbrsIn G).mp hq').2⟩
                    have hqSnot : qS ∉ nbrsIn G L w := fun hm =>
                      Finset.disjoint_left.mp hSuL hqS ((mem_nbrsIn G).mp hm).1
                    have hle := Finset.card_le_card hsub
                    rw [Finset.card_insert_of_notMem hqSnot] at hle
                    have h3 := hDeg3 w (hcovu ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hwT))
                    unfold degIn at h3 ⊢; omega
                  set C := compOf G (Tu ∪ L) y0
                  have hy0UL : y0 ∈ Tu ∪ L := Finset.mem_union_right _ hy0L
                  have hCsub : C ⊆ Tu ∪ L := compOf_subset G (Tu ∪ L) y0
                  have hCcl : ∀ a ∈ C, ∀ b ∈ Tu ∪ L, G.Adj a b → b ∈ C := compOf_closed G hy0UL
                  have hy0C : y0 ∈ C := compOf_self_mem G hy0UL
                  have hCconn : ∀ a ∈ C, ∀ b ∈ C, ReachIn G C a b := by
                    have hlift : ∀ {a b}, ReachIn G (Tu ∪ L) a b → a ∈ C → ReachIn G C a b := by
                      intro a b hab
                      induction hab with
                      | refl _ => exact fun ha => ReachIn.refl ha
                      | @step y z _ hb hadj ih =>
                        intro ha
                        have haC := ih ha
                        have hpC : y ∈ C := by cases haC with | refl h => exact h | step _ h _ => exact h
                        exact ReachIn.step haC (hCcl y hpC z hb hadj) hadj
                    intro a ha b hb
                    exact hlift (reachIn_trans (reachIn_symm ((mem_compOf_iff G hy0UL a).mp ha))
                      ((mem_compOf_iff G hy0UL b).mp hb)) ha
                  obtain ⟨hCdisjMov, _, _, x_end, hx_end, hxe_deg1, hC_deg2⟩ :=
                    lem_largepath G hTuL hTui hLi (by omega) hLdeg_u (Finset.filter_subset _ _) ⟨z, hzMovu⟩
                      hImmov_u (fun m hm => by simpa [hTuc] using hUb m hm) hCsub hCcl hCconn hy0C hy0L hy0degTu
                  have hzNotC : z ∉ C := Finset.disjoint_right.mp hCdisjMov hzMovu
                  -- Every `a ∈ C ∩ Tu` has `degIn G C a ≤ 2`!
                  have hCTu_le2 : ∀ a ∈ C ∩ Tu, degIn G C a ≤ 2 := by
                    intro a ha
                    by_cases hax : a = x_end
                    · rw [hax, hxe_deg1]; omega
                    · rw [hC_deg2 a ha hax]
                  -- Show `C ⊆ (M_T.erase u) ∪ M_L` by induction on `ReachIn G C y0 v`!
                  have hC_trapped : ∀ v ∈ C, v ∈ M_T.erase u ∪ M_L := by
                    have hind : ∀ {a b}, ReachIn G C a b → a ∈ M_T.erase u ∪ M_L → b ∈ M_T.erase u ∪ M_L := by
                      intro a b hab
                      induction hab with
                      | refl _ => exact id
                      | @step p q h_ap hqC hpq ih =>
                        intro ha
                        have hpM := ih ha
                        have hpC : p ∈ C := by cases h_ap with | refl h => exact h | step _ h _ => exact h
                        rcases Finset.mem_union.mp hpM with hpMT | hpML
                        · -- `p ∈ M_T.erase u ⊆ Tu`: `nbrsIn G M_L p ⊆ nbrsIn G C p`, `|nbrsIn G M_L p| ≥ 2 ≥ |nbrsIn G C p|`!
                          have hpTu : p ∈ Tu := Finset.mem_insert_of_mem
                            (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hpMT).1, hMT_X (Finset.mem_erase.mp hpMT).2⟩)
                          have hsub : nbrsIn G M_L p ⊆ nbrsIn G C p := fun w hw =>
                            (mem_nbrsIn G).mpr ⟨hCcl p hpC w (Finset.mem_union_right _ (hML_L ((mem_nbrsIn G).mp hw).1))
                              ((mem_nbrsIn G).mp hw).2, ((mem_nbrsIn G).mp hw).2⟩
                          have hge2 := (hMT_deg p (Finset.mem_erase.mp hpMT).2).1
                          have hle2 := hCTu_le2 p (Finset.mem_inter.mpr ⟨hpC, hpTu⟩)
                          have heq : nbrsIn G M_L p = nbrsIn G C p :=
                            Finset.eq_of_subset_of_card_le hsub (by unfold degIn at hge2 hle2; omega)
                          have hqN : q ∈ nbrsIn G M_L p := heq.symm ▸ (mem_nbrsIn G).mpr ⟨hqC, hpq⟩
                          exact Finset.mem_union_right _ ((mem_nbrsIn G).mp hqN).1
                        · -- `p ∈ M_L ⊆ L`: `q ∈ Tu`, `q ≠ z`, so `q ∈ X.erase u`, hence `q ∈ M_T.erase u`!
                          have hqTu : q ∈ Tu := by
                            rcases Finset.mem_union.mp (hCsub hqC) with hT | hL
                            · exact hT
                            · exact absurd hpq (hLi p (hML_L hpML) q hL)
                          have hqz : q ≠ z := fun h => hzNotC (h ▸ hqC)
                          have hqXer : q ∈ X.erase u := (Finset.mem_insert.mp hqTu).resolve_left hqz
                          have ⟨hqu, hqX⟩ := Finset.mem_erase.mp hqXer
                          have hqMT : q ∈ M_T := ((mem_nbrsIn G).mp ((hML_nbr p hpML).1 ▸
                            (mem_nbrsIn G).mpr ⟨hqX, hpq⟩)).1
                          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hqu, hqMT⟩)
                    intro v hv
                    exact hind (hCconn y0 hy0C v hv) (Finset.mem_union_right _ hy0ML)
                  -- Now `x_end ∈ C ∩ Tu` must lie in `M_T.erase u`, giving `degIn G C x_end ≥ 2`, contradiction!
                  have ⟨hxeC, hxeTu⟩ := Finset.mem_inter.mp hx_end
                  have hxeM : x_end ∈ M_T.erase u := (Finset.mem_union.mp (hC_trapped x_end hxeC)).resolve_right
                    (fun hm => Finset.disjoint_left.mp hTuL hxeTu (hML_L hm))
                  have hsub : nbrsIn G M_L x_end ⊆ nbrsIn G C x_end := fun w hw =>
                    (mem_nbrsIn G).mpr ⟨hCcl x_end hxeC w (Finset.mem_union_right _ (hML_L ((mem_nbrsIn G).mp hw).1))
                      ((mem_nbrsIn G).mp hw).2, ((mem_nbrsIn G).mp hw).2⟩
                  have hge2 := (hMT_deg x_end (Finset.mem_erase.mp hxeM).2).1
                  have hle := Finset.card_le_card hsub
                  unfold degIn at hge2 hxe_deg1; omega
            rcases htrial_u x hxMT hdx3 with hok | hsub_x
            · exact hok
            · rcases htrial_u x' hx'MT hdx'3 with hok | hsub_x'
              · exact hok
              · -- Both `x` and `x'` see ALL 3 vertices of `nbrsIn G L z`, forming a saturated `K_{3,3}`!
                exfalso
                set B3 := nbrsIn G L z
                set A3 : Finset (Fin N) := {x, x', z}
                have hB3card : B3.card = 3 := hdzL3
                have hx_eq : nbrsIn G M_L x = B3 := Finset.eq_of_subset_of_card_le hsub_x (by unfold degIn at hdx3; omega)
                have hx'_eq : nbrsIn G M_L x' = B3 := Finset.eq_of_subset_of_card_le hsub_x' (by unfold degIn at hdx'3; omega)
                have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hSX hzS (h ▸ hxX)
                have hx'z : x' ≠ z := fun h => Finset.disjoint_left.mp hSX hzS (h ▸ hx'X)
                have hA3card : A3.card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hxx', hxz]),
                      Finset.card_insert_of_notMem (by simp [hx'z]), Finset.card_singleton]
                refine hAdm.2.2 A3 B3 ?_ (fun w hw => hLV ((mem_nbrsIn G).mp hw).1) ?_
                  ⟨1, by rw [hA3card]; rfl⟩ (by omega) (by omega) (by omega) ?_
                · intro a ha
                  simp only [A3, Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl | rfl
                  · exact hXV hxX
                  · exact hXV hx'X
                  · exact hSV hzS
                · rw [Finset.disjoint_left]; intro a ha hb
                  have hbL := ((mem_nbrsIn G).mp hb).1
                  simp only [A3, Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl | rfl
                  · exact Finset.disjoint_left.mp hXL hxX hbL
                  · exact Finset.disjoint_left.mp hXL hx'X hbL
                  · exact Finset.disjoint_left.mp hSL hzS hbL
                · intro a ha b hb
                  simp only [A3, Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl | rfl
                  · exact ((mem_nbrsIn G).mp (hx_eq.symm ▸ hb)).2
                  · exact ((mem_nbrsIn G).mp (hx'_eq.symm ▸ hb)).2
                  · exact ((mem_nbrsIn G).mp hb).2
    · -- **Case 1: `iX0 ∉ Acc` (only `iS0` is accessible)!**
      set D := X ∪ L
      have hDsub : D ⊆ V := Finset.union_subset hXV hLV
      have hDdisjS : Disjoint D S := Finset.disjoint_union_left.mpr ⟨hSX.symm, hSL.symm⟩
      have hDcard : D.card = 2 * s + 1 := by rw [Finset.card_union_of_disjoint hXL]; omega
      have hDseeS : ∀ u ∈ D, ∃ w ∈ S, G.Adj u w := by
        intro u hu
        rcases Finset.mem_union.mp hu with huX | huL
        · exact hAcc.2.1 iX0 hXacc iS0 hAcc.1 u huX
        · exact hAcc.2.1 iL0 hL_not_acc iS0 hAcc.1 u huL
      have hDdegS_bounds : ∀ u ∈ D, 1 ≤ degIn G S u ∧ degIn G S u ≤ 3 := by
        intro u hu
        obtain ⟨w, hwS, huw⟩ := hDseeS u hu
        exact ⟨Finset.card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hwS, huw⟩⟩,
          le_trans (degIn_mono G hSV u) (hDeg3 u (hDsub hu))⟩
      have hDdeg2 : ∀ u ∈ D, degIn G D u ≤ 2 := by
        intro u hu
        obtain ⟨w, hwS, huw⟩ := hDseeS u hu
        have hsub : insert w (nbrsIn G D u) ⊆ nbrsIn G V u := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact (mem_nbrsIn G).mpr ⟨hSV hwS, huw⟩
          · exact (mem_nbrsIn G).mpr ⟨hDsub ((mem_nbrsIn G).mp hz').1, ((mem_nbrsIn G).mp hz').2⟩
        have hwnotN : w ∉ nbrsIn G D u := fun hm =>
          Finset.disjoint_right.mp hDdisjS hwS ((mem_nbrsIn G).mp hm).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hwnotN] at hle
        have h3 := hDeg3 u (hDsub hu); unfold degIn at h3 ⊢; omega
      -- Integer-scaled discharging (weight `6 / degIn G S u` per edge): some `c0 ∈ S` receives `≥ 13`!
      let wt : Fin N → ℕ := fun u => 6 / degIn G S u
      have hwt_sum : ∀ u ∈ D, ∑ c0 ∈ nbrsIn G S u, wt u = 6 := by
        intro u hu
        have h13 := hDdegS_bounds u hu
        rw [Finset.sum_const, smul_eq_mul]
        change degIn G S u * (6 / degIn G S u) = 6
        have hcases : degIn G S u = 1 ∨ degIn G S u = 2 ∨ degIn G S u = 3 := by omega
        rcases hcases with h | h | h <;> simp [h]
      have htotal : ∑ c0 ∈ S, ∑ u ∈ nbrsIn G D c0, wt u = 6 * D.card := by
        calc ∑ c0 ∈ S, ∑ u ∈ nbrsIn G D c0, wt u
            = ∑ c0 ∈ S, ∑ u ∈ D, if G.Adj c0 u then wt u else 0 :=
              Finset.sum_congr rfl (fun c0 _ => by rw [← Finset.sum_filter]; rfl)
          _ = ∑ u ∈ D, ∑ c0 ∈ S, if G.Adj c0 u then wt u else 0 := Finset.sum_comm
          _ = ∑ u ∈ D, ∑ c0 ∈ nbrsIn G S u, wt u :=
              Finset.sum_congr rfl (fun u _ => by
                rw [← Finset.sum_filter]; congr 1; ext c0; simp [mem_nbrsIn, G.adj_comm])
          _ = ∑ _u ∈ D, 6 := Finset.sum_congr rfl hwt_sum
          _ = 6 * D.card := by simp [Nat.mul_comm]
      have hex_c0 : ∃ c0 ∈ S, 13 ≤ ∑ u ∈ nbrsIn G D c0, wt u := by
        by_contra hall12
        push Not at hall12
        have hle : ∑ c0 ∈ S, ∑ u ∈ nbrsIn G D c0, wt u ≤ 12 * S.card := by
          calc ∑ c0 ∈ S, ∑ u ∈ nbrsIn G D c0, wt u
              ≤ ∑ _c0 ∈ S, 12 := Finset.sum_le_sum (fun c0 hc0 => by have := hall12 c0 hc0; omega)
            _ = 12 * S.card := by simp [Nat.mul_comm]
        omega
      obtain ⟨c0, hc0S, hc0wt⟩ := hex_c0
      set Solos := (nbrsIn G D c0).filter (fun u => degIn G S u = 1)
      have hc0deg3 : degIn G D c0 ≤ 3 := le_trans (degIn_mono G hDsub c0) (hDeg3 c0 (hSV hc0S))
      have hSol_ge2 : 2 ≤ Solos.card := by
        by_contra hlt
        have hle : ∑ u ∈ nbrsIn G D c0, wt u ≤ 3 * Solos.card + 3 * (nbrsIn G D c0).card := by
          have h1 : ∑ u ∈ nbrsIn G D c0, wt u ≤
              ∑ u ∈ nbrsIn G D c0, (3 + if degIn G S u = 1 then 3 else 0) := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            have huD := ((mem_nbrsIn G).mp hu).1
            have h13 := hDdegS_bounds u huD
            dsimp only [wt]
            split_ifs with heq
            · simp [heq]
            · have h23 : degIn G S u = 2 ∨ degIn G S u = 3 := by omega
              rcases h23 with h | h <;> simp [h]
          rw [Finset.sum_add_distrib] at h1
          have hconst : ∑ _u ∈ nbrsIn G D c0, 3 = 3 * (nbrsIn G D c0).card := by simp [Nat.mul_comm]
          have hsols : ∑ u ∈ nbrsIn G D c0, (if degIn G S u = 1 then 3 else 0) = 3 * Solos.card := by
            rw [← Finset.sum_filter]; simp [Solos, Nat.mul_comm]
          omega
        unfold degIn at hc0deg3; omega
      have hSol_le3 : Solos.card ≤ 3 := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hc0deg3
      have hSol_ind : IsIndep G Solos := by
        intro u hu v hv huv
        have huN := (Finset.mem_filter.mp hu).1
        have hvN := (Finset.mem_filter.mp hv).1
        have huc0 : G.Adj c0 u := ((mem_nbrsIn G).mp huN).2
        have hvc0 : G.Adj c0 v := ((mem_nbrsIn G).mp hvN).2
        have hc0u_ne : c0 ≠ u := G.ne_of_adj huc0
        have hc0v_ne : c0 ≠ v := G.ne_of_adj hvc0
        have huv_ne : u ≠ v := G.ne_of_adj huv
        refine hTriFree {c0, u, v} ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact hSV hc0S
          · exact hDsub ((mem_nbrsIn G).mp huN).1
          · exact hDsub ((mem_nbrsIn G).mp hvN).1
        · rw [Finset.card_insert_of_notMem (by simp [hc0u_ne, hc0v_ne]),
              Finset.card_insert_of_notMem (by simp [huv_ne]), Finset.card_singleton]
        · intro a ha b hb hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          all_goals first | exact absurd rfl hab | exact huc0 | exact hvc0 | exact huc0.symm | exact hvc0.symm | exact huv | exact huv.symm
      have hDbip : ∃ P0 : Finset (Fin N), P0 ⊆ D ∧ IsIndep G P0 ∧ IsIndep G (D \ P0) := by
        refine ⟨X, Finset.subset_union_left, hXi, ?_⟩
        have hdiff : D \ X = L := by
          ext v; simp only [D, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h | h, hnx⟩
            · exact absurd h hnx
            · exact h
          · intro h; exact ⟨Or.inr h, Finset.disjoint_right.mp hXL h⟩
        rw [hdiff]; exact hLi
      have hTwoCase : Solos.card = 2 → ∀ z ∈ nbrsIn G D c0, z ∉ Solos → degIn G D z ≤ 1 := by
        intro _ z hz hzNotSol
        have hzD := ((mem_nbrsIn G).mp hz).1
        have hzS_ge2 : 2 ≤ degIn G S z := by
          have h13 := hDdegS_bounds z hzD
          have hne1 : degIn G S z ≠ 1 := fun h1 => hzNotSol (Finset.mem_filter.mpr ⟨hz, h1⟩)
          omega
        have hsub : nbrsIn G S z ∪ nbrsIn G D z ⊆ nbrsIn G V z := by
          intro w hw
          rcases Finset.mem_union.mp hw with h | h
          · exact (mem_nbrsIn G).mpr ⟨hSV ((mem_nbrsIn G).mp h).1, ((mem_nbrsIn G).mp h).2⟩
          · exact (mem_nbrsIn G).mpr ⟨hDsub ((mem_nbrsIn G).mp h).1, ((mem_nbrsIn G).mp h).2⟩
        have hdisj_n : Disjoint (nbrsIn G S z) (nbrsIn G D z) :=
          Disjoint.mono (fun w hw => ((mem_nbrsIn G).mp hw).1) (fun w hw => ((mem_nbrsIn G).mp hw).1) hDdisjS.symm
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_n] at hle
        have h3 := hDeg3 z (hDsub hzD); unfold degIn at hzS_ge2 h3 ⊢; omega
      have hSol_le3 : Solos.card ≤ 3 := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hc0deg3
      obtain ⟨v, hvSol, w, hwSol, hvw, P, hPsub, hPc, hPi, hPci⟩ :=
        lem_solos G hDcard hDbip hDdeg2 (Finset.disjoint_right.mp hDdisjS hc0S) hc0deg3
          (Finset.filter_subset _ _) hSol_ind (by change Solos.card = 2 ∨ Solos.card = 3; omega) hTwoCase
      have hvD : v ∈ D := ((mem_nbrsIn G).mp (Finset.mem_filter.mp hvSol).1).1
      have hwD : w ∈ D := ((mem_nbrsIn G).mp (Finset.mem_filter.mp hwSol).1).1
      have hsolo_no_Ser : ∀ u ∈ Solos, ∀ q ∈ S.erase c0, ¬ G.Adj u q := by
        intro u hu q hq huq
        have ⟨huN, hu1⟩ := Finset.mem_filter.mp hu
        have ⟨hqc0, hqS⟩ := Finset.mem_erase.mp hq
        have hc0In : c0 ∈ nbrsIn G S u := (mem_nbrsIn G).mpr ⟨hc0S, ((mem_nbrsIn G).mp huN).2.symm⟩
        have hqIn : q ∈ nbrsIn G S u := (mem_nbrsIn G).mpr ⟨hqS, huq⟩
        exact hqc0 (Finset.card_le_one.mp (by unfold degIn at hu1; omega) q hqIn c0 hc0In)
      have hA_card : (insert v (insert w (S.erase c0))).card = s := by
        have hwNotS : w ∉ S.erase c0 := fun h => Finset.disjoint_left.mp hDdisjS hwD (Finset.mem_erase.mp h).2
        have hvNot : v ∉ insert w (S.erase c0) := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hvw, fun h => Finset.disjoint_left.mp hDdisjS hvD (Finset.mem_erase.mp h).2⟩
        rw [Finset.card_insert_of_notMem hvNot, Finset.card_insert_of_notMem hwNotS,
            Finset.card_erase_of_mem hc0S]
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨c0, hc0S⟩; omega
      have hA_ind : IsIndep G (insert v (insert w (S.erase c0))) := by
        intro a ha b hb hadj
        rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact G.loopless.irrefl _ hadj
        · rcases Finset.mem_insert.mp hb' with rfl | hb''
          · exact hSol_ind a hvSol b hwSol hadj
          · exact hsolo_no_Ser a hvSol b hb'' hadj
        · rcases Finset.mem_insert.mp ha' with rfl | ha''
          · exact hSol_ind a hwSol b hvSol hadj
          · exact hsolo_no_Ser b hvSol a ha'' hadj.symm
        · rcases Finset.mem_insert.mp ha' with rfl | ha'' <;> rcases Finset.mem_insert.mp hb' with rfl | hb''
          · exact G.loopless.irrefl _ hadj
          · exact hsolo_no_Ser a hwSol b hb'' hadj
          · exact hsolo_no_Ser b hwSol a ha'' hadj.symm
          · exact hSi a (Finset.mem_erase.mp ha'').2 b (Finset.mem_erase.mp hb'').2 hadj
      have hdiff : (S ∪ X ∪ L) \ insert v (insert w (S.erase c0)) = insert c0 ((D.erase v).erase w) := by
        have hUX : S ∪ X ∪ L = S ∪ D := by simp [D, Finset.union_assoc]
        rw [hUX]; ext z; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hzS | hzD, hnot⟩
          · by_cases hzc : z = c0
            · exact Or.inl hzc
            · exact absurd (Or.inr (Or.inr ⟨hzc, hzS⟩)) hnot
          · exact Or.inr ⟨fun h => hnot (Or.inr (Or.inl h)), fun h => hnot (Or.inl h), hzD⟩
        · rintro (rfl | ⟨hzw, hzv, hzD⟩)
          · refine ⟨Or.inl hc0S, ?_⟩
            rintro (rfl | rfl | ⟨hne, _⟩)
            · exact Finset.disjoint_left.mp hDdisjS hvD hc0S
            · exact Finset.disjoint_left.mp hDdisjS hwD hc0S
            · exact hne rfl
          · refine ⟨Or.inr hzD, ?_⟩
            rintro (rfl | rfl | ⟨_, hzS⟩)
            · exact hzv rfl
            · exact hzw rfl
            · exact Finset.disjoint_left.mp hDdisjS hzD hzS
      refine threeClassEdits_complete G (A := insert v (insert w (S.erase c0))) hA_card hA_ind
        (Or.inr (Or.inl ⟨c0, hc0S, v, hvD, w, hwD, hvw, rfl⟩)) (by rw [hdiff]; exact ⟨P, hPsub, hPc, hPi, hPci⟩)

/-! ### 3. Edge-Insertion Driver & Complete Ordinary 3-Color Solver -/

/-- Initial equal `r`-coloring of the edgeless graph on `V` (`V.card = r * s`):
assigns `vl[i]` color `⟨i % r, _⟩`. -/
def initEqualColor (V : Finset (Fin N)) (r : ℕ) (hr : 1 ≤ r) : Fin N → Fin r :=
  let vl := V.sort (· ≤ ·)
  fun v => ⟨(vl.idxOf v) % r, Nat.mod_lt _ (by omega)⟩

lemma initEqualColor_spec (V : Finset (Fin N)) {r s : ℕ} (hr : 1 ≤ r) (hcard : V.card = r * s) :
    IsEqualOn (graphOfEdgeList ([] : List (Fin N × Fin N))) V r (initEqualColor V r hr) := by
  refine ⟨fun u _ v _ ⟨_, h⟩ => by simp at h, ?_⟩
  set vl := V.sort (· ≤ ·)
  have hlen : vl.length = r * s := by rw [Finset.length_sort, hcard]
  have hnd : vl.Nodup := V.sort_nodup (· ≤ ·)
  have hcc : ∀ i : Fin r, (colorClassOn V (initEqualColor V r hr) i).card = s := by
    intro i
    -- Biject `Fin s` with `colorClassOn V (initEqualColor V r hr) i` via `k ↦ vl[k * r + i]`!
    symm
    have hfin : (Finset.univ : Finset (Fin s)).card = s := by simp
    rw [← hfin]
    refine Finset.card_bij (fun (k : Fin s) _ => vl[k.val * r + i.val]'(by
        have hk := k.isLt; have hi := i.isLt
        have : k.val * r + i.val < s * r := by
          calc k.val * r + i.val < k.val * r + r := by omega
            _ = (k.val + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ s * r := Nat.mul_le_mul_right r (by omega)
        rw [hlen, Nat.mul_comm r s]; exact this)) ?_ ?_ ?_
    · intro k _
      have hidx_lt : k.val * r + i.val < vl.length := by
        have hk := k.isLt; have hi := i.isLt
        have : k.val * r + i.val < s * r := by
          calc k.val * r + i.val < k.val * r + r := by omega
            _ = (k.val + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ s * r := Nat.mul_le_mul_right r (by omega)
        rw [hlen, Nat.mul_comm r s]; exact this
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx_lt), ?_⟩
      unfold initEqualColor
      apply Fin.ext; dsimp only
      rw [List.Nodup.idxOf_getElem hnd (k.val * r + i.val) hidx_lt]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    · intro k1 _ k2 _ heq
      have hlt1 : k1.val * r + i.val < vl.length := by
        have hk := k1.isLt; have hi := i.isLt
        have : k1.val * r + i.val < s * r := by
          calc k1.val * r + i.val < k1.val * r + r := by omega
            _ = (k1.val + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ s * r := Nat.mul_le_mul_right r (by omega)
        rw [hlen, Nat.mul_comm r s]; exact this
      have hlt2 : k2.val * r + i.val < vl.length := by
        have hk := k2.isLt; have hi := i.isLt
        have : k2.val * r + i.val < s * r := by
          calc k2.val * r + i.val < k2.val * r + r := by omega
            _ = (k2.val + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ s * r := Nat.mul_le_mul_right r (by omega)
        rw [hlen, Nat.mul_comm r s]; exact this
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hval := congrArg Fin.val (hinj (a₁ := ⟨k1.val * r + i.val, hlt1⟩) (a₂ := ⟨k2.val * r + i.val, hlt2⟩) heq)
      dsimp only at hval
      have hmul : k1.val * r = k2.val * r := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) hmul)
    · intro v hv
      have ⟨hvV, hcol⟩ := Finset.mem_filter.mp hv
      have hvvl : v ∈ vl := (Finset.mem_sort (· ≤ ·)).mpr hvV
      have hidx_lt : vl.idxOf v < vl.length := List.idxOf_lt_length_of_mem hvvl
      have hmod : (vl.idxOf v) % r = i.val := congrArg Fin.val hcol
      have hdiv_lt : (vl.idxOf v) / r < s := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < r)]; rw [hlen, Nat.mul_comm] at hidx_lt; exact hidx_lt
      refine ⟨⟨(vl.idxOf v) / r, hdiv_lt⟩, Finset.mem_univ _, ?_⟩
      have hpos : (vl.idxOf v) / r * r + i.val = vl.idxOf v := by
        rw [← hmod, Nat.mul_comm]; exact Nat.div_add_mod (vl.idxOf v) r
      have hget := List.getElem_idxOf hidx_lt
      simp [hpos]
  intro i j; rw [hcc i, hcc j]

/-- Edge-insertion loop for residual admissible triangle-free graphs with `Δ ≤ 3`. -/
def insertEdgesThreeLoop (V : Finset (Fin N)) (s : ℕ) :
    List (Fin N × Fin N) → List (Fin N × Fin N) → (Fin N → Fin 3) → Fin N → Fin 3
  | _, [], c => c
  | built, (u, v) :: rest, c =>
    let built' := (u, v) :: built
    let H' := graphOfEdgeList built'
    let c1 := holeRepairEdge H' V 3 u v c
    let c2 :=
      if decide (∀ i j : Fin 3, (colorClassOn V c1 i).card = (colorClassOn V c1 j).card) then c1
      else repairNearThree H' V s c1
    insertEdgesThreeLoop V s built' rest c2

/-- Residual solver for irreducible admissible 3-color graphs (`Δ ≤ 3`, triangle-free). -/
def solveResidualThree (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) : Fin N → Fin 3 :=
  insertEdgesThreeLoop V s [] (edgesInList G V) (initEqualColor V 3 (by decide))

lemma insertEdgesThreeLoop_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ}
    (hcard : V.card = 3 * s)
    (hAdm : IsAdmissibleOn G V 3)
    (hDeg3 : ∀ v ∈ V, degIn G V v ≤ 3)
    (hTriFree : ∀ Q : Finset (Fin N), Q ⊆ V → Q.card = 3 → ¬ IsCliqueIn G Q) :
    ∀ (rest built : List (Fin N × Fin N)) (c : Fin N → Fin 3),
      (∀ e ∈ built, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      (∀ e ∈ rest, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      (∀ e ∈ rest, e ∉ built ∧ (e.2, e.1) ∉ built) →
      rest.Nodup →
      (∀ e ∈ rest, e.1 < e.2) →
      IsEqualOn (graphOfEdgeList built) V 3 c →
      IsEqualOn (graphOfEdgeList (rest.reverse ++ built)) V 3 (insertEdgesThreeLoop V s built rest c) := by
  intro rest
  induction rest with
  | nil =>
    intro built c _ _ _ _ _ heq
    simpa [insertEdgesThreeLoop] using heq
  | cons e tl ih =>
    obtain ⟨u, v⟩ := e
    intro built c hbuilt hrest hfresh hnd hlt heq
    have ⟨huV, hvV, huvG⟩ := hrest (u, v) List.mem_cons_self
    have huv_lt : u < v := hlt (u, v) List.mem_cons_self
    have ⟨hnot1, hnot2⟩ := hfresh (u, v) List.mem_cons_self
    set built' := (u, v) :: built
    set H' := graphOfEdgeList built'
    have hbuilt' : ∀ e' ∈ built', e'.1 ∈ V ∧ e'.2 ∈ V ∧ G.Adj e'.1 e'.2 := by
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he''
      · exact ⟨huV, hvV, huvG⟩
      · exact hbuilt e' he''
    have hsubG : ∀ x y, H'.Adj x y → G.Adj x y := by
      intro x y ⟨_, hmem⟩
      rcases hmem with h | h
      · exact (hbuilt' (x, y) h).2.2
      · exact (hbuilt' (y, x) h).2.2.symm
    have hAdm' : IsAdmissibleOn H' V 3 := isAdmissibleOn_mono_edges hsubG hAdm
    have hDeg3' : ∀ x ∈ V, degIn H' V x ≤ 3 := fun x hx =>
      le_trans (degIn_mono_graph hsubG V x) (hDeg3 x hx)
    have hTriFree' : ∀ Q : Finset (Fin N), Q ⊆ V → Q.card = 3 → ¬ IsCliqueIn H' Q :=
      fun Q hQV hQc hcl => hTriFree Q hQV hQc (fun a ha b hb hne => hsubG a b (hcl a ha b hb hne))
    have huvH' : H'.Adj u v := ⟨ne_of_lt huv_lt, Or.inl List.mem_cons_self⟩
    -- `delEdge H' u v` has the EXACT same adjacency as `graphOfEdgeList built`!
    have hdel_eq : ∀ x y, (delEdge H' u v).Adj x y → (graphOfEdgeList built).Adj x y := by
      intro x y ⟨⟨hne, hmem⟩, hnotuv⟩
      refine ⟨hne, ?_⟩
      rcases hmem with h | h
      · rcases List.mem_cons.mp h with heq' | hm'
        · cases heq'; exact absurd (Or.inl ⟨rfl, rfl⟩) hnotuv
        · exact Or.inl hm'
      · rcases List.mem_cons.mp h with heq' | hm'
        · cases heq'; exact absurd (Or.inr ⟨rfl, rfl⟩) hnotuv
        · exact Or.inr hm'
    have heq_del : IsEqualOn (delEdge H' u v) V 3 c :=
      ⟨fun x hx y hy hxy => heq.1 x hx y hy (hdel_eq x y hxy), heq.2⟩
    have hrep := holeRepairEdge_spec H' (by decide : 3 ≤ 3) hcard hAdm'.1 hAdm'.2.1 huV hvV huvH' heq_del
    set c1 := holeRepairEdge H' V 3 u v c
    have hc2_eq : IsEqualOn H' V 3
        (if decide (∀ i j : Fin 3, (colorClassOn V c1 i).card = (colorClassOn V c1 j).card) then c1
         else repairNearThree H' V s c1) := by
      split_ifs with heqc1
      · rcases hrep with hE | hN
        · exact hE
        · exact ⟨hN.1, of_decide_eq_true heqc1⟩
      · rcases hrep with hE | hN
        · exfalso; exact heqc1 (decide_eq_true hE.2)
        · exact repairNearThree_spec H' hcard hAdm' hDeg3' hTriFree' hN
    have htl_fresh : ∀ e' ∈ tl, e' ∉ built' ∧ (e'.2, e'.1) ∉ built' := by
      intro e' he'
      have ⟨hf1, hf2⟩ := hfresh e' (List.mem_cons_of_mem _ he')
      have hne1 : e' ≠ (u, v) := fun h => (List.nodup_cons.mp hnd).1 (h ▸ he')
      have hne2 : (e'.2, e'.1) ≠ (u, v) := by
        intro h
        have hlt' := hlt e' (List.mem_cons_of_mem _ he')
        have h1 : e'.2 = u := congrArg Prod.fst h
        have h2 : e'.1 = v := congrArg Prod.snd h
        omega
      exact ⟨fun hm => by rcases List.mem_cons.mp hm with h | h <;> contradiction,
             fun hm => by rcases List.mem_cons.mp hm with h | h <;> contradiction⟩
    have hrec := ih built' _ hbuilt'
      (fun e' he' => hrest e' (List.mem_cons_of_mem _ he'))
      htl_fresh (List.nodup_cons.mp hnd).2
      (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
      hc2_eq
    have hlist_eq : ((u, v) :: tl).reverse ++ built = tl.reverse ++ built' := by
      simp [built', List.reverse_cons, List.append_assoc]
    rw [hlist_eq]
    exact hrec

theorem solveResidualThree_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ}
    (hcard : V.card = 3 * s)
    (hAdm : IsAdmissibleOn G V 3)
    (hDeg3 : ∀ v ∈ V, degIn G V v ≤ 3)
    (hTriFree : ∀ Q : Finset (Fin N), Q ⊆ V → Q.card = 3 → ¬ IsCliqueIn G Q) :
    IsEqualOn G V 3 (solveResidualThree G V s) := by
  unfold solveResidualThree
  set es := edgesInList G V
  have hrest : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2 := by
    intro e he
    simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort] at he
    obtain ⟨u, hu, v, hv, h⟩ := he
    split_ifs at h with hlt
    · cases h; exact ⟨hu, hv, hlt.2⟩
  have hlt : ∀ e ∈ es, e.1 < e.2 := by
    intro e he
    simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort] at he
    obtain ⟨u, _, v, _, h⟩ := he
    split_ifs at h with hlt'
    · cases h; exact hlt'.1
  have hnd : es.Nodup := by
    have hnd_vs : (V.sort (· ≤ ·)).Nodup := V.sort_nodup (· ≤ ·)
    unfold es edgesInList
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · have hinj : ∀ (l : List (Fin N)), l.Nodup →
          (l.filterMap (fun v => if u < v ∧ G.Adj u v then some (u, v) else none)).Nodup := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a tl ihl =>
          intro hnd_l
          have ⟨ha_not, hnd_tl⟩ := List.nodup_cons.mp hnd_l
          simp only [List.filterMap_cons]
          split_ifs with hok
          · refine List.nodup_cons.mpr ⟨fun hm => ?_, ihl hnd_tl⟩
            obtain ⟨b, hb, hbeq⟩ := List.mem_filterMap.mp hm
            split_ifs at hbeq with hok'
            · cases hbeq; exact ha_not hb
          · exact ihl hnd_tl
      exact hinj _ hnd_vs
    · refine hnd_vs.imp_of_mem (fun {u1 u2} _ _ hne => ?_)
      intro p hp1 hp2
      obtain ⟨v1, _, hv1⟩ := List.mem_filterMap.mp hp1
      obtain ⟨v2, _, hv2⟩ := List.mem_filterMap.mp hp2
      split_ifs at hv1 with h1; split_ifs at hv2 with h2
      · cases hv1; cases hv2; exact hne rfl
  have hres := insertEdgesThreeLoop_spec G hcard hAdm hDeg3 hTriFree es []
    (initEqualColor V 3 (by decide)) (fun _ h => by simp at h) hrest
    (fun _ _ => by simp) hnd hlt (initEqualColor_spec V (by decide) hcard)
  refine ⟨fun u hu v hv huv => ?_, hres.2⟩
  have hne : u ≠ v := G.ne_of_adj huv
  have hmem : (u, v) ∈ es.reverse ∨ (v, u) ∈ es.reverse := by
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · left; rw [List.mem_reverse]
      simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort]
      exact ⟨u, hu, v, hv, by simp [hlt', huv]⟩
    · right; rw [List.mem_reverse]
      simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort]
      exact ⟨v, hv, u, hu, by simp [hgt', huv.symm]⟩
  exact hres.1 u hu v hv ⟨hne, by simpa using hmem⟩

/-- **Complete Ordinary Three-Color Construction**:
for every `3`-admissible graph `G` on `V` with `V.card = 3 * s` (`1 ≤ s`), deterministically
constructs an equal 3-coloring `IsEqualOn G V 3` via `section6Solve 3` + `solveResidualThree`! -/
def solveOrdinaryThree (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) : (Fin N → Fin 3) × ℕ × ℕ × ℕ :=
  section6Solve 3 (by decide) (fun G' _ V' s' => solveResidualThree G' V' s') (s + 1) G V s

theorem solveOrdinaryThree_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} (hs : 1 ≤ s) (hcard : V.card = 3 * s)
    (hAdm : IsAdmissibleOn G V 3) :
    let (c, red, pa, sc) := solveOrdinaryThree G V s
    IsEqualOn G V 3 c ∧ red ≤ s ∧ pa ≤ 3 * s ∧ sc ≤ 1 := by
  unfold solveOrdinaryThree
  have hcap : ∀ v ∈ V, degIn G V v ≤ 4 := fun v hv =>
    le_trans (degIn_le_two_r_sub_two_of_admissible (by decide) hAdm hv) (by decide)
  have hres := section6Solve_spec 3 (by decide) 4 (by decide)
    (fun G' _ V' s' => solveResidualThree G' V' s')
    (fun G' _ V' s' _ hVc hAdm' hdeg3 _ hnoTri =>
      solveResidualThree_spec G' hVc hAdm' (fun v hv => hdeg3 v hv) hnoTri)
    (s + 1) G V s (by omega) hs hcard hAdm hcap
  obtain ⟨h1, h2, h3, h4⟩ := hres
  exact ⟨h1, h2, by omega, h4⟩

end RepairThree

end KKMS
