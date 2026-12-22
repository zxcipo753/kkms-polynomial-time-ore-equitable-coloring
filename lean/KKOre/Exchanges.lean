module

public import KKOre.Selection
public import KKOre.CapacityPoly
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Section 8: Exchanges in Other Classes (`requests`, `exits`, `fresh`, `ordinary`)

Formalizes Section 8 of `main.tex` (lines 1217–1537):
- Section 8.1: Active parameter `k_x = d(x) - 2b + h - a + 2`, convex vertex cost `vertexCost`,
  root loss `rootLoss`, double target contact (`root_doubles_in_X`), and the request-count bound
  eq. (5) (`request_count_lower`, `request_count_ge_kVal`).
- Section 8.2: Surviving paths for both a terminal helper and an only-exit helper passing the
  path test (`HelperExitData`, `HelperState`), proving immovability of recipients, degree bound
  `d_D(p) ≤ 2b`, solo adjacency, and contact preservation through each exchange step.
- Section 8.3: Sequences of exchanges (`ExchangeRun`) and Lemma 8.1 (`fresh`): disjoint original
  pieces `Q_i - p_i`, at least `b - t` qualifying continuations, witness preservation, termination.
- Section 8.4: Effect of an ordinary stop (`ordinary_stop_props`): intermediate insertions are
  deletable (via `balance_piece_biclique_remainder`) and land at zero-cost sites, the final
  insertion has `≥ 2` target contacts, the final payer graph is clean, and the per-run cost
  comparison inequality holds.
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate

namespace KKOre

open TermState (otherAcc mem_otherAcc_iff equal_coloring_of_split)

private lemma equitablyColorableFin_of_iso_cast {V₁ V₂ : Type*} [Fintype V₁] [inst₂ : Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ} (e : G₁ ≃g G₂)
    {inst₂' : Fintype V₂} (h : @EquitablyColorableFin V₂ inst₂' G₂ k) :
    EquitablyColorableFin G₁ k := by
  have heq : inst₂' = inst₂ := Subsingleton.elim _ _
  subst heq
  exact equitablyColorableFin_of_iso e h

/-! ## Section 8.1: Cost Functions, Active Vertices, and Request Count -/

section CostAndRequests
open Classical

/-- Signed activity parameter `k_x = d(x) - 2b + h - a + 2` (eq. before (5)). -/
def kValInt {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b h : ℕ) (x : V) : ℤ :=
  (G.degree x : ℤ) - 2 * (b : ℤ) + (h : ℤ) - (a : ℤ) + 2

/-- Nonnegative `ℕ` clamp of `k_x` for indexing `KKOre.Poly.costFn`:
satisfies `2 ≤ kValNat ↔ 2 ≤ kValInt` and `kValNat ≤ 1 ↔ kValInt ≤ 1`. -/
def kValNat {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b h : ℕ) (x : V) : ℕ :=
  (kValInt G a b h x).toNat

lemma kValNat_eq_of_nonneg {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b h : ℕ} {x : V} (h0 : 0 ≤ kValInt G a b h x) :
    (kValNat G a b h x : ℤ) = kValInt G a b h x :=
  Int.toNat_of_nonneg h0

lemma kValNat_ge_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b h : ℕ} {x : V} :
    2 ≤ kValNat G a b h x ↔ 2 ≤ kValInt G a b h x := by
  unfold kValNat; omega

/-- Vertex cost function `f_x(D)` from Section 8.1 (`useMod = true` enables the modified
`b = 2, k = 3` cost of Proposition 11.2 and Lemma 12.1). -/
def vertexCost (useMod : Bool) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b h : ℕ) : V → ℕ → ℚ :=
  fun x D => KKOre.Poly.costFn useMod b (kValNat G a b h x) D

/-- `vertexCost` is always an admissible `IsCostFn b` for `b ≥ 2` (suitable for `exists_clean_minimizer`). -/
lemma vertexCost_isCostFn (useMod : Bool) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b h : ℕ} (hb : 2 ≤ b) :
    IsCostFn b (vertexCost useMod G a b h) := by
  refine ⟨fun x D => KKOre.Poly.costFn_nonneg useMod hb D,
    fun x d₁ d₂ hle => KKOre.Poly.costFn_mono useMod hb hle,
    fun x D hD => KKOre.Poly.costFn_eq_zero_of_le_b_add_one useMod hb hD⟩

/-- Downward saving `λ_x` at payer degree `d_B(x)`. -/
noncomputable def vertexLam (useMod : Bool) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b h : ℕ) (B₀ : Finset V) (x : V) : ℚ :=
  KKOre.Poly.lamFn useMod b (kValNat G a b h x) (degIn G B₀ x)

/-- Upward cost `μ_x` at payer degree `d_B(x)`. -/
noncomputable def vertexMu (useMod : Bool) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b h : ℕ) (B₀ : Finset V) (x : V) : ℚ :=
  KKOre.Poly.muFn useMod b (kValNat G a b h x) (degIn G B₀ x)

/-- Root loss `λ(v) = ∑_{x ∈ N_X(v)} λ_x`. -/
noncomputable def rootLoss (useMod : Bool) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b h : ℕ) (X₀ B₀ : Finset V) (v : V) : ℚ :=
  ∑ x ∈ N_in G X₀ v, vertexLam useMod G a b h B₀ x

lemma rootLoss_nonneg (useMod : Bool) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b h : ℕ} (hb : 2 ≤ b) (X₀ B₀ : Finset V) (v : V) :
    0 ≤ rootLoss useMod G a b h X₀ B₀ v :=
  Finset.sum_nonneg (fun _ _ => KKOre.Poly.lamFn_nonneg useMod hb _)

/-- Every payer `v ∈ B₀` with `λ(v) > 0` sees the clean target `X` at least TWICE!
(Follows directly from `SelectionCore.solo_immovable` and the no-large-recipient conclusion of
`Selection.exists_clean_minimizer`, without requiring Section 7!) -/
lemma root_doubles_in_X {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s h : ℕ} (hmin : IsMinCounterexample r s G) {c : V → Fin r} {iS iL X : Fin r}
    (hmax : HasMaxAccess G r s c iS iL) (htarg : IsTargetClass G c iS X)
    (hb2 : 2 ≤ inaccCount G c iS) (hclean : IsClean G c iS)
    (hno_lg : ∀ v ∈ Bset G c iS, ∀ x ∈ colorClass c X,
      N_in G (colorClass c X) v = {x} → ¬ IsLarge G r x)
    (useMod : Bool) {v : V} (hvB : v ∈ Bset G c iS)
    (hpos : 0 < rootLoss useMod G (accCount G c iS) (inaccCount G c iS) h
      (colorClass c X) (Bset G c iS) v) :
    2 ≤ (N_in G (colorClass c X) v).card := by
  let a := accCount G c iS
  let b := inaccCount G c iS
  let X₀ := colorClass c X
  let B₀ := Bset G c iS
  have hXacc : X ∈ accClasses G c iS := htarg.mem_acc
  -- `0 < rootLoss` gives some `x ∈ N_in G X₀ v` with `0 < lamFn`, hence `b + 2 ≤ degIn G B₀ x`!
  have hex_x : ∃ x ∈ N_in G X₀ v, 0 < vertexLam useMod G a b h B₀ x := by
    by_contra hall
    push Not at hall
    have hle : rootLoss useMod G a b h X₀ B₀ v ≤ 0 := Finset.sum_nonpos hall
    linarith
  rcases hex_x with ⟨x, hxN, hlam_pos⟩
  have hxX : x ∈ X₀ := (mem_N_in.mp hxN).2
  have hdeg_ge : b + 2 ≤ degIn G B₀ x := by
    by_contra hlt
    have hle_th : degIn G B₀ x ≤ KKOre.Poly.threshold b := by
      unfold KKOre.Poly.threshold; split_ifs <;> omega
    have h0 := KKOre.Poly.lamFn_eq_zero_of_le_threshold useMod hb2
      (k := kValNat G a b h x) hle_th
    unfold vertexLam at hlam_pos
    linarith
  -- If `(N_in G X₀ v).card ≤ 1`, then since `x ∈ N_in G X₀ v` we have `N_in G X₀ v = {x}`!
  by_contra hlt2
  have hcard1 : (N_in G X₀ v).card = 1 := by
    have h1 := Finset.card_pos.mpr ⟨x, hxN⟩; change ¬ 2 ≤ (N_in G X₀ v).card at hlt2; omega
  have hsolo_eq : N_in G X₀ v = {x} := by
    rcases Finset.card_eq_one.mp hcard1 with ⟨y, hy⟩
    have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hxN)
    rwa [hxy]
  -- `x` is NOT large by `hno_lg`, hence `G.degree x ≤ r`, contradicting `x` immovable (`d ≥ (a-1)+(b+2) = r+1`)!
  have hx_not_lg : ¬ IsLarge G r x := hno_lg v hvB x hxX hsolo_eq
  -- Show `v` is deletable in `B₀` (`hclean`), so `x` is immovable (`solo_immovable`)!
  let st₀ := TermState.ofBase hmax.1 hXacc
  have hD0 : st₀.D = B₀ := TermState.D_ofBase hmax.1 hXacc
  have hv_del : st₀.IsDeletable v := by
    refine ⟨by rwa [hD0], ?_⟩
    have hbr : b < r := by have := accCount_pos G c iS; have := accCount_add_inaccCount G c iS; omega
    have hcardB : Fintype.card ↥(B₀ : Set V) = b * s + 1 := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact (card_Aset_and_Bset hmax.1 hmin.hfail).2
    have horeB : HasOreDegreeLe (G.induce (B₀ : Set V)) (2 * b) := by
      have h1 := st₀.ore_D hmin.hadm.1 hXacc
      let eB : G.induce (st₀.D : Set V) ≃g G.induce (B₀ : Set V) :=
        { toFun := fun z => ⟨z.1, hD0 ▸ z.2⟩
          invFun := fun z => ⟨z.1, hD0.symm ▸ z.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      intro z₁ z₂ h12
      have hd1 := eB.symm.degree_eq z₁
      have hd2 := eB.symm.degree_eq z₂
      have h3 := h1 (eB.symm z₁) (eB.symm z₂) (eB.symm.map_adj_iff.mpr h12)
      rw [hd1, hd2] at h3; exact h3
    have hcolB : (G.induce (B₀ : Set V)).Colorable b := by
      let eB : inaccClasses G c iS ≃ Fin b := Fintype.equivFinOfCardEq (Fintype.card_coe _)
      refine ⟨Coloring.mk (fun z : ↥(B₀ : Set V) => eB ⟨c z.1, (Finset.mem_filter.mp z.2).2⟩) ?_⟩
      intro z₁ z₂ h12 hEq
      exact hmax.1.2.1 z₁.1 z₂.1 h12 (congrArg Subtype.val (eB.injective hEq))
    have hbal := balance_delete_from_clean hmin (G.induce (B₀ : Set V)) hb2 hbr
      hcardB horeB hcolB hclean ⟨v, hvB⟩
    let eDel : G.induce (st₀.D.erase v : Set V) ≃g
        ((G.induce (B₀ : Set V)).induce {u : ↥(B₀ : Set V) | u ≠ ⟨v, hvB⟩}) :=
      { toFun := fun z => ⟨⟨z.1, hD0 ▸ (Finset.mem_erase.mp z.2).2⟩, fun h => (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val h)⟩
        invFun := fun z => ⟨z.1.1, Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), hD0.symm ▸ z.1.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    exact equitablyColorableFin_of_iso_cast eDel hbal
  have hsolo_st : st₀.IsSolo v x := ⟨by rwa [hD0], hxX, hsolo_eq⟩
  have hx_immov : ∀ Y ∈ (accClasses G c iS).erase X, Meets G (colorClass c Y) x := by
    have hnm := st₀.solo_immovable hmax.1 hmin.hfail htarg hv_del hsolo_st
    intro Y hY
    by_cases hXS : X = iS
    · exfalso
      rcases htarg with ⟨ha1, _⟩ | ⟨_, hterm⟩
      · have h1 := Finset.card_erase_add_one hXacc
        have h2 := Finset.card_pos.mpr ⟨Y, hY⟩
        unfold accCount at ha1; omega
      · exact hterm.2.1 hXS
    · by_contra hm
      exact hnm ⟨hXS, hxX, Y, hY, (not_meets_iff_misses G (colorClass c Y) x).mp hm⟩
  -- Now lower-bound `G.degree x` by `(a - 1)` other accessible contacts + `degIn G B₀ x ≥ b + 2`!
  have hdeg_other : a - 1 ≤ degIn G (otherAcc G c iS X) x := by
    have hsub : ((accClasses G c iS).erase X).biUnion (fun Y => N_in G (colorClass c Y) x) ⊆
        N_in G (otherAcc G c iS X) x := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨Y, hY, hwY⟩
      exact mem_N_in.mpr ⟨(mem_N_in.mp hwY).1,
        mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (mem_N_in.mp hwY).2).2.symm ▸ hY)⟩
    have hdisj : Set.PairwiseDisjoint (((accClasses G c iS).erase X) : Set (Fin r))
        (fun Y => N_in G (colorClass c Y) x) := by
      intro Y₁ _ Y₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 := (Finset.mem_filter.mp (mem_N_in.mp hw1).2).2
      have h2 := (Finset.mem_filter.mp (mem_N_in.mp hw2).2).2
      exact hne (h1.symm.trans h2)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hcard
    have hge : ((accClasses G c iS).erase X).card ≤
        ∑ Y ∈ (accClasses G c iS).erase X, (N_in G (colorClass c Y) x).card := by
      calc ((accClasses G c iS).erase X).card
          = ∑ _Y ∈ (accClasses G c iS).erase X, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
            rcases hx_immov Y hY with ⟨w, hwY, hwx⟩
            exact Finset.card_pos.mpr ⟨w, mem_N_in.mpr ⟨hwx, hwY⟩⟩)
    have her : ((accClasses G c iS).erase X).card = a - 1 := by
      rw [Finset.card_erase_of_mem hXacc]; rfl
    unfold degIn; omega
  have hdisj_OB : Disjoint (otherAcc G c iS X) B₀ := by
    rw [Finset.disjoint_left]
    intro w hwO hwB
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwB).2).2
      (Finset.mem_erase.mp (mem_otherAcc_iff.mp hwO)).2
  have hdeg_sum : degIn G (otherAcc G c iS X) x + degIn G B₀ x ≤ G.degree x := by
    have h1 : Disjoint (N_in G (otherAcc G c iS X) x) (N_in G B₀ x) :=
      Finset.disjoint_left.mpr (fun w h1 h2 =>
        Finset.disjoint_left.mp hdisj_OB (mem_N_in.mp h1).2 (mem_N_in.mp h2).2)
    have h2 : N_in G (otherAcc G c iS X) x ∪ N_in G B₀ x ⊆ G.neighborFinset x := by
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · exact (G.mem_neighborFinset x w).mpr (mem_N_in.mp h).1
      · exact (G.mem_neighborFinset x w).mpr (mem_N_in.mp h).1
    have hc := Finset.card_le_card h2
    rw [Finset.card_union_of_disjoint h1, SimpleGraph.card_neighborFinset_eq_degree] at hc
    exact hc
  have hr : a + b = r := accCount_add_inaccCount G c iS
  have ha_pos : 1 ≤ a := accCount_pos G c iS
  apply hx_not_lg; unfold IsLarge; omega

/-- Eq. (5) (`requestnumber`): for any set `helpers ⊆ (accClasses G c iS).erase X` and any payer
`v ∈ B₀` seeing `X` at least twice, the number of helpers hit JUST ONCE by `v` is at least
`h - (d(v) - a - 1 - t)`, where `h = helpers.card` and `t = degIn G B₀ v`. -/
lemma request_count_lower {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS X : Fin r}
    (hXacc : X ∈ accClasses G c iS)
    {helpers : Finset (Fin r)} (hsub : helpers ⊆ (accClasses G c iS).erase X)
    {v : V} (hvB : v ∈ Bset G c iS)
    (hX2 : 2 ≤ (N_in G (colorClass c X) v).card) :
    (helpers.card : ℤ) - ((G.degree v : ℤ) - (accCount G c iS : ℤ) - 1 - (degIn G (Bset G c iS) v : ℤ)) ≤
      ((helpers.filter (fun H => (N_in G (colorClass c H) v).card = 1)).card : ℤ) := by
  let acc := accClasses G c iS
  let B₀ := Bset G c iS
  let soloH := helpers.filter (fun H => (N_in G (colorClass c H) v).card = 1)
  let multiH := helpers \ soloH
  -- Partition `v`'s neighbors across `acc` classes and `B₀`:
  have hpart : G.degree v ≥ (∑ Y ∈ acc, (N_in G (colorClass c Y) v).card) + degIn G B₀ v := by
    have hdisj_acc : Set.PairwiseDisjoint (acc : Set (Fin r)) (fun Y => N_in G (colorClass c Y) v) := by
      intro Y₁ _ Y₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w h1 h2
      exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans
        (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    have hdisj_AB : Disjoint (acc.biUnion (fun Y => N_in G (colorClass c Y) v)) (N_in G B₀ v) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hwY⟩
      have hcw := (Finset.mem_filter.mp (mem_N_in.mp hwY).2).2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2 (hcw ▸ hY)
    have hsubN : acc.biUnion (fun Y => N_in G (colorClass c Y) v) ∪ N_in G B₀ v ⊆ G.neighborFinset v := by
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hwY⟩
        exact (G.mem_neighborFinset v w).mpr (mem_N_in.mp hwY).1
      · exact (G.mem_neighborFinset v w).mpr (mem_N_in.mp h2).1
    have hc := Finset.card_le_card hsubN
    rw [Finset.card_union_of_disjoint hdisj_AB, Finset.card_biUnion hdisj_acc,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    exact hc
  -- Every `Y ∈ acc` has `≥ 1` neighbor of `v`; `X` has `≥ 2`; every `H ∈ multiH` has `≥ 2`!
  have hge1 : ∀ Y ∈ acc, 1 ≤ (N_in G (colorClass c Y) v).card := by
    intro Y hY
    rcases Bset_meets_acc hvB hY with ⟨w, hwY, hwv⟩
    exact Finset.card_pos.mpr ⟨w, mem_N_in.mpr ⟨hwv, hwY⟩⟩
  have hmulti_ge2 : ∀ H ∈ multiH, 2 ≤ (N_in G (colorClass c H) v).card := by
    intro H hH
    have hHhel : H ∈ helpers := (Finset.mem_sdiff.mp hH).1
    have hHnot : H ∉ soloH := (Finset.mem_sdiff.mp hH).2
    have hHacc : H ∈ acc := (Finset.mem_erase.mp (hsub hHhel)).2
    have h1 := hge1 H hHacc
    have hne1 : (N_in G (colorClass c H) v).card ≠ 1 := fun h => hHnot (Finset.mem_filter.mpr ⟨hHhel, h⟩)
    omega
  have hsum_lb : acc.card + 1 + multiH.card ≤ ∑ Y ∈ acc, (N_in G (colorClass c Y) v).card := by
    have hXnotM : X ∉ multiH := fun h => (Finset.mem_erase.mp (hsub (Finset.mem_sdiff.mp h).1)).1 rfl
    have hMsub : multiH ⊆ acc.erase X := fun H hH => hsub (Finset.mem_sdiff.mp hH).1
    rw [← Finset.add_sum_erase _ _ hXacc]
    have hsplit : ∑ Y ∈ acc.erase X, (N_in G (colorClass c Y) v).card =
        (∑ Y ∈ multiH, (N_in G (colorClass c Y) v).card) +
        (∑ Y ∈ (acc.erase X) \ multiH, (N_in G (colorClass c Y) v).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hMsub]
    rw [hsplit]
    have h1 : 2 * multiH.card ≤ ∑ Y ∈ multiH, (N_in G (colorClass c Y) v).card := by
      calc 2 * multiH.card = ∑ _Y ∈ multiH, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum hmulti_ge2
    have h2 : ((acc.erase X) \ multiH).card ≤ ∑ Y ∈ (acc.erase X) \ multiH, (N_in G (colorClass c Y) v).card := by
      calc ((acc.erase X) \ multiH).card = ∑ _Y ∈ (acc.erase X) \ multiH, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun Y hY => hge1 Y (Finset.mem_erase.mp (Finset.mem_sdiff.mp hY).1).2)
    have hcard_er : (acc.erase X).card = multiH.card + ((acc.erase X) \ multiH).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hMsub]
    have hcard_acc : (acc.erase X).card + 1 = acc.card := Finset.card_erase_add_one hXacc
    omega
  have hhel_split : soloH.card + multiH.card = helpers.card := by
    have hsubS : soloH ⊆ helpers := Finset.filter_subset _ _
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsubS]
  change (helpers.card : ℤ) - ((G.degree v : ℤ) - (acc.card : ℤ) - 1 - (degIn G B₀ v : ℤ)) ≤ (soloH.card : ℤ)
  omega

/-- Consequence of eq. (5) + Ore bound `d(v) + d(x) ≤ 2r` for any `x ∈ N_X(v)`:
the number of solo-hit helpers is at least `k_x - 1 + t`. -/
lemma request_count_ge_kVal {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hore : HasOreDegreeLe G (2 * r)) {c : V → Fin r} {iS X : Fin r}
    (hXacc : X ∈ accClasses G c iS)
    {helpers : Finset (Fin r)} (hsub : helpers ⊆ (accClasses G c iS).erase X)
    {v x : V} (hvB : v ∈ Bset G c iS)
    (hX2 : 2 ≤ (N_in G (colorClass c X) v).card) (hvx : G.Adj v x) :
    kValInt G (accCount G c iS) (inaccCount G c iS) helpers.card x - 1 + (degIn G (Bset G c iS) v : ℤ) ≤
      ((helpers.filter (fun H => (N_in G (colorClass c H) v).card = 1)).card : ℤ) := by
  have hreq := request_count_lower hXacc hsub hvB hX2
  have hsum : G.degree v + G.degree x ≤ 2 * r := hore v x hvx
  have hr : accCount G c iS + inaccCount G c iS = r := accCount_add_inaccCount G c iS
  unfold kValInt
  omega

end CostAndRequests

/-! ## Section 8.2: Paths That Must Survive & Helper Exchange States -/

section HelperExits
open Classical

/-- Variant of `shift_simple_path` that ALSO records that NO vertex leaves the terminal class `v`
of the path `p` (so `colorClass c v ⊆ colorClass c' v` and `colorClass c' v` gains only vertices
from `p`!). -/
lemma shift_simple_path_keep_last {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} (hprop : IsProper G c) {p : List (Fin r)} {u v : Fin r}
    (hnodup : p.Nodup) (hhead : p.head? = some u) (hlast : p.getLast? = some v)
    (hchain : p.IsChain (MoveArc G c)) :
    ∃ c' : V → Fin r,
      IsProper G c' ∧
      colorClass c' u ⊆ colorClass c u ∧
      colorClass c v ⊆ colorClass c' v ∧
      (∀ k : Fin r, k ∉ p → colorClass c' k = colorClass c k) ∧
      (∀ x : V, c' x ≠ c x → c x ∈ p ∧ c x ≠ v ∧ c' x ∈ p) ∧
      (u = v → c' = c) ∧
      (u ≠ v →
        (colorClass c' u).card + 1 = (colorClass c u).card ∧
        (colorClass c' v).card = (colorClass c v).card + 1 ∧
        (∀ k : Fin r, k ≠ u → k ≠ v → (colorClass c' k).card = (colorClass c k).card)) := by
  induction p generalizing u with
  | nil => simp at hhead
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead; subst hlast
      exact ⟨c, hprop, Finset.Subset.refl _, Finset.Subset.refl _,
        fun _ _ => rfl, fun _ h => False.elim (h rfl), fun _ => rfl, fun h => False.elim (h rfl)⟩
    | cons b rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨ha_not_t, hnodup_t⟩
      rw [List.isChain_cons_cons] at hchain
      rcases hchain with ⟨hab, hchain_t⟩
      have hab_ne : a ≠ b := fun h => ha_not_t (by simp [h])
      have hlast_t : (b :: rest).getLast? = some v := by simpa [List.getLast?_cons_cons] using hlast
      have hav : a ≠ v := fun h => ha_not_t (h ▸ List.mem_of_getLast? hlast_t)
      obtain ⟨c₁, hc₁_prop, hc₁_sub_b, hc₁_keep_v, hc₁_out, hc₁_moved, hc₁_eq, hc₁_sizes⟩ :=
        ih hnodup_t rfl hlast_t hchain_t
      rcases hab with ⟨w, _, hcw, hw_miss⟩
      have hc₁_a : colorClass c₁ a = colorClass c a := hc₁_out a ha_not_t
      have hc₁w : c₁ w = a := by
        have hw_in : w ∈ colorClass c₁ a := by rw [hc₁_a]; simp [colorClass, hcw]
        simpa [colorClass] using hw_in
      have hw_wit_c₁ : IsWitness G c₁ a b w :=
        ⟨hab_ne, hc₁w, fun y hy => hw_miss y (hc₁_sub_b hy)⟩
      let c' : V → Fin r := shiftOne c₁ b w
      have hc'_prop : IsProper G c' := shiftOne_proper hc₁_prop hw_wit_c₁
      have hc'_a : colorClass c' a = (colorClass c a).erase w := by
        rw [shiftOne_colorClass_source c₁ hab_ne, hc₁_a]
      have hc'_b : colorClass c' b = insert w (colorClass c₁ b) := shiftOne_colorClass_target c₁
      have hw_not_c₁b : w ∉ colorClass c₁ b := by
        intro hmem; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hab_ne (hc₁w.symm.trans hmem)
      have hw_in_ca : w ∈ colorClass c a := by simp [colorClass, hcw]
      refine ⟨c', hc'_prop, ?_, ?_, ?_, ?_, fun h => False.elim (hav h), ?_⟩
      · rw [hc'_a]; exact Finset.erase_subset w (colorClass c a)
      · intro x hx
        have hx1 : x ∈ colorClass c₁ v := hc₁_keep_v hx
        by_cases hbv : b = v
        · rw [← hbv, hc'_b]; exact Finset.mem_insert.mpr (Or.inr (hbv ▸ hx1))
        · rw [shiftOne_colorClass_other c₁ hc₁w hav.symm (Ne.symm hbv)]; exact hx1
      · intro k hk
        have hka : k ≠ a := fun h => hk (by simp [h])
        have hk_not_t : k ∉ b :: rest := fun h => hk (List.mem_cons_of_mem a h)
        have hkb : k ≠ b := fun h => hk_not_t (by simp [h])
        rw [shiftOne_colorClass_other c₁ hc₁w hka hkb, hc₁_out k hk_not_t]
      · intro x hx
        by_cases hxw : x = w
        · subst hxw
          exact ⟨by simp [hcw], by rw [hcw]; exact hav, by simp [c', shiftOne]⟩
        · have hx1 : c' x = c₁ x := Function.update_of_ne hxw _ _
          rw [hx1] at hx ⊢
          rcases hc₁_moved x hx with ⟨h1, h2, h3⟩
          exact ⟨List.mem_cons_of_mem a h1, h2, List.mem_cons_of_mem a h3⟩
      · intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [hc'_a, Finset.card_erase_add_one hw_in_ca]
        · by_cases hbv : b = v
          · subst hbv; rw [hc'_b, Finset.card_insert_of_notMem hw_not_c₁b, hc₁_eq rfl]
          · rw [shiftOne_colorClass_other c₁ hc₁w hav.symm (Ne.symm hbv)]; exact (hc₁_sizes hbv).2.1
        · intro k hka hkv
          by_cases hkb : k = b
          · subst hkb; rw [hc'_b, Finset.card_insert_of_notMem hw_not_c₁b]; exact (hc₁_sizes hkv).1
          · rw [shiftOne_colorClass_other c₁ hc₁w hka hkb]
            by_cases hbv : b = v
            · subst hbv; rw [hc₁_eq rfl]
            · exact (hc₁_sizes hbv).2.2 k hkb hkv

/-- Helper: shifting a simple path `p` inside `S_dom ⊆ accClasses` from `u` to `v` on an induced
coloring `f : ↥(A_set : Set V) → Fin r` where `f` agrees with `c₀` on every `U ∈ S_dom`! -/
lemma shift_in_subdomain {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {c₀ : V → Fin r} {iS iL : Fin r} (_hnear : IsNearColoring G r s c₀ iS iL)
    {A_set : Finset V} (f : ↥(A_set : Set V) → Fin r)
    (hf_prop : IsProper (G.induce (A_set : Set V)) f)
    {S_dom : Finset (Fin r)} (_hS_acc : S_dom ⊆ accClasses G c₀ iS)
    (hf_agree : ∀ U ∈ S_dom, ∀ x : V, (∃ h : x ∈ A_set, f ⟨x, h⟩ = U) ↔ x ∈ colorClass c₀ U)
    {u v : Fin r} (_hu : u ∈ S_dom) (_hv : v ∈ S_dom)
    (hreach : ReachesIn G c₀ S_dom u v) :
    ∃ f' : ↥(A_set : Set V) → Fin r,
      IsProper (G.induce (A_set : Set V)) f' ∧
      (∀ z : ↥(A_set : Set V), f' z = u → f z = u) ∧
      (∀ z : ↥(A_set : Set V), f z = v → f' z = v) ∧
      (∀ k : Fin r, k ∉ S_dom → ∀ z, f' z = k ↔ f z = k) ∧
      (∀ z, f' z ≠ f z → f z ∈ S_dom ∧ f z ≠ v ∧ f' z ∈ S_dom) ∧
      (u = v → f' = f) ∧
      (u ≠ v →
        (Finset.univ.filter (fun z => f' z = u)).card + 1 = (Finset.univ.filter (fun z => f z = u)).card ∧
        (Finset.univ.filter (fun z => f' z = v)).card = (Finset.univ.filter (fun z => f z = v)).card + 1 ∧
        (∀ k : Fin r, k ≠ u → k ≠ v →
          (Finset.univ.filter (fun z => f' z = k)).card = (Finset.univ.filter (fun z => f z = k)).card)) := by
  obtain ⟨p, hnodup, hmem, hhead, hlast, hchain⟩ := exists_simple_path_of_reachesIn hreach
  -- Lift `MoveArc G c₀` along `p` to `MoveArc (G.induce (A_set : Set V)) f`!
  have hchain_f : p.IsChain (MoveArc (G.induce (A_set : Set V)) f) := by
    have haux : ∀ l : List (Fin r), (∀ k ∈ l, k ∈ S_dom) → l.IsChain (MoveArc G c₀) →
        l.IsChain (MoveArc (G.induce (A_set : Set V)) f) := by
      intro l hl hch
      induction l with
      | nil => simp
      | cons a t ih =>
        cases t with
        | nil => simp
        | cons b rest =>
          rw [List.isChain_cons_cons] at hch ⊢
          refine ⟨?_, ih (fun k hk => hl k (List.mem_cons_of_mem a hk)) hch.2⟩
          rcases hch.1 with ⟨w, hab, hcw, hmiss⟩
          have haS : a ∈ S_dom := hl a (by simp)
          have hbS : b ∈ S_dom := hl b (by simp)
          have hw_in : w ∈ colorClass c₀ a := by simp [colorClass, hcw]
          rcases (hf_agree a haS w).mpr hw_in with ⟨hwA, hfw⟩
          refine ⟨⟨w, hwA⟩, hab, hfw, fun y hy hadj => ?_⟩
          have hyb : y.1 ∈ colorClass c₀ b := (hf_agree b hbS y.1).mp ⟨y.2, (Finset.mem_filter.mp hy).2⟩
          exact hmiss y.1 hyb hadj
    exact haux p hmem hchain
  obtain ⟨f', hf'_prop, hf'_sub_u, hf'_keep_v, hf'_out, hf'_moved, hf'_eq, hf'_sizes⟩ :=
    shift_simple_path_keep_last hf_prop hnodup hhead hlast hchain_f
  refine ⟨f', hf'_prop,
    fun z hz => (Finset.mem_filter.mp (hf'_sub_u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))).2,
    fun z hz => (Finset.mem_filter.mp (hf'_keep_v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))).2,
    fun k hk z => by
      have hkp : k ∉ p := fun hp => hk (hmem k hp)
      have h1 := hf'_out k hkp
      constructor <;> intro hz
      · have h2 : z ∈ colorClass f' k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
        rw [h1] at h2; exact (Finset.mem_filter.mp h2).2
      · have h2 : z ∈ colorClass f k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
        rw [← h1] at h2; exact (Finset.mem_filter.mp h2).2,
    fun z hz => by
      rcases hf'_moved z hz with ⟨h1, h2, h3⟩
      exact ⟨hmem _ h1, h2, hmem _ h3⟩,
    hf'_eq, hf'_sizes⟩

/-- Case 1 of Section 8.2: a full terminal helper `H ≠ X` in `c₀`. -/
structure TerminalHelperData {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c₀ : V → Fin r) (iS X H : Fin r) : Prop where
  hH_acc : H ∈ accClasses G c₀ iS
  hH_ne_X : H ≠ X
  hH_ne_S : H ≠ iS
  hH_term : IsTerminal G c₀ iS H
  hX_term : IsTerminal G c₀ iS X

/-- Case 2 of Section 8.2: a helper `H ≠ X` at the only exit of a group `𝒰` (`X ∈ 𝒰`, `iS ∉ 𝒰`),
passing the path test for root `v`.
Notice the unified condition `hlast_no_solo` on each last witness `w_U ∈ colorClass c₀ U_last`:
it holds automatically when `U_last` is terminal in `c₀` (by `clean` + `solo_immovable`) AND holds
by definition for the fixed direct witness from a nonterminal name in Section 12.1! -/
structure OnlyExitHelperData {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c₀ : V → Fin r) (iS X H : Fin r) (v : V) where
  𝒰 : Finset (Fin r)
  hH_acc : H ∈ accClasses G c₀ iS
  hH_ne_X : H ≠ X
  h𝒰_sub : 𝒰 ⊆ (accClasses G c₀ iS).erase H
  hX_mem : X ∈ 𝒰
  hS_not_mem : iS ∉ 𝒰
  /-- When `H = iS`, `𝒰` consists of ALL full accessible classes. -/
  hshort_full : H = iS → 𝒰 = (accClasses G c₀ iS).erase iS
  /-- When `H ≠ iS`, `H` has a fixed witness `w_out` going to `Z_out ∈ outside`, and every outside
  class reaches `iS` inside `outside = accClasses \ (insert H 𝒰)`. -/
  hfull_exit : H ≠ iS →
    (∃ w_out ∈ colorClass c₀ H, ∃ Z_out ∈ (accClasses G c₀ iS) \ insert H 𝒰,
      ¬ Meets G (colorClass c₀ Z_out) w_out) ∧
    (∀ Z ∈ (accClasses G c₀ iS) \ insert H 𝒰,
      ReachesIn G c₀ ((accClasses G c₀ iS) \ insert H 𝒰) Z iS)
  /-- Path test: every `U ∈ 𝒰` reaches some `U_last ∈ 𝒰` inside `𝒰` that has a witness `w_last`
  moving to `H₀`, missing root `v`, and NOT the unique `U_last`-neighbor of any original payer `z ∈ B₀`! -/
  hpath_test : ∀ U ∈ 𝒰, ∃ U_last ∈ 𝒰, ReachesIn G c₀ 𝒰 U U_last ∧
    ∃ w_last ∈ colorClass c₀ U_last,
      (¬ Meets G (colorClass c₀ H) w_last) ∧
      (¬ G.Adj w_last v) ∧
      (∀ z ∈ Bset G c₀ iS, N_in G (colorClass c₀ U_last) z ≠ {w_last})

/-- Unified Section 8.2 helper-exit specification for a helper `H ≠ X` and root `v`. -/
inductive HelperExitData {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c₀ : V → Fin r) (iS X H : Fin r) (v : V) where
  | terminal (d : TerminalHelperData G c₀ iS X H)
  | onlyExit (d : OnlyExitHelperData G c₀ iS X H v)

lemma HelperExitData.hH_acc {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c₀ : V → Fin r} {iS X H : Fin r} {v : V}
    (he : HelperExitData G c₀ iS X H v) : H ∈ accClasses G c₀ iS := by
  cases he with | terminal d => exact d.hH_acc | onlyExit d => exact d.hH_acc

lemma HelperExitData.hH_ne_X {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c₀ : V → Fin r} {iS X H : Fin r} {v : V}
    (he : HelperExitData G c₀ iS X H v) : H ≠ X := by
  cases he with | terminal d => exact d.hH_ne_X | onlyExit d => exact d.hH_ne_X

/-- Incoming vertex `u` misses every tested last witness of an `OnlyExitHelperData`
(vacuously true for a `TerminalHelperData`). -/
def HelperExitData.MissesTestedWitnesses {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c₀ : V → Fin r} {iS X H : Fin r} {v : V}
    (he : HelperExitData G c₀ iS X H v) (u : V) : Prop :=
  match he with
  | .terminal _ => True
  | .onlyExit d => ∀ U ∈ d.𝒰, ∃ U_last ∈ d.𝒰, ReachesIn G c₀ d.𝒰 U U_last ∧
      ∃ w_last ∈ colorClass c₀ U_last,
        (¬ Meets G (colorClass c₀ H) w_last) ∧
        (¬ G.Adj w_last v) ∧
        (¬ G.Adj w_last u) ∧
        (∀ z ∈ Bset G c₀ iS, N_in G (colorClass c₀ U_last) z ≠ {w_last})

/-- Intermediate exchange state at helper `H ≠ X` (Section 8.2–8.3):
`OutH ⊆ H₀` have moved from `H` to `D`, `InH ⊆ B₀` have moved from `B₀` to `H`,
with `|InH| = |OutH|`, `Hcur = (H₀ \ OutH) ∪ InH` independent, `Dcur = (B₀ \ InH) ∪ OutH`,
every `w ∈ Dcur` meeting all `a` current accessible classes, and all tested witnesses surviving! -/
structure HelperState {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c₀ : V → Fin r) (iS X H : Fin r) (v : V)
    (he : HelperExitData G c₀ iS X H v) where
  InH : Finset V
  OutH : Finset V
  hIn_sub : InH ⊆ Bset G c₀ iS
  hOut_sub : OutH ⊆ colorClass c₀ H
  hcard_eq : InH.card = OutH.card
  hH_indep : ∀ x ∈ (colorClass c₀ H \ OutH) ∪ InH,
    ∀ y ∈ (colorClass c₀ H \ OutH) ∪ InH, ¬ G.Adj x y
  /-- Every current payer meets every unchanged accessible class `Y ≠ H` AND `Hcur`. -/
  hD_meets_other : ∀ w ∈ (Bset G c₀ iS \ InH) ∪ OutH,
    ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) w
  hD_meets_H : ∀ w ∈ (Bset G c₀ iS \ InH) ∪ OutH,
    Meets G ((colorClass c₀ H \ OutH) ∪ InH) w
  /-- Every arrival in `InH` is either `v` or is solo in every unchanged accessible class `Y ≠ H`
  (automatically missed by every tested last witness!). -/
  hIn_solo_or_v : ∀ u ∈ InH, u = v ∨
    ∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) u).card = 1
  /-- Every departed vertex `p ∈ OutH` was immovable in `c₀` (so all movable witnesses in `H₀`
  stay in `H₀ \ OutH`!). -/
  hOut_immov : ∀ p ∈ OutH, ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) p

namespace HelperState

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ} {c₀ : V → Fin r} {iS iL X H : Fin r} {v : V}
variable {he : HelperExitData G c₀ iS X H v}

/-- Current helper class `Hcur = (H₀ \ OutH) ∪ InH`. -/
noncomputable def Hcur (hs : HelperState G c₀ iS X H v he) : Finset V :=
  (colorClass c₀ H \ hs.OutH) ∪ hs.InH

/-- Current payer set `Dcur = (B₀ \ InH) ∪ OutH`. -/
noncomputable def Dcur (hs : HelperState G c₀ iS X H v he) : Finset V :=
  (Bset G c₀ iS \ hs.InH) ∪ hs.OutH

/-- Current accessible vertex set `Acur = otherAcc(H) ∪ Hcur = univ \ Dcur`. -/
noncomputable def Acur (hs : HelperState G c₀ iS X H v he) : Finset V :=
  otherAcc G c₀ iS H ∪ hs.Hcur

lemma disj_H0_B0 (hHacc : H ∈ accClasses G c₀ iS) :
    Disjoint (colorClass c₀ H) (Bset G c₀ iS) := by
  rw [Finset.disjoint_left]
  intro w hwH hwB
  have hcw := (Finset.mem_filter.mp hwH).2
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwB).2).2 (hcw ▸ hHacc)

lemma disj_otherAcc_Hcur (hs : HelperState G c₀ iS X H v he) :
    Disjoint (otherAcc G c₀ iS H) hs.Hcur := by
  rw [Finset.disjoint_left]
  intro w hwO hwH
  have hcwO := mem_otherAcc_iff.mp hwO
  rcases Finset.mem_union.mp hwH with h1 | h2
  · exact (Finset.mem_erase.mp hcwO).1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
  · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hs.hIn_sub h2)).2).2 (Finset.mem_erase.mp hcwO).2

lemma Acur_eq_compl_Dcur (hs : HelperState G c₀ iS X H v he) :
    hs.Acur = Finset.univ \ hs.Dcur := by
  have hHacc := he.hH_acc
  have hdisj := disj_H0_B0 (G := G) hHacc
  ext w
  simp only [Acur, Hcur, Dcur, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_union, mem_otherAcc_iff, Finset.mem_erase]
  by_cases hwB : w ∈ Bset G c₀ iS
  · have hw_nH : w ∉ colorClass c₀ H := Finset.disjoint_right.mp hdisj hwB
    have hw_nA : c₀ w ∉ accClasses G c₀ iS := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwB).2).2
    have hw_nOut : w ∉ hs.OutH := fun h => hw_nH (hs.hOut_sub h)
    by_cases hwIn : w ∈ hs.InH <;> simp [hwB, hw_nH, hw_nA, hw_nOut, hwIn]
  · have hw_nIn : w ∉ hs.InH := fun h => hwB (hs.hIn_sub h)
    have hw_acc : c₀ w ∈ accClasses G c₀ iS := by
      by_contra hna
      exact hwB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hna⟩⟩)
    by_cases hwH : c₀ w = H
    · have hwH0 : w ∈ colorClass c₀ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwH⟩
      by_cases hwOut : w ∈ hs.OutH <;> simp [hwB, hw_nIn, hwH, hwH0, hwOut]
    · have hw_nH0 : w ∉ colorClass c₀ H := fun h => hwH (Finset.mem_filter.mp h).2
      have hw_nOut : w ∉ hs.OutH := fun h => hw_nH0 (hs.hOut_sub h)
      simp [hwB, hw_nIn, hwH, hw_acc, hw_nH0, hw_nOut]

lemma card_Hcur (hs : HelperState G c₀ iS X H v he) :
    hs.Hcur.card = (colorClass c₀ H).card := by
  have hdisj : Disjoint (colorClass c₀ H \ hs.OutH) hs.InH :=
    Disjoint.mono Finset.sdiff_subset hs.hIn_sub (disj_H0_B0 (G := G) he.hH_acc)
  rw [Hcur, Finset.card_union_of_disjoint hdisj]
  have h1 := Finset.card_sdiff_add_card_eq_card hs.hOut_sub
  have h2 := hs.hcard_eq; omega

lemma card_Dcur (hs : HelperState G c₀ iS X H v he) :
    hs.Dcur.card = (Bset G c₀ iS).card := by
  have hdisj : Disjoint (Bset G c₀ iS \ hs.InH) hs.OutH :=
    Disjoint.mono Finset.sdiff_subset hs.hOut_sub (disj_H0_B0 (G := G) he.hH_acc).symm
  rw [Dcur, Finset.card_union_of_disjoint hdisj]
  have h1 := Finset.card_sdiff_add_card_eq_card hs.hIn_sub
  have h2 := hs.hcard_eq; omega

/-- Current proper accessible coloring `fAcc : ↥(hs.Acur : Set V) → Fin r`:
gives color `H` on `Hcur` and `c₀` on `otherAcc(H)`. -/
noncomputable def fAcc (hs : HelperState G c₀ iS X H v he) : ↥(hs.Acur : Set V) → Fin r :=
  fun z => if z.1 ∈ hs.Hcur then H else c₀ z.1

lemma fAcc_proper (hs : HelperState G c₀ iS X H v he) (hprop : IsProper G c₀) :
    IsProper (G.induce (hs.Acur : Set V)) hs.fAcc := by
  intro x y hxy hEq
  by_cases hx : x.1 ∈ hs.Hcur <;> by_cases hy : y.1 ∈ hs.Hcur
  · exact hs.hH_indep x.1 hx y.1 hy hxy
  · simp only [fAcc, hx, hy, ↓reduceIte] at hEq
    have hyO : y.1 ∈ otherAcc G c₀ iS H := (Finset.mem_union.mp (Finset.mem_coe.mp y.2)).resolve_right hy
    exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp hyO)).1 hEq.symm
  · simp only [fAcc, hx, hy, ↓reduceIte] at hEq
    have hxO : x.1 ∈ otherAcc G c₀ iS H := (Finset.mem_union.mp (Finset.mem_coe.mp x.2)).resolve_right hx
    exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp hxO)).1 hEq
  · simp only [fAcc, hx, hy, ↓reduceIte] at hEq
    exact hprop x.1 y.1 hxy hEq

lemma fAcc_mem_acc (hs : HelperState G c₀ iS X H v he) (z : ↥(hs.Acur : Set V)) :
    hs.fAcc z ∈ accClasses G c₀ iS := by
  by_cases hz : z.1 ∈ hs.Hcur
  · simp only [fAcc, hz, ↓reduceIte]; exact he.hH_acc
  · simp only [fAcc, hz, ↓reduceIte]
    exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp
      ((Finset.mem_union.mp (Finset.mem_coe.mp z.2)).resolve_right hz))).2

lemma fAcc_fiber_other (hs : HelperState G c₀ iS X H v he) {Y : Fin r}
    (hY : Y ∈ (accClasses G c₀ iS).erase H) (x : V) :
    (∃ h : x ∈ hs.Acur, hs.fAcc ⟨x, h⟩ = Y) ↔ x ∈ colorClass c₀ Y := by
  constructor
  · rintro ⟨hxA, hfx⟩
    by_cases hxH : x ∈ hs.Hcur
    · simp only [fAcc, hxH, ↓reduceIte] at hfx
      exact False.elim ((Finset.mem_erase.mp hY).1 hfx.symm)
    · simp only [fAcc, hxH, ↓reduceIte] at hfx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
  · intro hxY
    have hcx : c₀ x = Y := (Finset.mem_filter.mp hxY).2
    have hxO : x ∈ otherAcc G c₀ iS H := mem_otherAcc_iff.mpr (hcx.symm ▸ hY)
    have hx_nH : x ∉ hs.Hcur := Finset.disjoint_left.mp hs.disj_otherAcc_Hcur hxO
    refine ⟨Finset.mem_union.mpr (Or.inl hxO), ?_⟩
    simp only [fAcc, hx_nH, ↓reduceIte]; exact hcx

lemma fAcc_fiber_H (hs : HelperState G c₀ iS X H v he) (x : V) :
    (∃ h : x ∈ hs.Acur, hs.fAcc ⟨x, h⟩ = H) ↔ x ∈ hs.Hcur := by
  constructor
  · rintro ⟨hxA, hfx⟩
    by_cases hxH : x ∈ hs.Hcur
    · exact hxH
    · simp only [fAcc, hxH, ↓reduceIte] at hfx
      have hxO := (Finset.mem_union.mp hxA).resolve_right hxH
      exact False.elim ((Finset.mem_erase.mp (mem_otherAcc_iff.mp hxO)).1 hfx)
  · intro hxH
    exact ⟨Finset.mem_union.mpr (Or.inr hxH), by simp only [fAcc, hxH, ↓reduceIte]⟩

lemma fAcc_card_other (hs : HelperState G c₀ iS X H v he) {Y : Fin r}
    (hY : Y ∈ (accClasses G c₀ iS).erase H) :
    (Finset.univ.filter (fun z : ↥(hs.Acur : Set V) => hs.fAcc z = Y)).card = (colorClass c₀ Y).card := by
  refine Finset.card_bij (fun z _ => z.1)
    (fun z hz => (hs.fAcc_fiber_other hY z.1).mp ⟨Finset.mem_coe.mp z.2, (Finset.mem_filter.mp hz).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => by
      rcases (hs.fAcc_fiber_other hY x).mpr hx with ⟨hxA, hfx⟩
      exact ⟨⟨x, Finset.mem_coe.mpr hxA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩, rfl⟩)

lemma fAcc_card_H (hs : HelperState G c₀ iS X H v he) :
    (Finset.univ.filter (fun z : ↥(hs.Acur : Set V) => hs.fAcc z = H)).card = (colorClass c₀ H).card := by
  rw [← hs.card_Hcur]
  refine Finset.card_bij (fun z _ => z.1)
    (fun z hz => (hs.fAcc_fiber_H z.1).mp ⟨Finset.mem_coe.mp z.2, (Finset.mem_filter.mp hz).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => by
      rcases (hs.fAcc_fiber_H x).mpr hx with ⟨hxA, hfx⟩
      exact ⟨⟨x, Finset.mem_coe.mpr hxA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩, rfl⟩)

/-- Initial state at `InH = ∅`, `OutH = ∅`. -/
noncomputable def ofBase (hprop : IsProper G c₀) (he : HelperExitData G c₀ iS X H v) :
    HelperState G c₀ iS X H v he where
  InH := ∅
  OutH := ∅
  hIn_sub := Finset.empty_subset _
  hOut_sub := Finset.empty_subset _
  hcard_eq := rfl
  hH_indep := fun x hx y hy hadj => by
    simp only [Finset.sdiff_empty, Finset.union_empty] at hx hy
    exact hprop x y hadj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  hD_meets_other := fun w hw Y hY => by
    simp only [Finset.sdiff_empty, Finset.union_empty] at hw
    exact Bset_meets_acc hw (Finset.mem_erase.mp hY).2
  hD_meets_H := fun w hw => by
    simp only [Finset.sdiff_empty, Finset.union_empty] at hw ⊢
    exact Bset_meets_acc hw he.hH_acc
  hIn_solo_or_v := fun _ hu => False.elim (Finset.notMem_empty _ hu)
  hOut_immov := fun _ hp => False.elim (Finset.notMem_empty _ hp)

lemma ore_Dcur (hs : HelperState G c₀ iS X H v he) (hore : HasOreDegreeLe G (2 * r)) :
    HasOreDegreeLe (G.induce (hs.Dcur : Set V)) (2 * inaccCount G c₀ iS) := by
  intro x y hxy
  have hsub_deg : ∀ (w : V) (hwD : w ∈ hs.Dcur),
      (G.induce (hs.Dcur : Set V)).degree ⟨w, Finset.mem_coe.mpr hwD⟩ + accCount G c₀ iS ≤ G.degree w := by
    intro w hwD
    have hacc_w : accCount G c₀ iS ≤ degIn G hs.Acur w := by
      let f_w : Fin r → Finset V := fun Y =>
        if Y = H then N_in G hs.Hcur w else N_in G (colorClass c₀ Y) w
      have hdisj : Set.PairwiseDisjoint (accClasses G c₀ iS : Set (Fin r)) f_w := by
        intro Y₁ hY₁ Y₂ hY₂ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro z hz1 hz2
        by_cases h1 : Y₁ = H
        · subst Y₁
          have h2 : Y₂ ≠ H := hne.symm
          simp only [f_w, ↓reduceIte, h2] at hz1 hz2
          have hzO : z ∈ otherAcc G c₀ iS H :=
            mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (mem_N_in.mp hz2).2).2.symm ▸
              Finset.mem_erase.mpr ⟨h2, Finset.mem_coe.mp hY₂⟩)
          exact Finset.disjoint_left.mp hs.disj_otherAcc_Hcur hzO (mem_N_in.mp hz1).2
        · by_cases h2 : Y₂ = H
          · subst Y₂
            simp only [f_w, ↓reduceIte, h1] at hz1 hz2
            have hzO : z ∈ otherAcc G c₀ iS H :=
              mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (mem_N_in.mp hz1).2).2.symm ▸
                Finset.mem_erase.mpr ⟨h1, Finset.mem_coe.mp hY₁⟩)
            exact Finset.disjoint_left.mp hs.disj_otherAcc_Hcur hzO (mem_N_in.mp hz2).2
          · simp only [f_w, h1, h2, ↓reduceIte] at hz1 hz2
            exact hne ((Finset.mem_filter.mp (mem_N_in.mp hz1).2).2.symm.trans
              (Finset.mem_filter.mp (mem_N_in.mp hz2).2).2)
      have hsub : (accClasses G c₀ iS).biUnion f_w ⊆ N_in G hs.Acur w := by
        intro z hz
        rcases Finset.mem_biUnion.mp hz with ⟨Y, hY, hzY⟩
        by_cases hYH : Y = H
        · simp only [f_w, hYH, ↓reduceIte] at hzY
          exact mem_N_in.mpr ⟨(mem_N_in.mp hzY).1, Finset.mem_union.mpr (Or.inr (mem_N_in.mp hzY).2)⟩
        · simp only [f_w, hYH, ↓reduceIte] at hzY
          have hzO : z ∈ otherAcc G c₀ iS H :=
            mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (mem_N_in.mp hzY).2).2.symm ▸
              Finset.mem_erase.mpr ⟨hYH, hY⟩)
          exact mem_N_in.mpr ⟨(mem_N_in.mp hzY).1, Finset.mem_union.mpr (Or.inl hzO)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj] at hc
      have hge : (accClasses G c₀ iS).card ≤ ∑ Y ∈ accClasses G c₀ iS, (f_w Y).card := by
        calc (accClasses G c₀ iS).card = ∑ _Y ∈ accClasses G c₀ iS, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
              by_cases hYH : Y = H
              · simp only [f_w, hYH, ↓reduceIte]
                rcases hs.hD_meets_H w hwD with ⟨z, hzH, hzw⟩
                exact Finset.card_pos.mpr ⟨z, mem_N_in.mpr ⟨hzw, hzH⟩⟩
              · simp only [f_w, hYH, ↓reduceIte]
                rcases hs.hD_meets_other w hwD Y (Finset.mem_erase.mpr ⟨hYH, hY⟩) with ⟨z, hzY, hzw⟩
                exact Finset.card_pos.mpr ⟨z, mem_N_in.mpr ⟨hzw, hzY⟩⟩)
      unfold accCount degIn; omega
    have hdeg_D : (G.induce (hs.Dcur : Set V)).degree ⟨w, Finset.mem_coe.mpr hwD⟩ = degIn G hs.Dcur w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      unfold degIn
      refine Finset.card_bij (fun z _ => z.1)
        (fun z hz => mem_N_in.mpr ⟨(SimpleGraph.mem_neighborFinset (G.induce (hs.Dcur : Set V)) _ _).mp hz, Finset.mem_coe.mp z.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, Finset.mem_coe.mpr (mem_N_in.mp hz).2⟩,
          (SimpleGraph.mem_neighborFinset (G.induce (hs.Dcur : Set V)) _ _).mpr (mem_N_in.mp hz).1, rfl⟩)
    have hdisj_AD : Disjoint hs.Acur hs.Dcur := by rw [hs.Acur_eq_compl_Dcur]; exact Finset.sdiff_disjoint
    have hsum_AD : degIn G hs.Dcur w + degIn G hs.Acur w ≤ G.degree w := by
      have h1 : Disjoint (N_in G hs.Dcur w) (N_in G hs.Acur w) :=
        Finset.disjoint_left.mpr (fun z h1 h2 =>
          Finset.disjoint_right.mp hdisj_AD (mem_N_in.mp h1).2 (mem_N_in.mp h2).2)
      have h2 : N_in G hs.Dcur w ∪ N_in G hs.Acur w ⊆ G.neighborFinset w := by
        intro z hz; rcases Finset.mem_union.mp hz with h | h <;>
          exact (G.mem_neighborFinset w z).mpr (mem_N_in.mp h).1
      have hc := Finset.card_le_card h2
      rw [Finset.card_union_of_disjoint h1, SimpleGraph.card_neighborFinset_eq_degree] at hc
      exact hc
    rw [hdeg_D]; omega
  have hx := hsub_deg x.1 (Finset.mem_coe.mp x.2)
  have hy := hsub_deg y.1 (Finset.mem_coe.mp y.2)
  change (G.induce (hs.Dcur : Set V)).degree x + accCount G c₀ iS ≤ G.degree x.1 at hx
  change (G.induce (hs.Dcur : Set V)).degree y + accCount G c₀ iS ≤ G.degree y.1 at hy
  have hor := hore x.1 y.1 hxy
  have hr := accCount_add_inaccCount G c₀ iS
  omega

/-- Every tested last witness `w_last ∈ colorClass c₀ U_last` in an `OnlyExitHelperData` misses
EVERY current arrival `u ∈ hs.InH` (and hence misses ALL of `hs.Hcur`)! -/
lemma onlyExit_lastWitness_misses_Hcur {d : OnlyExitHelperData G c₀ iS X H v}
    (hs : HelperState G c₀ iS X H v (.onlyExit d))
    {U_last : Fin r} (hU_last : U_last ∈ d.𝒰) {w_last : V}
    (hw_mem : w_last ∈ colorClass c₀ U_last)
    (hw_miss_H0 : ¬ Meets G (colorClass c₀ H) w_last)
    (hw_miss_v : ¬ G.Adj w_last v)
    (hw_no_solo : ∀ z ∈ Bset G c₀ iS, N_in G (colorClass c₀ U_last) z ≠ {w_last}) :
    ∀ u ∈ hs.Hcur, ¬ G.Adj w_last u := by
  intro u hu hadj
  rcases Finset.mem_union.mp hu with h1 | h2
  · exact hw_miss_H0 ⟨u, (Finset.mem_sdiff.mp h1).1, hadj⟩
  · rcases hs.hIn_solo_or_v u h2 with rfl | hsolo_all
    · exact hw_miss_v hadj
    · have hU_er : U_last ∈ (accClasses G c₀ iS).erase H := d.h𝒰_sub hU_last
      have hcard1 := hsolo_all U_last hU_er
      have hw_in_N : w_last ∈ N_in G (colorClass c₀ U_last) u := mem_N_in.mpr ⟨hadj.symm, hw_mem⟩
      rcases Finset.card_eq_one.mp hcard1 with ⟨y, hy⟩
      have hwy : w_last = y := Finset.mem_singleton.mp (hy ▸ hw_in_N)
      exact hw_no_solo u (hs.hIn_sub h2) (by rwa [hwy])

/-- Unified Capability 1 (`export_from_H`): in `HelperState hs`, if `p ∈ Hcur` misses some OTHER
accessible class `Y ∈ acc₀.erase H`, and `u ∈ Dcur` is a deletable solo at `p` in `Hcur` (missing
every tested last witness when `OnlyExit`), then `G` admits an equal `r`-coloring! -/
theorem export_from_H (hs : HelperState G c₀ iS X H v he)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    {p u : V} (hpH : p ∈ hs.Hcur) (huD : u ∈ hs.Dcur)
    (hu_solo : N_in G hs.Hcur u = {p})
    (hu_del : EquitablyColorableFin (G.induce (hs.Dcur.erase u : Set V)) (inaccCount G c₀ iS))
    (hu_miss_wit : he.MissesTestedWitnesses u)
    {Y : Fin r} (hY : Y ∈ (accClasses G c₀ iS).erase H)
    (hp_miss_Y : ¬ Meets G (colorClass c₀ Y) p) :
    EquitablyColorableFin G r := by
  have hHacc := he.hH_acc
  have hYacc := (Finset.mem_erase.mp hY).2
  have hYneH := (Finset.mem_erase.mp hY).1
  have hYL : Y ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hYacc)
  have hHL : H ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hHacc)
  have hcard_Du : (hs.Dcur.erase u).card = inaccCount G c₀ iS * s := by
    have h1 := Finset.card_erase_add_one huD
    have h2 := hs.card_Dcur
    have h3 := (card_Aset_and_Bset hnear hfail).2
    omega
  -- Helper to assemble an equal coloring from any proper `g : ↥(insert u hs.Acur : Set V) → Fin r`
  -- with all `a` accessible classes of size `s`!
  have hA_compl : Finset.univ \ hs.Dcur.erase u = insert u hs.Acur := by
    rw [hs.Acur_eq_compl_Dcur]
    ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert]
    by_cases hzu : z = u
    · subst hzu; simp
    · simp [hzu]
  have hu_not_A : u ∉ hs.Acur := by rw [hs.Acur_eq_compl_Dcur]; simp [huD]
  have hp_in_A : p ∈ hs.Acur := Finset.mem_union.mpr (Or.inr hpH)
  have hup_ne : u ≠ p := fun h => hu_not_A (h ▸ hp_in_A)
  have hu_miss_Her : ∀ z ∈ hs.Hcur.erase p, ¬ G.Adj u z := fun z hz hadj => by
    have h1 : z ∈ N_in G hs.Hcur u := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hz).2⟩
    rw [hu_solo] at h1
    exact (Finset.mem_erase.mp hz).1 (Finset.mem_singleton.mp h1)
  have hfinish : ∀ g : ↥(hs.Acur : Set V) → Fin r,
      IsProper (G.induce (hs.Acur : Set V)) g →
      (∀ z, g z ∈ accClasses G c₀ iS) →
      (∀ z : ↥(hs.Acur : Set V), g z = H → ¬ G.Adj u z.1) →
      (Finset.univ.filter (fun z => g z = H)).card + 1 = s →
      (∀ U ∈ (accClasses G c₀ iS).erase H, (Finset.univ.filter (fun z => g z = U)).card = s) →
      EquitablyColorableFin G r := by
    intro g hg_prop hg_mem hg_u hg_cardH hg_cardO
    let fA : ↥(Finset.univ \ hs.Dcur.erase u : Finset V) → Fin r := fun z =>
      if hzu : z.1 = u then H
      else g ⟨z.1, Finset.mem_coe.mpr ((Finset.mem_insert.mp (by
        let v₀ : V := z.1; have hz2 : v₀ ∈ Finset.univ \ hs.Dcur.erase u := Finset.mem_coe.mp z.2
        rwa [hA_compl] at hz2)).resolve_left hzu)⟩
    refine equal_coloring_of_split hcard_Du hu_del fA ?_ ?_ ?_
    · intro x y hxy hEq
      by_cases hxu : x.1 = u <;> by_cases hyu : y.1 = u
      · exact hxy.ne (Subtype.ext (hxu.trans hyu.symm))
      · simp only [fA, hxu, hyu, ↓reduceDIte] at hEq
        change G.Adj x.1 y.1 at hxy; rw [hxu] at hxy
        exact hg_u _ hEq.symm hxy
      · simp only [fA, hxu, hyu, ↓reduceDIte] at hEq
        change G.Adj x.1 y.1 at hxy; rw [hyu] at hxy
        exact hg_u _ hEq hxy.symm
      · simp only [fA, hxu, hyu, ↓reduceDIte] at hEq
        exact hg_prop ⟨x.1, _⟩ ⟨y.1, _⟩ hxy hEq
    · intro z
      by_cases hzu : z.1 = u
      · simp only [fA, hzu, ↓reduceDIte]; exact hHacc
      · simp only [fA, hzu, ↓reduceDIte]; exact hg_mem _
    · intro U hU
      by_cases hUH : U = H
      · subst U
        have hu_mem_compl : u ∈ Finset.univ \ hs.Dcur.erase u := by rw [hA_compl]; exact Finset.mem_insert_self _ _
        let u' : ↥(Finset.univ \ hs.Dcur.erase u : Finset V) := ⟨u, Finset.mem_coe.mpr hu_mem_compl⟩
        have hu'_mem : u' ∈ Finset.univ.filter (fun z => fA z = H) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fA, u']⟩
        have hbij : ((Finset.univ.filter (fun z => fA z = H)).erase u').card =
            (Finset.univ.filter (fun z : ↥(hs.Acur : Set V) => g z = H)).card := by
          refine Finset.card_bij
            (fun z hz => ⟨z.1, (Finset.mem_insert.mp (hA_compl ▸ Finset.mem_coe.mp z.2)).resolve_left
              (fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h))⟩)
            (fun z hz => by
              have hne : z.1 ≠ u := fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h)
              have hfz := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
              simp only [fA, hne, ↓reduceDIte] at hfz
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩)
            (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun z hz => by
              have hne : z.1 ≠ u := fun h => hu_not_A (h ▸ Finset.mem_coe.mp z.2)
              refine ⟨⟨z.1, Finset.mem_coe.mpr (by rw [hA_compl]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_coe.mp z.2)))⟩,
                Finset.mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [fA, hne, ↓reduceDIte]; exact (Finset.mem_filter.mp hz).2⟩⟩,
                Subtype.ext rfl⟩)
        have h1 := Finset.card_erase_add_one hu'_mem
        omega
      · rw [← hg_cardO U (Finset.mem_erase.mpr ⟨hUH, hU⟩)]
        refine Finset.card_bij
          (fun z hz => ⟨z.1, Finset.mem_coe.mpr ((Finset.mem_insert.mp (by
              let v₀ : V := z.1
              have hz2 : v₀ ∈ Finset.univ \ hs.Dcur.erase u := Finset.mem_coe.mp z.2
              rwa [hA_compl] at hz2)).resolve_left (fun h => by
            have hfz := (Finset.mem_filter.mp hz).2; simp only [fA, h, ↓reduceDIte] at hfz; exact hUH hfz.symm))⟩)
          (fun z hz => by
            have hne : z.1 ≠ u := fun h => by
              have hfz := (Finset.mem_filter.mp hz).2; simp only [fA, h, ↓reduceDIte] at hfz; exact hUH hfz.symm
            have hfz := (Finset.mem_filter.mp hz).2; simp only [fA, hne, ↓reduceDIte] at hfz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun z hz => by
            have hne : z.1 ≠ u := fun h => hu_not_A (h ▸ Finset.mem_coe.mp z.2)
            refine ⟨⟨z.1, Finset.mem_coe.mpr (by rw [hA_compl]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_coe.mp z.2)))⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [fA, hne, ↓reduceDIte]; exact (Finset.mem_filter.mp hz).2⟩,
              Subtype.ext rfl⟩)
  -- Helper for shifting an outside path `Y → ... → iS` inside a subdomain `S_dom ⊆ acc₀.erase H`,
  -- then putting `p` into `Y` (leaving `H` of size `s - 1` when `H ≠ iS`)!
  have hshift_out : ∀ (S_dom : Finset (Fin r)),
      S_dom ⊆ (accClasses G c₀ iS).erase H → Y ∈ S_dom → iS ∈ S_dom →
      ReachesIn G c₀ S_dom Y iS → H ≠ iS → EquitablyColorableFin G r := by
    intro S_dom hS_sub hYS hSS hreach hHneS
    obtain ⟨f₁, hf₁_prop, hf₁_subY, _, hf₁_out, hf₁_moved, hf₁_eq, hf₁_sizes⟩ :=
      shift_in_subdomain hnear hs.fAcc (hs.fAcc_proper hnear.2.1)
        (Finset.Subset.trans hS_sub (Finset.erase_subset _ _))
        (fun U hU x => hs.fAcc_fiber_other (hS_sub hU) x) hYS hSS hreach
    have hH_not_S : H ∉ S_dom := fun h => (Finset.mem_erase.mp (hS_sub h)).1 rfl
    let pA : ↥(hs.Acur : Set V) := ⟨p, Finset.mem_coe.mpr hp_in_A⟩
    have hf₁_p : f₁ pA = H := (hf₁_out H hH_not_S pA).mpr (by simp [fAcc, pA, hpH])
    let g : ↥(hs.Acur : Set V) → Fin r := Function.update f₁ pA Y
    have hfp_in_H : pA ∈ Finset.univ.filter (fun z => f₁ z = H) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₁_p⟩
    have hfp_not_Y : pA ∉ Finset.univ.filter (fun z => f₁ z = Y) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf₁_p]; exact hYneH.symm
    have hcard_f₁_H : (Finset.univ.filter (fun z => f₁ z = H)).card = s := by
      have h1 : Finset.univ.filter (fun z => f₁ z = H) = Finset.univ.filter (fun z => hs.fAcc z = H) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hf₁_out H hH_not_S z
      rw [h1, hs.fAcc_card_H, hnear.2.2.2.2 H hHneS hHL]
    have hcard_f₁_Y : (Finset.univ.filter (fun z => f₁ z = Y)).card + 1 = s := by
      by_cases hYS_eq : Y = iS
      · subst hYS_eq; rw [hf₁_eq rfl, hs.fAcc_card_other hY]; exact hnear.2.2.1
      · have h1 := (hf₁_sizes hYS_eq).1
        rw [hs.fAcc_card_other hY, hnear.2.2.2.2 Y hYS_eq hYL] at h1; exact h1
    refine hfinish g ?_ ?_ ?_ ?_ ?_
    · intro x y hxy hEq
      by_cases hx : x = pA <;> by_cases hy : y = pA
      · exact hxy.ne (hx.trans hy.symm)
      · subst hx; simp only [g, Function.update_self, Function.update_of_ne hy] at hEq
        have hy_Y : y.1 ∈ colorClass c₀ Y := (hs.fAcc_fiber_other hY y.1).mp ⟨Finset.mem_coe.mp y.2, hf₁_subY y hEq.symm⟩
        exact hp_miss_Y ⟨y.1, hy_Y, hxy⟩
      · subst hy; simp only [g, Function.update_self, Function.update_of_ne hx] at hEq
        have hx_Y : x.1 ∈ colorClass c₀ Y := (hs.fAcc_fiber_other hY x.1).mp ⟨Finset.mem_coe.mp x.2, hf₁_subY x hEq⟩
        exact hp_miss_Y ⟨x.1, hx_Y, hxy.symm⟩
      · simp only [g, Function.update_of_ne hx, Function.update_of_ne hy] at hEq
        exact hf₁_prop x y hxy hEq
    · intro z
      by_cases hz : z = pA
      · simp only [g, hz, Function.update_self]; exact hYacc
      · simp only [g, Function.update_of_ne hz]
        by_cases hchg : f₁ z = hs.fAcc z
        · rw [hchg]; exact hs.fAcc_mem_acc z
        · exact (Finset.mem_erase.mp (hS_sub (hf₁_moved z hchg).2.2)).2
    · intro z hgz
      have hzp : z ≠ pA := fun h => by simp only [g, h, Function.update_self] at hgz; exact hYneH hgz
      simp only [g, Function.update_of_ne hzp] at hgz
      have hzH : z.1 ∈ hs.Hcur := (hs.fAcc_fiber_H z.1).mp ⟨Finset.mem_coe.mp z.2, (hf₁_out H hH_not_S z).mp hgz⟩
      exact hu_miss_Her z.1 (Finset.mem_erase.mpr ⟨fun h => hzp (Subtype.ext h), hzH⟩)
    · have heq : Finset.univ.filter (fun z => g z = H) = (Finset.univ.filter (fun z => f₁ z = H)).erase pA := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hzp : z = pA
        · subst hzp; simp [g, hYneH]
        · simp [g, hzp]
      rw [heq]; have := Finset.card_erase_add_one hfp_in_H; omega
    · intro U hU
      have hUH : U ≠ H := (Finset.mem_erase.mp hU).1
      have hUacc : U ∈ accClasses G c₀ iS := (Finset.mem_erase.mp hU).2
      have hUL : U ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hUacc)
      by_cases hUY : U = Y
      · subst U
        have heq : Finset.univ.filter (fun z => g z = Y) = insert pA (Finset.univ.filter (fun z => f₁ z = Y)) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hzp : z = pA
          · subst hzp; simp [g]
          · simp [g, hzp]
        rw [heq, Finset.card_insert_of_notMem hfp_not_Y]; omega
      · have heq : Finset.univ.filter (fun z => g z = U) = Finset.univ.filter (fun z => f₁ z = U) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hzp : z = pA
          · subst hzp; simp [g, Ne.symm hUY, hf₁_p, Ne.symm hUH]
          · simp [g, hzp]
        rw [heq]
        by_cases hUS : U = iS
        · subst U
          have hYS_ne : Y ≠ iS := Ne.symm hUY
          rw [(hf₁_sizes hYS_ne).2.1, hs.fAcc_card_other hU, hnear.2.2.1]
        · by_cases hYS_eq : Y = iS
          · subst hYS_eq; rw [hf₁_eq rfl, hs.fAcc_card_other hU, hnear.2.2.2.2 U hUS hUL]
          · rw [(hf₁_sizes hYS_eq).2.2 U hUY hUS, hs.fAcc_card_other hU, hnear.2.2.2.2 U hUS hUL]
  cases he with
  | terminal d =>
    -- Case 1: `H` is terminal, so `Y ∈ acc₀.erase H` reaches `iS` in `acc₀.erase H`!
    exact hshift_out ((accClasses G c₀ iS).erase H) (Finset.Subset.refl _) hY
      (Finset.mem_erase.mpr ⟨d.hH_ne_S.symm, mem_accClasses_self G c₀ iS⟩)
      (d.hH_term.2.2 Y (Finset.mem_erase.mp hY).2 (Finset.mem_erase.mp hY).1) d.hH_ne_S
  | onlyExit d =>
    -- Case 2: split on whether `Y ∈ d.𝒰` or `Y ∈ outside`!
    by_cases hY𝒰 : Y ∈ d.𝒰
    · -- `Y ∈ d.𝒰`: use the tested path `Y → ... → U_last` inside `d.𝒰` and `w_last → H`!
      rcases hu_miss_wit Y hY𝒰 with ⟨U_last, hU_last, hreach_U, w_last, hw_mem, hw_miss_H0, hw_miss_v, hw_miss_u, hw_no_solo⟩
      have hw_miss_Hcur : ∀ z ∈ hs.Hcur, ¬ G.Adj w_last z :=
        hs.onlyExit_lastWitness_misses_Hcur hU_last hw_mem hw_miss_H0 hw_miss_v hw_no_solo
      have hU_er : U_last ∈ (accClasses G c₀ iS).erase H := d.h𝒰_sub hU_last
      have hU_ne_H : U_last ≠ H := (Finset.mem_erase.mp hU_er).1
      rcases (hs.fAcc_fiber_other hU_er w_last).mpr hw_mem with ⟨hwA, hfw⟩
      let wA : ↥(hs.Acur : Set V) := ⟨w_last, Finset.mem_coe.mpr hwA⟩
      let pA : ↥(hs.Acur : Set V) := ⟨p, Finset.mem_coe.mpr hp_in_A⟩
      have hwp_ne : wA ≠ pA := fun h => hU_ne_H (hfw.symm.trans (by
        have : hs.fAcc pA = H := by simp [fAcc, pA, hpH]
        rw [← h] at this; exact this))
      -- First shift inside `d.𝒰`: `Y → ... → U_last` (keeping `wA` in `U_last`, leaving outside & `H` untouched!).
      obtain ⟨f₁, hf₁_prop, hf₁_subY, hf₁_keep_U, hf₁_out, hf₁_moved, hf₁_eq, hf₁_sizes⟩ :=
        shift_in_subdomain hnear hs.fAcc (hs.fAcc_proper hnear.2.1)
          (Finset.Subset.trans d.h𝒰_sub (Finset.erase_subset _ _))
          (fun U hU x => hs.fAcc_fiber_other (d.h𝒰_sub hU) x) hY𝒰 hU_last hreach_U
      have hH_not_𝒰 : H ∉ d.𝒰 := fun h => (Finset.mem_erase.mp (d.h𝒰_sub h)).1 rfl
      have hf₁_w : f₁ wA = U_last := hf₁_keep_U wA hfw
      have hf₁_p : f₁ pA = H := (hf₁_out H hH_not_𝒰 pA).mpr (by simp [fAcc, pA, hpH])
      by_cases hHS : H = iS
      · -- Subcase `H = iS` (short helper, size `s - 1`):
        -- Put `wA` into `H` and `pA` into `Y`! Then `H` lost `pA` and gained `wA`, staying `s - 1` (so `+ u` gives `s`)!
        let g : ↥(hs.Acur : Set V) → Fin r := Function.update (Function.update f₁ wA H) pA Y
        have hYneS : Y ≠ iS := hHS ▸ hYneH
        have hUneS : U_last ≠ iS := hHS ▸ hU_ne_H
        have hUL_last : U_last ≠ iL := fun h =>
          (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ (Finset.mem_erase.mp hU_er).2)
        refine hfinish g ?_ ?_ ?_ ?_ ?_
        · intro x y hxy hEq
          by_cases hxp : x = pA <;> by_cases hyp : y = pA
          · exact hxy.ne (hxp.trans hyp.symm)
          · subst hxp; simp only [g, Function.update_self, Function.update_of_ne hyp] at hEq
            have hyw : y ≠ wA := fun h => by subst h; simp only [Function.update_self] at hEq; exact hYneH hEq
            simp only [Function.update_of_ne hyw] at hEq
            exact hp_miss_Y ⟨y.1, (hs.fAcc_fiber_other hY y.1).mp ⟨Finset.mem_coe.mp y.2, hf₁_subY y hEq.symm⟩, hxy⟩
          · subst hyp; simp only [g, Function.update_self, Function.update_of_ne hxp] at hEq
            have hxw : x ≠ wA := fun h => by subst h; simp only [Function.update_self] at hEq; exact hYneH hEq.symm
            simp only [Function.update_of_ne hxw] at hEq
            exact hp_miss_Y ⟨x.1, (hs.fAcc_fiber_other hY x.1).mp ⟨Finset.mem_coe.mp x.2, hf₁_subY x hEq⟩, hxy.symm⟩
          · simp only [g, Function.update_of_ne hxp, Function.update_of_ne hyp] at hEq
            by_cases hxw : x = wA <;> by_cases hyw : y = wA
            · exact hxy.ne (hxw.trans hyw.symm)
            · subst hxw; simp only [Function.update_self, Function.update_of_ne hyw] at hEq
              have hyH : y.1 ∈ hs.Hcur := (hs.fAcc_fiber_H y.1).mp ⟨Finset.mem_coe.mp y.2, (hf₁_out H hH_not_𝒰 y).mp hEq.symm⟩
              exact hw_miss_Hcur y.1 hyH hxy
            · subst hyw; simp only [Function.update_self, Function.update_of_ne hxw] at hEq
              have hxH : x.1 ∈ hs.Hcur := (hs.fAcc_fiber_H x.1).mp ⟨Finset.mem_coe.mp x.2, (hf₁_out H hH_not_𝒰 x).mp hEq⟩
              exact hw_miss_Hcur x.1 hxH hxy.symm
            · simp only [Function.update_of_ne hxw, Function.update_of_ne hyw] at hEq
              exact hf₁_prop x y hxy hEq
        · intro z
          by_cases hzp : z = pA
          · simp only [g, hzp, Function.update_self]; exact hYacc
          · simp only [g, Function.update_of_ne hzp]
            by_cases hzw : z = wA
            · simp only [hzw, Function.update_self]; exact hHacc
            · simp only [Function.update_of_ne hzw]
              by_cases hchg : f₁ z = hs.fAcc z
              · rw [hchg]; exact hs.fAcc_mem_acc z
              · exact (Finset.mem_erase.mp (d.h𝒰_sub (hf₁_moved z hchg).2.2)).2
        · intro z hgz
          have hzp : z ≠ pA := fun h => by simp only [g, h, Function.update_self] at hgz; exact hYneH hgz
          simp only [g, Function.update_of_ne hzp] at hgz
          by_cases hzw : z = wA
          · subst hzw; exact fun hadj => hw_miss_u hadj.symm
          · simp only [Function.update_of_ne hzw] at hgz
            have hzH : z.1 ∈ hs.Hcur := (hs.fAcc_fiber_H z.1).mp ⟨Finset.mem_coe.mp z.2, (hf₁_out H hH_not_𝒰 z).mp hgz⟩
            exact hu_miss_Her z.1 (Finset.mem_erase.mpr ⟨fun h => hzp (Subtype.ext h), hzH⟩)
        · -- `g`-fiber of `H` is `insert wA ((f₁-fiber of H).erase pA)`, same size `s - 1`!
          have heqH : Finset.univ.filter (fun z => g z = H) =
              insert wA ((Finset.univ.filter (fun z => f₁ z = H)).erase pA) := by
            ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
            by_cases hzp : z = pA
            · subst hzp; simp [g, hYneH, hwp_ne.symm]
            · by_cases hzw : z = wA
              · subst hzw; simp [g, hzp]
              · simp [g, hzp, hzw]
          have hw_not_fH : wA ∉ (Finset.univ.filter (fun z => f₁ z = H)).erase pA := by
            intro h; have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2; rw [hf₁_w] at h1; exact hU_ne_H h1
          have hp_in_fH : pA ∈ Finset.univ.filter (fun z => f₁ z = H) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₁_p⟩
          have hcard_fH : (Finset.univ.filter (fun z => f₁ z = H)).card + 1 = s := by
            have h1 : Finset.univ.filter (fun z => f₁ z = H) = Finset.univ.filter (fun z => hs.fAcc z = H) := by
              ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hf₁_out H hH_not_𝒰 z
            rw [h1, hs.fAcc_card_H, hHS]; exact hnear.2.2.1
          rw [heqH, Finset.card_insert_of_notMem hw_not_fH]
          have := Finset.card_erase_add_one hp_in_fH; omega
        · intro U hU
          have hUH : U ≠ H := (Finset.mem_erase.mp hU).1
          have hUacc : U ∈ accClasses G c₀ iS := (Finset.mem_erase.mp hU).2
          have hUL : U ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hUacc)
          have hUS : U ≠ iS := hHS ▸ hUH
          by_cases hUY : U = Y
          · subst U
            by_cases hYU : Y = U_last
            · subst hYU
              -- `Y = U_last`: `f₁ = hs.fAcc`, `wA` left `Y`, `pA` entered `Y`!
              have heqY : Finset.univ.filter (fun z => g z = Y) =
                  insert pA ((Finset.univ.filter (fun z => f₁ z = Y)).erase wA) := by
                ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
                by_cases hzp : z = pA
                · subst hzp; simp [g]
                · by_cases hzw : z = wA
                  · subst hzw; simp [g, hzp, hYneH.symm]
                  · simp [g, hzp, hzw]
              have hp_not : pA ∉ (Finset.univ.filter (fun z => f₁ z = Y)).erase wA := by
                intro h; have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2; rw [hf₁_p] at h1; exact hYneH h1.symm
              have hw_in : wA ∈ Finset.univ.filter (fun z => f₁ z = Y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₁_w⟩
              have hcard_Y : (Finset.univ.filter (fun z => f₁ z = Y)).card = s := by
                rw [hf₁_eq rfl, hs.fAcc_card_other hY, hnear.2.2.2.2 Y hYneS hYL]
              rw [heqY, Finset.card_insert_of_notMem hp_not]
              have := Finset.card_erase_add_one hw_in; omega
            · -- `Y ≠ U_last`: `f₁`-fiber of `Y` has size `s - 1`, `pA` enters `Y`!
              have heqY : Finset.univ.filter (fun z => g z = Y) = insert pA (Finset.univ.filter (fun z => f₁ z = Y)) := by
                ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                by_cases hzp : z = pA
                · subst hzp; simp [g]
                · by_cases hzw : z = wA
                  · subst hzw; simp [g, hzp, hYneH.symm, hf₁_w, Ne.symm hYU]
                  · simp [g, hzp, hzw]
              have hp_not : pA ∉ Finset.univ.filter (fun z => f₁ z = Y) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf₁_p]; exact hYneH.symm
              have hcard_Y : (Finset.univ.filter (fun z => f₁ z = Y)).card + 1 = s := by
                have h1 := (hf₁_sizes hYU).1
                rw [hs.fAcc_card_other hY, hnear.2.2.2.2 Y hYneS hYL] at h1; exact h1
              rw [heqY, Finset.card_insert_of_notMem hp_not]; omega
          · by_cases hUU : U = U_last
            · subst U
              -- `U = U_last ≠ Y`: `f₁`-fiber of `U_last` has size `s + 1`, `wA` leaves `U_last`!
              have hYU : Y ≠ U_last := Ne.symm hUY
              have heqU : Finset.univ.filter (fun z => g z = U_last) =
                  (Finset.univ.filter (fun z => f₁ z = U_last)).erase wA := by
                ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                by_cases hzp : z = pA
                · subst hzp; simp [g, hYU, hwp_ne.symm, hf₁_p, hU_ne_H.symm]
                · by_cases hzw : z = wA
                  · subst hzw; simp [g, hzp, hU_ne_H.symm]
                  · simp [g, hzp, hzw]
              have hw_in : wA ∈ Finset.univ.filter (fun z => f₁ z = U_last) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₁_w⟩
              have hcard_U : (Finset.univ.filter (fun z => f₁ z = U_last)).card = s + 1 := by
                rw [(hf₁_sizes hYU).2.1, hs.fAcc_card_other hU_er, hnear.2.2.2.2 U_last hUneS hUL_last]
              rw [heqU]; have := Finset.card_erase_add_one hw_in; omega
            · -- `U ∉ {H, Y, U_last}`: `g`-fiber = `f₁`-fiber = `s`!
              have heqU : Finset.univ.filter (fun z => g z = U) = Finset.univ.filter (fun z => f₁ z = U) := by
                ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hzp : z = pA
                · subst hzp; simp [g, Ne.symm hUY, hf₁_p, Ne.symm hUH]
                · by_cases hzw : z = wA
                  · subst hzw; simp [g, hzp, Ne.symm hUH, hf₁_w, Ne.symm hUU]
                  · simp [g, hzp, hzw]
              rw [heqU]
              by_cases hYU : Y = U_last
              · subst hYU; rw [hf₁_eq rfl, hs.fAcc_card_other hU, hnear.2.2.2.2 U hUS hUL]
              · rw [(hf₁_sizes hYU).2.2 U hUY hUU, hs.fAcc_card_other hU, hnear.2.2.2.2 U hUS hUL]
      · -- Subcase `H ≠ iS` (full helper, size `s`):
        -- Export `w_out` from `H` along `Z_out → ... → iS` in `outside`!
        let O_dom := (accClasses G c₀ iS) \ insert H d.𝒰
        rcases d.hfull_exit hHS with ⟨⟨w_out, hw_out_H0, Z_out, hZ_out_O, hw_out_miss⟩, hO_reach⟩
        have hZ_er : Z_out ∈ (accClasses G c₀ iS).erase H :=
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hZ_out_O).2 (by rw [h]; exact Finset.mem_insert_self _ _),
            (Finset.mem_sdiff.mp hZ_out_O).1⟩
        have hw_out_Hcur : w_out ∈ hs.Hcur := by
          refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hw_out_H0, fun hOut => ?_⟩))
          exact hw_out_miss (hs.hOut_immov w_out hOut Z_out hZ_er)
        have hS_in_O : iS ∈ O_dom := Finset.mem_sdiff.mpr ⟨mem_accClasses_self G c₀ iS,
          fun h => by rcases Finset.mem_insert.mp h with h1 | h2; exact hHS h1.symm; exact d.hS_not_mem h2⟩
        have hO_sub_er : O_dom ⊆ (accClasses G c₀ iS).erase H := fun Z hZ =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hZ).2 (by rw [h]; exact Finset.mem_insert_self _ _),
            (Finset.mem_sdiff.mp hZ).1⟩
        have hO_disj_𝒰 : Disjoint O_dom d.𝒰 :=
          Finset.disjoint_left.mpr (fun Z hZO hZ𝒰 => (Finset.mem_sdiff.mp hZO).2 (Finset.mem_insert.mpr (Or.inr hZ𝒰)))
        -- First check if `p = w_out`! If `p = w_out`, just export `p` to `Z_out` along `O_dom`!
        by_cases hpw : p = w_out
        · -- `p = w_out` misses `Z_out`!
            obtain ⟨f₂, hf₂_prop, hf₂_subZ, _, hf₂_out, hf₂_moved, hf₂_eq, hf₂_sizes⟩ :=
              shift_in_subdomain hnear hs.fAcc (hs.fAcc_proper hnear.2.1)
                (Finset.Subset.trans hO_sub_er (Finset.erase_subset _ _))
                (fun U hU x => hs.fAcc_fiber_other (hO_sub_er hU) x) hZ_out_O hS_in_O (hO_reach Z_out hZ_out_O)
            have hH_not_O : H ∉ O_dom := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
            have hf₂_p : f₂ pA = H := (hf₂_out H hH_not_O pA).mpr (by simp [fAcc, pA, hpH])
            let g : ↥(hs.Acur : Set V) → Fin r := Function.update f₂ pA Z_out
            have hZneH : Z_out ≠ H := (Finset.mem_erase.mp hZ_er).1
            have hZL : Z_out ≠ iL := fun h =>
              (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ (Finset.mem_erase.mp hZ_er).2)
            refine hfinish g ?_ ?_ ?_ ?_ ?_
            · intro x y hxy hEq
              by_cases hx : x = pA <;> by_cases hy : y = pA
              · exact hxy.ne (hx.trans hy.symm)
              · subst hx; simp only [g, Function.update_self, Function.update_of_ne hy] at hEq
                have h1 : G.Adj w_out y.1 := hpw ▸ hxy
                exact hw_out_miss ⟨y.1, (hs.fAcc_fiber_other hZ_er y.1).mp ⟨Finset.mem_coe.mp y.2, hf₂_subZ y hEq.symm⟩, h1⟩
              · subst hy; simp only [g, Function.update_self, Function.update_of_ne hx] at hEq
                have h1 : G.Adj w_out x.1 := hpw ▸ hxy.symm
                exact hw_out_miss ⟨x.1, (hs.fAcc_fiber_other hZ_er x.1).mp ⟨Finset.mem_coe.mp x.2, hf₂_subZ x hEq⟩, h1⟩
              · simp only [g, Function.update_of_ne hx, Function.update_of_ne hy] at hEq
                exact hf₂_prop x y hxy hEq
            · intro z
              by_cases hz : z = pA
              · simp only [g, hz, Function.update_self]; exact (Finset.mem_erase.mp hZ_er).2
              · simp only [g, Function.update_of_ne hz]
                by_cases hchg : f₂ z = hs.fAcc z
                · rw [hchg]; exact hs.fAcc_mem_acc z
                · exact (Finset.mem_erase.mp (hO_sub_er (hf₂_moved z hchg).2.2)).2
            · intro z hgz
              have hzp : z ≠ pA := fun h => by simp only [g, h, Function.update_self] at hgz; exact hZneH hgz
              simp only [g, Function.update_of_ne hzp] at hgz
              have hzH : z.1 ∈ hs.Hcur := (hs.fAcc_fiber_H z.1).mp ⟨Finset.mem_coe.mp z.2, (hf₂_out H hH_not_O z).mp hgz⟩
              exact hu_miss_Her z.1 (Finset.mem_erase.mpr ⟨fun h => hzp (Subtype.ext h), hzH⟩)
            · have heq : Finset.univ.filter (fun z => g z = H) = (Finset.univ.filter (fun z => f₂ z = H)).erase pA := by
                ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                by_cases hzp : z = pA
                · subst hzp; simp [g, hZneH]
                · simp [g, hzp]
              have hp_in : pA ∈ Finset.univ.filter (fun z => f₂ z = H) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₂_p⟩
              have hcard_H : (Finset.univ.filter (fun z => f₂ z = H)).card = s := by
                have h1 : Finset.univ.filter (fun z => f₂ z = H) = Finset.univ.filter (fun z => hs.fAcc z = H) := by
                  ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hf₂_out H hH_not_O z
                rw [h1, hs.fAcc_card_H, hnear.2.2.2.2 H hHS hHL]
              rw [heq]; have := Finset.card_erase_add_one hp_in; omega
            · intro U hU
              have hUH : U ≠ H := (Finset.mem_erase.mp hU).1
              have hUacc : U ∈ accClasses G c₀ iS := (Finset.mem_erase.mp hU).2
              have hUL : U ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hUacc)
              by_cases hUZ : U = Z_out
              · subst U
                have heq : Finset.univ.filter (fun z => g z = Z_out) = insert pA (Finset.univ.filter (fun z => f₂ z = Z_out)) := by
                  ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  by_cases hzp : z = pA
                  · subst hzp; simp [g]
                  · simp [g, hzp]
                have hp_not : pA ∉ Finset.univ.filter (fun z => f₂ z = Z_out) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf₂_p]; exact hZneH.symm
                have hcard_Z : (Finset.univ.filter (fun z => f₂ z = Z_out)).card + 1 = s := by
                  by_cases hZS : Z_out = iS
                  · subst Z_out; rw [hf₂_eq rfl, hs.fAcc_card_other hZ_er]; exact hnear.2.2.1
                  · have h1 := (hf₂_sizes hZS).1
                    rw [hs.fAcc_card_other hZ_er, hnear.2.2.2.2 Z_out hZS hZL] at h1; exact h1
                rw [heq, Finset.card_insert_of_notMem hp_not]; omega
              · have heq : Finset.univ.filter (fun z => g z = U) = Finset.univ.filter (fun z => f₂ z = U) := by
                  ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  by_cases hzp : z = pA
                  · subst hzp; simp [g, Ne.symm hUZ, hf₂_p, Ne.symm hUH]
                  · simp [g, hzp]
                rw [heq]
                by_cases hUS : U = iS
                · subst U
                  rw [(hf₂_sizes (Ne.symm hUZ)).2.1, hs.fAcc_card_other hU, hnear.2.2.1]
                · by_cases hZS : Z_out = iS
                  · subst Z_out; rw [hf₂_eq rfl, hs.fAcc_card_other hU, hnear.2.2.2.2 U hUS hUL]
                  · rw [(hf₂_sizes hZS).2.2 U hUZ hUS, hs.fAcc_card_other hU, hnear.2.2.2.2 U hUS hUL]
        · -- `p ≠ w_out`: shift BOTH `O_dom` (`Z_out → ... → iS`, moving `w_out` into `Z_out`) AND
          -- `d.𝒰` (`Y → ... → U_last`, moving `w_last` into `H` and `p` into `Y`)!
          -- Note `f₁` already shifted `d.𝒰` and left `O_dom ∪ {H}` completely untouched!
          have hf₁_agree_O : ∀ U ∈ O_dom, ∀ x : V, (∃ h : x ∈ hs.Acur, f₁ ⟨x, h⟩ = U) ↔ x ∈ colorClass c₀ U := by
            intro U hU x
            have hU_not_𝒰 : U ∉ d.𝒰 := Finset.disjoint_left.mp hO_disj_𝒰 hU
            have h1 := hs.fAcc_fiber_other (hO_sub_er hU) x
            rw [← h1]
            exact ⟨fun ⟨hx, hfx⟩ => ⟨hx, (hf₁_out U hU_not_𝒰 ⟨x, Finset.mem_coe.mpr hx⟩).mp hfx⟩,
              fun ⟨hx, hfx⟩ => ⟨hx, (hf₁_out U hU_not_𝒰 ⟨x, Finset.mem_coe.mpr hx⟩).mpr hfx⟩⟩
          obtain ⟨f₂, hf₂_prop, hf₂_subZ, _, hf₂_out, hf₂_moved, hf₂_eq, hf₂_sizes⟩ :=
            shift_in_subdomain hnear f₁ hf₁_prop
              (Finset.Subset.trans hO_sub_er (Finset.erase_subset _ _))
              hf₁_agree_O hZ_out_O hS_in_O (hO_reach Z_out hZ_out_O)
          have hH_not_O : H ∉ O_dom := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
          have hY_not_O : Y ∉ O_dom := Finset.disjoint_right.mp hO_disj_𝒰 hY𝒰
          have hU_not_O : U_last ∉ O_dom := Finset.disjoint_right.mp hO_disj_𝒰 hU_last
          have hw_out_A : w_out ∈ hs.Acur := Finset.mem_union.mpr (Or.inr hw_out_Hcur)
          let woA : ↥(hs.Acur : Set V) := ⟨w_out, Finset.mem_coe.mpr hw_out_A⟩
          have hf₂_p : f₂ pA = H := (hf₂_out H hH_not_O pA).mpr hf₁_p
          have hf₂_wo : f₂ woA = H := (hf₂_out H hH_not_O woA).mpr
            ((hf₁_out H hH_not_𝒰 woA).mpr (by simp [fAcc, woA, hw_out_Hcur]))
          have hf₂_w : f₂ wA = U_last := (hf₂_out U_last hU_not_O wA).mpr hf₁_w
          have hp_ne_wo : pA ≠ woA := fun h => hpw (congrArg Subtype.val h)
          have hw_ne_wo : wA ≠ woA := fun h => hU_ne_H (hf₂_w.symm.trans (h ▸ hf₂_wo))
          have hZneH : Z_out ≠ H := (Finset.mem_erase.mp hZ_er).1
          have hZneY : Z_out ≠ Y := fun h => hY_not_O (h ▸ hZ_out_O)
          have hZneU : Z_out ≠ U_last := fun h => hU_not_O (h ▸ hZ_out_O)
          have hYneS : Y ≠ iS := fun h => d.hS_not_mem (h ▸ hY𝒰)
          have hUneS : U_last ≠ iS := fun h => d.hS_not_mem (h ▸ hU_last)
          have hZL : Z_out ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ (Finset.mem_erase.mp hZ_er).2)
          have hUL_last : U_last ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ (Finset.mem_erase.mp hU_er).2)
          let g : ↥(hs.Acur : Set V) → Fin r :=
            Function.update (Function.update (Function.update f₂ woA Z_out) wA H) pA Y
          refine hfinish g ?_ ?_ ?_ ?_ ?_
          · intro x y hxy hEq
            have hcase : ∀ a b : ↥(hs.Acur : Set V), G.Adj a.1 b.1 → g a = g b → a = pA ∨ a = wA ∨ a = woA → False := by
              intro a b hab hEq' ha
              rcases ha with rfl | rfl | rfl
              · simp only [g, Function.update_self] at hEq'
                have hbp : b ≠ pA := fun h => hab.ne (congrArg Subtype.val h.symm)
                simp only [Function.update_of_ne hbp] at hEq'
                have hbw : b ≠ wA := fun h => by subst h; simp only [Function.update_self] at hEq'; exact hYneH hEq'
                simp only [Function.update_of_ne hbw] at hEq'
                have hbwo : b ≠ woA := fun h => by subst h; simp only [Function.update_self] at hEq'; exact hZneY hEq'.symm
                simp only [Function.update_of_ne hbwo] at hEq'
                have hb_Y : b.1 ∈ colorClass c₀ Y :=
                  (hs.fAcc_fiber_other hY b.1).mp ⟨Finset.mem_coe.mp b.2, hf₁_subY b ((hf₂_out Y hY_not_O b).mp hEq'.symm)⟩
                exact hp_miss_Y ⟨b.1, hb_Y, hab⟩
              · simp only [g, Function.update_of_ne hwp_ne, Function.update_self] at hEq'
                have hbp : b ≠ pA := fun h => by subst h; simp only [Function.update_self] at hEq'; exact hYneH hEq'.symm
                simp only [Function.update_of_ne hbp] at hEq'
                have hbw : b ≠ wA := fun h => hab.ne (congrArg Subtype.val h.symm)
                simp only [Function.update_of_ne hbw] at hEq'
                have hbwo : b ≠ woA := fun h => by subst h; simp only [Function.update_self] at hEq'; exact hZneH hEq'.symm
                simp only [Function.update_of_ne hbwo] at hEq'
                have hbH : b.1 ∈ hs.Hcur := (hs.fAcc_fiber_H b.1).mp ⟨Finset.mem_coe.mp b.2,
                  (hf₁_out H hH_not_𝒰 b).mp ((hf₂_out H hH_not_O b).mp hEq'.symm)⟩
                exact hw_miss_Hcur b.1 hbH hab
              · simp only [g, Function.update_of_ne hp_ne_wo.symm, Function.update_of_ne hw_ne_wo.symm, Function.update_self] at hEq'
                have hbp : b ≠ pA := fun h => by subst h; simp only [Function.update_self] at hEq'; exact hZneY hEq'
                simp only [Function.update_of_ne hbp] at hEq'
                have hbw : b ≠ wA := fun h => by subst h; simp only [Function.update_self] at hEq'; exact hZneH hEq'
                simp only [Function.update_of_ne hbw] at hEq'
                have hbwo : b ≠ woA := fun h => hab.ne (congrArg Subtype.val h.symm)
                simp only [Function.update_of_ne hbwo] at hEq'
                have hbZ : b.1 ∈ colorClass c₀ Z_out :=
                  (hf₁_agree_O Z_out hZ_out_O b.1).mp ⟨Finset.mem_coe.mp b.2, hf₂_subZ b hEq'.symm⟩
                exact hw_out_miss ⟨b.1, hbZ, hab⟩
            by_cases hx : x = pA ∨ x = wA ∨ x = woA
            · exact hcase x y hxy hEq hx
            · by_cases hy : y = pA ∨ y = wA ∨ y = woA
              · exact hcase y x hxy.symm hEq.symm hy
              · push Not at hx hy
                simp only [g, Function.update_of_ne hx.1, Function.update_of_ne hx.2.1, Function.update_of_ne hx.2.2,
                  Function.update_of_ne hy.1, Function.update_of_ne hy.2.1, Function.update_of_ne hy.2.2] at hEq
                exact hf₂_prop x y hxy hEq
          · intro z
            by_cases hzp : z = pA
            · simp only [g, hzp, Function.update_self]; exact hYacc
            · simp only [g, Function.update_of_ne hzp]
              by_cases hzw : z = wA
              · simp only [hzw, Function.update_self]; exact hHacc
              · simp only [Function.update_of_ne hzw]
                by_cases hzwo : z = woA
                · simp only [hzwo, Function.update_self]; exact (Finset.mem_erase.mp hZ_er).2
                · simp only [Function.update_of_ne hzwo]
                  by_cases hchg2 : f₂ z = f₁ z
                  · rw [hchg2]
                    by_cases hchg1 : f₁ z = hs.fAcc z
                    · rw [hchg1]; exact hs.fAcc_mem_acc z
                    · exact (Finset.mem_erase.mp (d.h𝒰_sub (hf₁_moved z hchg1).2.2)).2
                  · exact (Finset.mem_erase.mp (hO_sub_er (hf₂_moved z hchg2).2.2)).2
          · intro z hgz
            have hzp : z ≠ pA := fun h => by simp only [g, h, Function.update_self] at hgz; exact hYneH hgz
            simp only [g, Function.update_of_ne hzp] at hgz
            by_cases hzw : z = wA
            · subst hzw; exact fun hadj => hw_miss_u hadj.symm
            · simp only [Function.update_of_ne hzw] at hgz
              have hzwo : z ≠ woA := fun h => by simp only [h, Function.update_self] at hgz; exact hZneH hgz
              simp only [Function.update_of_ne hzwo] at hgz
              have hzH : z.1 ∈ hs.Hcur := (hs.fAcc_fiber_H z.1).mp ⟨Finset.mem_coe.mp z.2,
                (hf₁_out H hH_not_𝒰 z).mp ((hf₂_out H hH_not_O z).mp hgz)⟩
              exact hu_miss_Her z.1 (Finset.mem_erase.mpr ⟨fun h => hzp (Subtype.ext h), hzH⟩)
          · -- `g`-fiber of `H` = `insert wA (((f₂-fiber of H).erase pA).erase woA)` → size `s - 1`!
            have heqH : Finset.univ.filter (fun z => g z = H) =
                insert wA (((Finset.univ.filter (fun z => f₂ z = H)).erase pA).erase woA) := by
              ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
              by_cases hzp : z = pA
              · subst hzp; simp [g, hYneH, hwp_ne.symm]
              · by_cases hzw : z = wA
                · subst hzw; simp [g, hzp]
                · by_cases hzwo : z = woA
                  · subst hzwo; simp [g, hzp, hzw, hZneH]
                  · simp [g, hzp, hzw, hzwo]
            have hw_not : wA ∉ ((Finset.univ.filter (fun z => f₂ z = H)).erase pA).erase woA := by
              intro h; have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).2
              rw [hf₂_w] at h1; exact hU_ne_H h1
            have hp_in : pA ∈ Finset.univ.filter (fun z => f₂ z = H) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₂_p⟩
            have hwo_in : woA ∈ (Finset.univ.filter (fun z => f₂ z = H)).erase pA :=
              Finset.mem_erase.mpr ⟨hp_ne_wo.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₂_wo⟩⟩
            have hcard_f₂H : (Finset.univ.filter (fun z => f₂ z = H)).card = s := by
              have h1 : Finset.univ.filter (fun z => f₂ z = H) = Finset.univ.filter (fun z => hs.fAcc z = H) := by
                ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact (hf₂_out H hH_not_O z).trans (hf₁_out H hH_not_𝒰 z)
              rw [h1, hs.fAcc_card_H, hnear.2.2.2.2 H hHS hHL]
            rw [heqH, Finset.card_insert_of_notMem hw_not]
            have h1 := Finset.card_erase_add_one hwo_in
            have h2 := Finset.card_erase_add_one hp_in; omega
          · intro U hU
            have hUH : U ≠ H := (Finset.mem_erase.mp hU).1
            have hUacc : U ∈ accClasses G c₀ iS := (Finset.mem_erase.mp hU).2
            have hUL : U ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hUacc)
            -- Helper: `f₂`-fiber size of any `U ∈ acc₀.erase H`
            have hcard_f₂_out𝒰 : ∀ K ∈ (accClasses G c₀ iS).erase H, K ∉ O_dom →
                (Finset.univ.filter (fun z => f₂ z = K)).card = (Finset.univ.filter (fun z => f₁ z = K)).card := by
              intro K _ hKnO; congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hf₂_out K hKnO z
            have hcard_f₁_O : ∀ K ∈ O_dom,
                (Finset.univ.filter (fun z => f₁ z = K)).card = (colorClass c₀ K).card := by
              intro K hKO
              have hKn𝒰 : K ∉ d.𝒰 := Finset.disjoint_left.mp hO_disj_𝒰 hKO
              rw [← hs.fAcc_card_other (hO_sub_er hKO)]
              congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hf₁_out K hKn𝒰 z
            by_cases hUZ : U = Z_out
            · subst U
              have heqZ : Finset.univ.filter (fun z => g z = Z_out) =
                  insert woA (Finset.univ.filter (fun z => f₂ z = Z_out)) := by
                ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                by_cases hzp : z = pA
                · subst hzp; simp [g, hZneY.symm, hp_ne_wo, hf₂_p, hZneH.symm]
                · by_cases hzw : z = wA
                  · subst hzw; simp [g, hzp, hZneH.symm, hw_ne_wo, hf₂_w, hZneU.symm]
                  · by_cases hzwo : z = woA
                    · subst hzwo; simp [g, hzp, hzw]
                    · simp [g, hzp, hzw, hzwo]
              have hwo_not : woA ∉ Finset.univ.filter (fun z => f₂ z = Z_out) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf₂_wo]; exact hZneH.symm
              have hcard_Z : (Finset.univ.filter (fun z => f₂ z = Z_out)).card + 1 = s := by
                by_cases hZS : Z_out = iS
                · subst Z_out; rw [hf₂_eq rfl, hcard_f₁_O iS hS_in_O]; exact hnear.2.2.1
                · have h1 := (hf₂_sizes hZS).1
                  rw [hcard_f₁_O Z_out hZ_out_O, hnear.2.2.2.2 Z_out hZS hZL] at h1; exact h1
              rw [heqZ, Finset.card_insert_of_notMem hwo_not]; omega
            · by_cases hUY : U = Y
              · subst U
                by_cases hYU : Y = U_last
                · subst hYU
                  have heqY : Finset.univ.filter (fun z => g z = Y) =
                      insert pA ((Finset.univ.filter (fun z => f₂ z = Y)).erase wA) := by
                    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
                    by_cases hzp : z = pA
                    · subst hzp; simp [g]
                    · by_cases hzw : z = wA
                      · subst hzw; simp [g, hzp, hYneH.symm]
                      · by_cases hzwo : z = woA
                        · subst hzwo; simp [g, hzp, hzw, hZneY, hf₂_wo, hYneH.symm]
                        · simp [g, hzp, hzw, hzwo]
                  have hp_not : pA ∉ (Finset.univ.filter (fun z => f₂ z = Y)).erase wA := by
                    intro h; have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2; rw [hf₂_p] at h1; exact hYneH h1.symm
                  have hw_in : wA ∈ Finset.univ.filter (fun z => f₂ z = Y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₂_w⟩
                  have hcard_Y : (Finset.univ.filter (fun z => f₂ z = Y)).card = s := by
                    rw [hcard_f₂_out𝒰 Y hY hY_not_O, hf₁_eq rfl, hs.fAcc_card_other hY, hnear.2.2.2.2 Y hYneS hYL]
                  rw [heqY, Finset.card_insert_of_notMem hp_not]; have := Finset.card_erase_add_one hw_in; omega
                · have heqY : Finset.univ.filter (fun z => g z = Y) =
                      insert pA (Finset.univ.filter (fun z => f₂ z = Y)) := by
                    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                    by_cases hzp : z = pA
                    · subst hzp; simp [g]
                    · by_cases hzw : z = wA
                      · subst hzw; simp [g, hzp, hYneH.symm, hf₂_w, Ne.symm hYU]
                      · by_cases hzwo : z = woA
                        · subst hzwo; simp [g, hzp, hzw, hZneY, hf₂_wo, hYneH.symm]
                        · simp [g, hzp, hzw, hzwo]
                  have hp_not : pA ∉ Finset.univ.filter (fun z => f₂ z = Y) := by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf₂_p]; exact hYneH.symm
                  have hcard_Y : (Finset.univ.filter (fun z => f₂ z = Y)).card + 1 = s := by
                    rw [hcard_f₂_out𝒰 Y hY hY_not_O]
                    have h1 := (hf₁_sizes hYU).1
                    rw [hs.fAcc_card_other hY, hnear.2.2.2.2 Y hYneS hYL] at h1; exact h1
                  rw [heqY, Finset.card_insert_of_notMem hp_not]; omega
              · by_cases hUU : U = U_last
                · subst U
                  have hYU : Y ≠ U_last := Ne.symm hUY
                  have heqU : Finset.univ.filter (fun z => g z = U_last) =
                      (Finset.univ.filter (fun z => f₂ z = U_last)).erase wA := by
                    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                    by_cases hzp : z = pA
                    · subst hzp; simp [g, hYU, hwp_ne.symm, hf₂_p, hU_ne_H.symm]
                    · by_cases hzw : z = wA
                      · subst hzw; simp [g, hzp, hU_ne_H.symm]
                      · by_cases hzwo : z = woA
                        · subst hzwo; simp [g, hzp, hzw, hZneU, hf₂_wo, hU_ne_H.symm]
                        · simp [g, hzp, hzw, hzwo]
                  have hw_in : wA ∈ Finset.univ.filter (fun z => f₂ z = U_last) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₂_w⟩
                  have hcard_U : (Finset.univ.filter (fun z => f₂ z = U_last)).card = s + 1 := by
                    rw [hcard_f₂_out𝒰 U_last hU_er hU_not_O, (hf₁_sizes hYU).2.1,
                      hs.fAcc_card_other hU_er, hnear.2.2.2.2 U_last hUneS hUL_last]
                  rw [heqU]; have := Finset.card_erase_add_one hw_in; omega
                · have heqU : Finset.univ.filter (fun z => g z = U) = Finset.univ.filter (fun z => f₂ z = U) := by
                    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    by_cases hzp : z = pA
                    · subst hzp; simp [g, Ne.symm hUY, hf₂_p, Ne.symm hUH]
                    · by_cases hzw : z = wA
                      · subst hzw; simp [g, hzp, Ne.symm hUH, hf₂_w, Ne.symm hUU]
                      · by_cases hzwo : z = woA
                        · subst hzwo; simp [g, hzp, hzw, Ne.symm hUZ, hf₂_wo, Ne.symm hUH]
                        · simp [g, hzp, hzw, hzwo]
                  rw [heqU]
                  by_cases hUO : U ∈ O_dom
                  · by_cases hUS : U = iS
                    · subst U
                      rw [(hf₂_sizes (Ne.symm hUZ)).2.1, hcard_f₁_O iS hS_in_O, hnear.2.2.1]
                    · by_cases hZS : Z_out = iS
                      · subst Z_out; rw [hf₂_eq rfl, hcard_f₁_O U hUO, hnear.2.2.2.2 U hUS hUL]
                      · rw [(hf₂_sizes hZS).2.2 U hUZ hUS, hcard_f₁_O U hUO, hnear.2.2.2.2 U hUS hUL]
                  · rw [hcard_f₂_out𝒰 U hU hUO]
                    have hUS : U ≠ iS := fun h => hUO (h ▸ hS_in_O)
                    by_cases hYU : Y = U_last
                    · subst hYU; rw [hf₁_eq rfl, hs.fAcc_card_other hU, hnear.2.2.2.2 U hUS hUL]
                    · rw [(hf₁_sizes hYU).2.2 U hUY hUU, hs.fAcc_card_other hU, hnear.2.2.2.2 U hUS hUL]
    · -- `Y ∉ d.𝒰`: since `Y ∈ acc₀.erase H`, `H` CANNOT be `iS` (else `d.𝒰 = acc₀.erase iS`),
      -- so `Y ∈ outside` and `hO_reach` shifts `Y → ... → iS` inside `outside`!
      have hHneS : H ≠ iS := fun h => hY𝒰 (by rw [d.hshort_full h]; exact h ▸ hY)
      let O_dom := (accClasses G c₀ iS) \ insert H d.𝒰
      have hYO : Y ∈ O_dom := Finset.mem_sdiff.mpr ⟨hYacc, fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2; exact hYneH h1; exact hY𝒰 h2⟩
      have hS_in_O : iS ∈ O_dom := Finset.mem_sdiff.mpr ⟨mem_accClasses_self G c₀ iS,
        fun h => by rcases Finset.mem_insert.mp h with h1 | h2; exact hHneS h1.symm; exact d.hS_not_mem h2⟩
      have hO_sub_er : O_dom ⊆ (accClasses G c₀ iS).erase H := fun Z hZ =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hZ).2 (by rw [h]; exact Finset.mem_insert_self _ _),
          (Finset.mem_sdiff.mp hZ).1⟩
      exact hshift_out O_dom hO_sub_er hYO hS_in_O ((d.hfull_exit hHneS).2 Y hYO) hHneS

/-- Immediate corollary of `export_from_H`: any deletable solo `u` at `p ∈ Hcur` forces `p` to be
IMMOVABLE (meets every other accessible class `Y ∈ acc₀.erase H`)! -/
lemma solo_immovable_at_H (hs : HelperState G c₀ iS X H v he)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    {p u : V} (hpH : p ∈ hs.Hcur) (huD : u ∈ hs.Dcur)
    (hu_solo : N_in G hs.Hcur u = {p})
    (hu_del : EquitablyColorableFin (G.induce (hs.Dcur.erase u : Set V)) (inaccCount G c₀ iS))
    (hu_miss_wit : he.MissesTestedWitnesses u) :
    ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) p := by
  intro Y hY
  by_contra hmiss
  exact hfail (hs.export_from_H hnear hfail hpH huD hu_solo hu_del hu_miss_wit hY hmiss)

/-- 3-line degree bound at a helper recipient `p`: if `p` is immovable and its solo `u` satisfies
`accCount + 1 ≤ G.degree u` (which holds BOTH for root `v` doubling at `X` AND for every regular
later arrival `u_i`!), then `degIn G hs.Dcur p ≤ 2 * b`! -/
lemma solo_degIn_Dcur_le_two_mul_b (hs : HelperState G c₀ iS X H v he)
    (hore : HasOreDegreeLe G (2 * r))
    {p u : V} (_hpH : p ∈ hs.Hcur) (hu_adj : G.Adj u p)
    (hu_deg : accCount G c₀ iS + 1 ≤ G.degree u)
    (hp_immov : ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) p) :
    degIn G hs.Dcur p ≤ 2 * inaccCount G c₀ iS := by
  have hHacc := he.hH_acc
  have hdeg_other : accCount G c₀ iS - 1 ≤ degIn G (otherAcc G c₀ iS H) p := by
    have hdisj : Set.PairwiseDisjoint (((accClasses G c₀ iS).erase H) : Set (Fin r))
        (fun Y => N_in G (colorClass c₀ Y) p) := by
      intro Y₁ _ Y₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w h1 h2
      exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans
        (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    have hsub : ((accClasses G c₀ iS).erase H).biUnion (fun Y => N_in G (colorClass c₀ Y) p) ⊆
        N_in G (otherAcc G c₀ iS H) p := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨Y, hY, hwY⟩
      exact mem_N_in.mpr ⟨(mem_N_in.mp hwY).1,
        mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (mem_N_in.mp hwY).2).2.symm ▸ hY)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hc
    have hge : ((accClasses G c₀ iS).erase H).card ≤
        ∑ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) p).card := by
      calc ((accClasses G c₀ iS).erase H).card = ∑ _Y ∈ (accClasses G c₀ iS).erase H, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
            rcases hp_immov Y hY with ⟨w, hwY, hwp⟩
            exact Finset.card_pos.mpr ⟨w, mem_N_in.mpr ⟨hwp, hwY⟩⟩)
    have her : ((accClasses G c₀ iS).erase H).card = accCount G c₀ iS - 1 := by
      rw [Finset.card_erase_of_mem hHacc]; rfl
    unfold degIn; omega
  have hdisj_OD : Disjoint (otherAcc G c₀ iS H) hs.Dcur :=
    Finset.disjoint_of_subset_left (Finset.subset_union_left)
      (by rw [← Acur, hs.Acur_eq_compl_Dcur]; exact Finset.sdiff_disjoint)
  have hsum_deg : degIn G (otherAcc G c₀ iS H) p + degIn G hs.Dcur p ≤ G.degree p := by
    have h1 : Disjoint (N_in G (otherAcc G c₀ iS H) p) (N_in G hs.Dcur p) :=
      Finset.disjoint_left.mpr (fun w h1 h2 =>
        Finset.disjoint_left.mp hdisj_OD (mem_N_in.mp h1).2 (mem_N_in.mp h2).2)
    have h2 : N_in G (otherAcc G c₀ iS H) p ∪ N_in G hs.Dcur p ⊆ G.neighborFinset p := by
      intro w hw; rcases Finset.mem_union.mp hw with h | h <;>
        exact (G.mem_neighborFinset p w).mpr (mem_N_in.mp h).1
    have hc := Finset.card_le_card h2
    rw [Finset.card_union_of_disjoint h1, SimpleGraph.card_neighborFinset_eq_degree] at hc
    exact hc
  have hor := hore u p hu_adj
  have hr := accCount_add_inaccCount G c₀ iS
  have ha_pos := accCount_pos G c₀ iS
  omega

/-- Unified Capability 2 (`insert_pair_into_H`): if `p ∈ Hcur` is immovable, `u, w ∈ Dcur` are two
distinct nonadjacent solos at `p` in `Hcur`, and `(Dcur \ {u, w}) ∪ {p}` balances into `b` equal
classes, then `G` admits an equal `r`-coloring! -/
theorem insert_pair_into_H (hs : HelperState G c₀ iS X H v he)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    {p u w : V} (hpH : p ∈ hs.Hcur) (huD : u ∈ hs.Dcur) (hwD : w ∈ hs.Dcur)
    (huw_ne : u ≠ w) (huw_nadj : ¬ G.Adj u w)
    (hu_solo : N_in G hs.Hcur u = {p}) (hw_solo : N_in G hs.Hcur w = {p})
    (hp_immov : ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) p)
    (hbal_star : EquitablyColorableFin
      (G.induce ((insert p ((hs.Dcur.erase u).erase w) : Finset V) : Set V)) (inaccCount G c₀ iS)) :
    EquitablyColorableFin G r := by
  have hHacc := he.hH_acc
  have hHL : H ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hHacc)
  let Dstar : Finset V := insert p ((hs.Dcur.erase u).erase w)
  have hp_not_D : p ∉ hs.Dcur := by
    have h1 := hs.Acur_eq_compl_Dcur
    have hpA : p ∈ hs.Acur := Finset.mem_union.mpr (Or.inr hpH)
    rw [h1] at hpA; exact (Finset.mem_sdiff.mp hpA).2
  have hcard_Dstar : Dstar.card = inaccCount G c₀ iS * s := by
    have hw_er : w ∈ hs.Dcur.erase u := Finset.mem_erase.mpr ⟨huw_ne.symm, hwD⟩
    have hp_not_er : p ∉ (hs.Dcur.erase u).erase w := fun h => hp_not_D (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    have h1 : Dstar.card = ((hs.Dcur.erase u).erase w).card + 1 := Finset.card_insert_of_notMem hp_not_er
    have h2 := Finset.card_erase_add_one hw_er
    have h3 := Finset.card_erase_add_one huD
    have h4 := hs.card_Dcur
    have h5 := (card_Aset_and_Bset hnear hfail).2
    omega
  have hcompl : Finset.univ \ Dstar = insert u (insert w (hs.Acur.erase p)) := by
    rw [hs.Acur_eq_compl_Dcur]
    ext z; simp only [Dstar, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    by_cases hzp : z = p
    · subst z
      have hpu : p ≠ u := fun h => hp_not_D (h ▸ huD)
      have hpw : p ≠ w := fun h => hp_not_D (h ▸ hwD)
      simp [hpu, hpw]
    · by_cases hzu : z = u
      · subst z; simp [hzp]
      · by_cases hzw : z = w
        · subst z; simp [hzp, hzu]
        · simp [hzp, hzu, hzw]
  have hu_not_A : u ∉ hs.Acur := by rw [hs.Acur_eq_compl_Dcur]; simp [huD]
  have hw_not_A : w ∉ hs.Acur := by rw [hs.Acur_eq_compl_Dcur]; simp [hwD]
  have hp_in_A : p ∈ hs.Acur := Finset.mem_union.mpr (Or.inr hpH)
  have hu_miss_Her : ∀ z ∈ hs.Hcur.erase p, ¬ G.Adj u z := fun z hz hadj => by
    have h1 : z ∈ N_in G hs.Hcur u := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hz).2⟩
    rw [hu_solo] at h1; exact (Finset.mem_erase.mp hz).1 (Finset.mem_singleton.mp h1)
  have hw_miss_Her : ∀ z ∈ hs.Hcur.erase p, ¬ G.Adj w z := fun z hz hadj => by
    have h1 : z ∈ N_in G hs.Hcur w := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hz).2⟩
    rw [hw_solo] at h1; exact (Finset.mem_erase.mp hz).1 (Finset.mem_singleton.mp h1)
  -- Helper: given a proper coloring `g` of `hs.Acur.erase p` with `H` of size `s - 2` and all other
  -- accessible classes of size `s`, where every `g`-member of `H` is in `hs.Hcur.erase p`,
  -- insert `{u, w}` into `H` and combine with `hbal_star`!
  have hfinish : ∀ g : ↥(hs.Acur.erase p : Set V) → Fin r,
      IsProper (G.induce (hs.Acur.erase p : Set V)) g →
      (∀ z, g z ∈ accClasses G c₀ iS) →
      (∀ z : ↥(hs.Acur.erase p : Set V), g z = H → z.1 ∈ hs.Hcur.erase p) →
      (Finset.univ.filter (fun z => g z = H)).card + 2 = s →
      (∀ U ∈ (accClasses G c₀ iS).erase H, (Finset.univ.filter (fun z => g z = U)).card = s) →
      EquitablyColorableFin G r := by
    intro g hg_prop hg_mem hg_Hsub hg_cardH hg_cardO
    let fA : ↥(Finset.univ \ Dstar : Finset V) → Fin r := fun z =>
      if hzu : z.1 = u then H
      else if hzw : z.1 = w then H
      else g ⟨z.1, Finset.mem_coe.mpr (((Finset.mem_insert.mp (by
        let v₀ : V := z.1; have hz2 : v₀ ∈ Finset.univ \ Dstar := Finset.mem_coe.mp z.2
        rwa [hcompl] at hz2)).resolve_left hzu |> Finset.mem_insert.mp).resolve_left hzw)⟩
    refine equal_coloring_of_split hcard_Dstar hbal_star fA ?_ ?_ ?_
    · intro x y hxy hEq
      by_cases hxu : x.1 = u
      · by_cases hyu : y.1 = u
        · exact hxy.ne (Subtype.ext (hxu.trans hyu.symm))
        · by_cases hyw : y.1 = w
          · change G.Adj x.1 y.1 at hxy; rw [hxu, hyw] at hxy; exact huw_nadj hxy
          · simp only [fA, hxu, hyu, hyw, ↓reduceDIte] at hEq
            change G.Adj x.1 y.1 at hxy; rw [hxu] at hxy
            exact hu_miss_Her y.1 (hg_Hsub ⟨y.1, _⟩ hEq.symm) hxy
      · by_cases hxw : x.1 = w
        · by_cases hyu : y.1 = u
          · change G.Adj x.1 y.1 at hxy; rw [hxw, hyu] at hxy; exact huw_nadj hxy.symm
          · by_cases hyw : y.1 = w
            · exact hxy.ne (Subtype.ext (hxw.trans hyw.symm))
            · simp only [fA, hxw, huw_ne.symm, hyu, hyw, ↓reduceDIte] at hEq
              change G.Adj x.1 y.1 at hxy; rw [hxw] at hxy
              exact hw_miss_Her y.1 (hg_Hsub ⟨y.1, _⟩ hEq.symm) hxy
        · by_cases hyu : y.1 = u
          · simp only [fA, hxu, hxw, hyu, ↓reduceDIte] at hEq
            change G.Adj x.1 y.1 at hxy; rw [hyu] at hxy
            exact hu_miss_Her x.1 (hg_Hsub ⟨x.1, _⟩ hEq) hxy.symm
          · by_cases hyw : y.1 = w
            · simp only [fA, hxu, hxw, hyw, huw_ne.symm, ↓reduceDIte] at hEq
              change G.Adj x.1 y.1 at hxy; rw [hyw] at hxy
              exact hw_miss_Her x.1 (hg_Hsub ⟨x.1, _⟩ hEq) hxy.symm
            · simp only [fA, hxu, hxw, hyu, hyw, ↓reduceDIte] at hEq
              exact hg_prop ⟨x.1, _⟩ ⟨y.1, _⟩ hxy hEq
    · intro z
      by_cases hzu : z.1 = u
      · simp only [fA, hzu, ↓reduceDIte]; exact hHacc
      · by_cases hzw : z.1 = w
        · simp only [fA, hzw, huw_ne.symm, ↓reduceDIte]; exact hHacc
        · simp only [fA, hzu, hzw, ↓reduceDIte]; exact hg_mem ⟨z.1, _⟩
    · intro U hU
      by_cases hUH : U = H
      · subst U
        let u' : ↥(Finset.univ \ Dstar : Finset V) := ⟨u, Finset.mem_coe.mpr (by rw [hcompl]; exact Finset.mem_insert_self _ _)⟩
        let w' : ↥(Finset.univ \ Dstar : Finset V) := ⟨w, Finset.mem_coe.mpr (by rw [hcompl]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _)))⟩
        have hu'_mem : u' ∈ Finset.univ.filter (fun z => fA z = H) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fA, u']⟩
        have hw'_mem : w' ∈ (Finset.univ.filter (fun z => fA z = H)).erase u' :=
          Finset.mem_erase.mpr ⟨fun h => huw_ne (congrArg Subtype.val h).symm,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fA, w', huw_ne.symm]⟩⟩
        have hbij : (((Finset.univ.filter (fun z => fA z = H)).erase u').erase w').card =
            (Finset.univ.filter (fun z : ↥(hs.Acur.erase p : Set V) => g z = H)).card := by
          refine Finset.card_bij
            (fun z hz => ⟨z.1, ((Finset.mem_insert.mp (hcompl ▸ Finset.mem_coe.mp z.2)).resolve_left
              (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 (Subtype.ext h)) |>
              Finset.mem_insert.mp).resolve_left (fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h))⟩)
            (fun z hz => by
              have hne1 : z.1 ≠ u := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 (Subtype.ext h)
              have hne2 : z.1 ≠ w := fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h)
              have hfz := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2
              simp only [fA, hne1, hne2, ↓reduceDIte] at hfz
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩)
            (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun z hz => by
              have hne1 : z.1 ≠ u := fun h => hu_not_A (h ▸ (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2)
              have hne2 : z.1 ≠ w := fun h => hw_not_A (h ▸ (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2)
              refine ⟨⟨z.1, Finset.mem_coe.mpr (by rw [hcompl]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_coe.mp z.2)))))⟩,
                Finset.mem_erase.mpr ⟨fun h => hne2 (congrArg Subtype.val h),
                  Finset.mem_erase.mpr ⟨fun h => hne1 (congrArg Subtype.val h),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [fA, hne1, hne2, ↓reduceDIte]; exact (Finset.mem_filter.mp hz).2⟩⟩⟩,
                Subtype.ext rfl⟩)
        have h1 := Finset.card_erase_add_one hw'_mem
        have h2 := Finset.card_erase_add_one hu'_mem; omega
      · rw [← hg_cardO U (Finset.mem_erase.mpr ⟨hUH, hU⟩)]
        refine Finset.card_bij
          (fun z hz => ⟨z.1, Finset.mem_coe.mpr (((Finset.mem_insert.mp (by
              let v₀ : V := z.1
              have hz2 : v₀ ∈ Finset.univ \ Dstar := Finset.mem_coe.mp z.2; rwa [hcompl] at hz2)).resolve_left
            (fun h => by have hfz := (Finset.mem_filter.mp hz).2; simp only [fA, h, ↓reduceDIte] at hfz; exact hUH hfz.symm) |>
            Finset.mem_insert.mp).resolve_left
            (fun h => by
              have hfz := (Finset.mem_filter.mp hz).2; simp only [fA, h, huw_ne.symm, ↓reduceDIte] at hfz; exact hUH hfz.symm))⟩)
          (fun z hz => by
            have hne1 : z.1 ≠ u := fun h => by have hfz := (Finset.mem_filter.mp hz).2; simp only [fA, h, ↓reduceDIte] at hfz; exact hUH hfz.symm
            have hne2 : z.1 ≠ w := fun h => by have hfz := (Finset.mem_filter.mp hz).2; simp only [fA, h, huw_ne.symm, ↓reduceDIte] at hfz; exact hUH hfz.symm
            have hfz := (Finset.mem_filter.mp hz).2; simp only [fA, hne1, hne2, ↓reduceDIte] at hfz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun z hz => by
            have hne1 : z.1 ≠ u := fun h => hu_not_A (h ▸ (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2)
            have hne2 : z.1 ≠ w := fun h => hw_not_A (h ▸ (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2)
            refine ⟨⟨z.1, Finset.mem_coe.mpr (by rw [hcompl]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_coe.mp z.2)))))⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [fA, hne1, hne2, ↓reduceDIte]; exact (Finset.mem_filter.mp hz).2⟩,
              Subtype.ext rfl⟩)
  -- Now construct `g` on `hs.Acur.erase p`:
  by_cases hHS : H = iS
  · -- `H = iS` (short helper of size `s - 1`): simply restrict `hs.fAcc` to `hs.Acur.erase p`!
    let g : ↥(hs.Acur.erase p : Set V) → Fin r := fun z => hs.fAcc ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2⟩
    refine hfinish g (fun x y hxy => hs.fAcc_proper hnear.2.1 _ _ hxy) (fun z => hs.fAcc_mem_acc _)
      (fun z hgz => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).1,
        (hs.fAcc_fiber_H z.1).mp ⟨(Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2, hgz⟩⟩) ?_ ?_
    · have hpA_mem : (⟨p, Finset.mem_coe.mpr hp_in_A⟩ : ↥(hs.Acur : Set V)) ∈ Finset.univ.filter (fun z => hs.fAcc z = H) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fAcc, hpH]⟩
      have hbij : (Finset.univ.filter (fun z : ↥(hs.Acur.erase p : Set V) => g z = H)).card =
          ((Finset.univ.filter (fun z : ↥(hs.Acur : Set V) => hs.fAcc z = H)).erase ⟨p, Finset.mem_coe.mpr hp_in_A⟩).card := by
        refine Finset.card_bij
          (fun z _ => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2⟩)
          (fun z hz => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).1 (congrArg Subtype.val h),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun z hz => ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h),
            Finset.mem_coe.mp z.2⟩)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2⟩,
            Subtype.ext rfl⟩)
      rw [hbij]
      have h1 := Finset.card_erase_add_one hpA_mem
      have h2 : (Finset.univ.filter (fun z : ↥(hs.Acur : Set V) => hs.fAcc z = H)).card = (colorClass c₀ iS).card := hHS ▸ hs.fAcc_card_H
      have h3 := hnear.2.2.1; omega
    · intro U hU
      have hUH : U ≠ H := (Finset.mem_erase.mp hU).1
      have hUL : U ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ (Finset.mem_erase.mp hU).2)
      rw [← hnear.2.2.2.2 U (hHS ▸ hUH) hUL, ← hs.fAcc_card_other hU]
      refine Finset.card_bij
        (fun z _ => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2⟩)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun z hz => ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => by
          have h1 := (Finset.mem_filter.mp hz).2; subst h; simp only [fAcc, hpH, ↓reduceIte] at h1; exact hUH h1.symm,
          Finset.mem_coe.mp z.2⟩)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, Subtype.ext rfl⟩)
  · -- `H ≠ iS`: BOTH `TerminalHelper` and `OnlyExitHelper` give an outgoing witness `w_out ∈ Hcur.erase p`
    -- moving to some `Z_out ∈ S_out ⊆ acc₀.erase H` that reaches `iS` in `S_out`!
    have hex_out : ∃ (S_out : Finset (Fin r)) (w_out : V) (Z_out : Fin r),
        S_out ⊆ (accClasses G c₀ iS).erase H ∧ Z_out ∈ S_out ∧ iS ∈ S_out ∧
        ReachesIn G c₀ S_out Z_out iS ∧
        w_out ∈ hs.Hcur.erase p ∧ ¬ Meets G (colorClass c₀ Z_out) w_out := by
      cases he with
      | terminal d =>
        -- Since `H ∈ accClasses G c₀ iS` and `H ≠ iS`, `H` has a simple path to `iS` in `accClasses`!
        obtain ⟨q, _, _, hq_head, hq_last, hq_ch⟩ :=
          exists_simple_path_of_reachesIn ((mem_accClasses_iff G c₀ iS H).mp hHacc)
        cases q with
        | nil => simp at hq_head
        | cons a t =>
          cases t with
          | nil =>
            simp only [List.head?_cons, Option.some.injEq] at hq_head
            simp only [List.getLast?_singleton, Option.some.injEq] at hq_last
            exact False.elim (hHS (hq_head.symm.trans hq_last))
          | cons Z_out rest =>
            simp only [List.head?_cons, Option.some.injEq] at hq_head
            subst a
            rw [List.isChain_cons_cons] at hq_ch
            rcases hq_ch.1 with ⟨w_out, hHZ_ne, hcw_out, hw_miss⟩
            have hZ_acc : Z_out ∈ accClasses G c₀ iS := by
              have hlast_t : (Z_out :: rest).getLast? = some iS := by simpa [List.getLast?_cons_cons] using hq_last
              exact (mem_accClasses_iff G c₀ iS Z_out).mpr
                (reachesIn_of_chain (fun _ _ => Finset.mem_univ _) rfl hlast_t hq_ch.2)
            have hZ_er : Z_out ∈ (accClasses G c₀ iS).erase H :=
              Finset.mem_erase.mpr ⟨Ne.symm hHZ_ne, hZ_acc⟩
            have hw_out_H0 : w_out ∈ colorClass c₀ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw_out⟩
            have hw_out_Hcur : w_out ∈ hs.Hcur :=
              Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hw_out_H0, fun hOut =>
                (not_meets_iff_misses G (colorClass c₀ Z_out) w_out).mpr hw_miss (hs.hOut_immov w_out hOut Z_out hZ_er)⟩))
            have hwp : w_out ≠ p := fun h =>
              (not_meets_iff_misses G (colorClass c₀ Z_out) w_out).mpr hw_miss (h ▸ hp_immov Z_out hZ_er)
            exact ⟨(accClasses G c₀ iS).erase H, w_out, Z_out, Finset.Subset.refl _, hZ_er,
              Finset.mem_erase.mpr ⟨Ne.symm hHS, mem_accClasses_self G c₀ iS⟩,
              d.hH_term.2.2 Z_out hZ_acc (Ne.symm hHZ_ne), Finset.mem_erase.mpr ⟨hwp, hw_out_Hcur⟩,
              (not_meets_iff_misses G (colorClass c₀ Z_out) w_out).mpr hw_miss⟩
      | onlyExit d =>
        let O_dom := (accClasses G c₀ iS) \ insert H d.𝒰
        rcases d.hfull_exit hHS with ⟨⟨w_out, hw_out_H0, Z_out, hZ_out_O, hw_out_miss⟩, hO_reach⟩
        have hZ_er : Z_out ∈ (accClasses G c₀ iS).erase H :=
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hZ_out_O).2 (by rw [h]; exact Finset.mem_insert_self _ _),
            (Finset.mem_sdiff.mp hZ_out_O).1⟩
        have hw_out_Hcur : w_out ∈ hs.Hcur :=
          Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hw_out_H0, fun hOut =>
            hw_out_miss (hs.hOut_immov w_out hOut Z_out hZ_er)⟩))
        have hwp : w_out ≠ p := fun h => hw_out_miss (h ▸ hp_immov Z_out hZ_er)
        have hS_in_O : iS ∈ O_dom := Finset.mem_sdiff.mpr ⟨mem_accClasses_self G c₀ iS,
          fun h => by rcases Finset.mem_insert.mp h with h1 | h2; exact hHS h1.symm; exact d.hS_not_mem h2⟩
        have hO_sub_er : O_dom ⊆ (accClasses G c₀ iS).erase H := fun Z hZ =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hZ).2 (by rw [h]; exact Finset.mem_insert_self _ _),
            (Finset.mem_sdiff.mp hZ).1⟩
        exact ⟨O_dom, w_out, Z_out, hO_sub_er, hZ_out_O, hS_in_O, hO_reach Z_out hZ_out_O,
          Finset.mem_erase.mpr ⟨hwp, hw_out_Hcur⟩, hw_out_miss⟩
    rcases hex_out with ⟨S_out, w_out, Z_out, hS_sub, hZS, hSS, hreach_out, hw_out_er, hw_out_miss⟩
    have hZ_er : Z_out ∈ (accClasses G c₀ iS).erase H := hS_sub hZS
    have hZneH : Z_out ≠ H := (Finset.mem_erase.mp hZ_er).1
    have hZL : Z_out ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ (Finset.mem_erase.mp hZ_er).2)
    have hH_not_S : H ∉ S_out := fun h => (Finset.mem_erase.mp (hS_sub h)).1 rfl
    -- Shift `Z_out → ... → iS` inside `S_out` on `hs.Acur`, then move `w_out` into `Z_out` and restrict to `hs.Acur.erase p`!
    obtain ⟨f₁, hf₁_prop, hf₁_subZ, _, hf₁_out, hf₁_moved, hf₁_eq, hf₁_sizes⟩ :=
      shift_in_subdomain hnear hs.fAcc (hs.fAcc_proper hnear.2.1)
        (Finset.Subset.trans hS_sub (Finset.erase_subset _ _))
        (fun U hU x => hs.fAcc_fiber_other (hS_sub hU) x) hZS hSS hreach_out
    have hwo_in_A : w_out ∈ hs.Acur := Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mp hw_out_er).2)
    let woA : ↥(hs.Acur : Set V) := ⟨w_out, Finset.mem_coe.mpr hwo_in_A⟩
    let pA : ↥(hs.Acur : Set V) := ⟨p, Finset.mem_coe.mpr hp_in_A⟩
    have hwo_ne_p : woA ≠ pA := fun h => (Finset.mem_erase.mp hw_out_er).1 (congrArg Subtype.val h)
    have hf₁_wo : f₁ woA = H := (hf₁_out H hH_not_S woA).mpr (by simp [fAcc, woA, (Finset.mem_erase.mp hw_out_er).2])
    have hf₁_p : f₁ pA = H := (hf₁_out H hH_not_S pA).mpr (by simp [fAcc, pA, hpH])
    let f₂ : ↥(hs.Acur : Set V) → Fin r := Function.update f₁ woA Z_out
    let g : ↥(hs.Acur.erase p : Set V) → Fin r :=
      fun z => f₂ ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2⟩
    refine hfinish g ?_ ?_ ?_ ?_ ?_
    · intro x y hxy hEq
      let x' : ↥(hs.Acur : Set V) := ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).2⟩
      let y' : ↥(hs.Acur : Set V) := ⟨y.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).2⟩
      change f₂ x' = f₂ y' at hEq
      by_cases hx : x' = woA <;> by_cases hy : y' = woA
      · exact hxy.ne (Subtype.ext (congrArg (fun t : ↥(hs.Acur : Set V) => t.1) (hx.trans hy.symm)))
      · simp only [f₂, hx, Function.update_self, Function.update_of_ne hy] at hEq
        have hyZ : y'.1 ∈ colorClass c₀ Z_out := (hs.fAcc_fiber_other hZ_er y'.1).mp ⟨Finset.mem_coe.mp y'.2, hf₁_subZ y' hEq.symm⟩
        have hx_eq : x.1 = w_out := congrArg Subtype.val hx
        change G.Adj x.1 y.1 at hxy; rw [hx_eq] at hxy
        exact hw_out_miss ⟨y'.1, hyZ, hxy⟩
      · simp only [f₂, hy, Function.update_self, Function.update_of_ne hx] at hEq
        have hxZ : x'.1 ∈ colorClass c₀ Z_out := (hs.fAcc_fiber_other hZ_er x'.1).mp ⟨Finset.mem_coe.mp x'.2, hf₁_subZ x' hEq⟩
        have hy_eq : y.1 = w_out := congrArg Subtype.val hy
        change G.Adj x.1 y.1 at hxy; rw [hy_eq] at hxy
        exact hw_out_miss ⟨x'.1, hxZ, hxy.symm⟩
      · simp only [f₂, Function.update_of_ne hx, Function.update_of_ne hy] at hEq
        exact hf₁_prop x' y' hxy hEq
    · intro z
      let z' : ↥(hs.Acur : Set V) := ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2⟩
      change f₂ z' ∈ accClasses G c₀ iS
      by_cases hz : z' = woA
      · simp only [f₂, hz, Function.update_self]; exact (Finset.mem_erase.mp hZ_er).2
      · simp only [f₂, Function.update_of_ne hz]
        by_cases hchg : f₁ z' = hs.fAcc z'
        · rw [hchg]; exact hs.fAcc_mem_acc z'
        · exact (Finset.mem_erase.mp (hS_sub (hf₁_moved z' hchg).2.2)).2
    · intro z hgz
      let z' : ↥(hs.Acur : Set V) := ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2⟩
      change f₂ z' = H at hgz
      have hzw : z' ≠ woA := fun h => by simp only [f₂, h, Function.update_self] at hgz; exact hZneH hgz
      simp only [f₂, Function.update_of_ne hzw] at hgz
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).1,
        (hs.fAcc_fiber_H z.1).mp ⟨Finset.mem_coe.mp z'.2, (hf₁_out H hH_not_S z').mp hgz⟩⟩
    · have hbij : (Finset.univ.filter (fun z : ↥(hs.Acur.erase p : Set V) => g z = H)).card =
          (((Finset.univ.filter (fun z : ↥(hs.Acur : Set V) => f₁ z = H)).erase pA).erase woA).card := by
        refine Finset.card_bij
          (fun z _ => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2⟩)
          (fun z hz => by
            let z' : ↥(hs.Acur : Set V) := ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2⟩
            have hgz : f₂ z' = H := (Finset.mem_filter.mp hz).2
            have hzw : z' ≠ woA := fun h => by simp only [f₂, h, Function.update_self] at hgz; exact hZneH hgz
            simp only [f₂, Function.update_of_ne hzw] at hgz
            exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr
              ⟨fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).1 (congrArg Subtype.val h),
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz⟩⟩⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun z hz => by
            have hzw : z ≠ woA := (Finset.mem_erase.mp hz).1
            have hzp : z ≠ pA := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
            have hfz : f₁ z = H := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2
            refine ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hzp (Subtype.ext h), Finset.mem_coe.mp z.2⟩)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change f₂ z = H; simp [f₂, hzw, hfz]⟩, Subtype.ext rfl⟩)
      rw [hbij]
      have hp_in : pA ∈ Finset.univ.filter (fun z => f₁ z = H) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₁_p⟩
      have hwo_in : woA ∈ (Finset.univ.filter (fun z => f₁ z = H)).erase pA :=
        Finset.mem_erase.mpr ⟨hwo_ne_p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₁_wo⟩⟩
      have hcard_H : (Finset.univ.filter (fun z => f₁ z = H)).card = s := by
        have h1 : Finset.univ.filter (fun z => f₁ z = H) = Finset.univ.filter (fun z => hs.fAcc z = H) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hf₁_out H hH_not_S z
        rw [h1, hs.fAcc_card_H, hnear.2.2.2.2 H hHS hHL]
      have h1 := Finset.card_erase_add_one hwo_in
      have h2 := Finset.card_erase_add_one hp_in; omega
    · intro U hU
      have hUH : U ≠ H := (Finset.mem_erase.mp hU).1
      have hUacc : U ∈ accClasses G c₀ iS := (Finset.mem_erase.mp hU).2
      have hUL : U ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hUacc)
      have hbij : (Finset.univ.filter (fun z : ↥(hs.Acur.erase p : Set V) => g z = U)).card =
          (Finset.univ.filter (fun z : ↥(hs.Acur : Set V) => f₂ z = U)).card := by
        refine Finset.card_bij
          (fun z _ => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2⟩)
          (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun z hz => ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => by
            have h1 := (Finset.mem_filter.mp hz).2
            have hzp : z = pA := Subtype.ext h
            rw [hzp] at h1; simp only [f₂, Function.update_of_ne hwo_ne_p.symm, hf₁_p] at h1; exact hUH h1.symm,
            Finset.mem_coe.mp z.2⟩)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, Subtype.ext rfl⟩)
      rw [hbij]
      by_cases hUZ : U = Z_out
      · subst U
        have heqZ : Finset.univ.filter (fun z => f₂ z = Z_out) = insert woA (Finset.univ.filter (fun z => f₁ z = Z_out)) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hzw : z = woA
          · subst hzw; simp [f₂]
          · simp [f₂, hzw]
        have hwo_not : woA ∉ Finset.univ.filter (fun z => f₁ z = Z_out) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf₁_wo]; exact hZneH.symm
        have hcard_Z : (Finset.univ.filter (fun z => f₁ z = Z_out)).card + 1 = s := by
          by_cases hZS_eq : Z_out = iS
          · subst hZS_eq; rw [hf₁_eq rfl, hs.fAcc_card_other hZ_er]; exact hnear.2.2.1
          · have h1 := (hf₁_sizes hZS_eq).1
            rw [hs.fAcc_card_other hZ_er, hnear.2.2.2.2 Z_out hZS_eq hZL] at h1; exact h1
        rw [heqZ, Finset.card_insert_of_notMem hwo_not]; omega
      · have heqU : Finset.univ.filter (fun z => f₂ z = U) = Finset.univ.filter (fun z => f₁ z = U) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hzw : z = woA
          · subst hzw; simp [f₂, Ne.symm hUZ, hf₁_wo, Ne.symm hUH]
          · simp [f₂, hzw]
        rw [heqU]
        by_cases hUS : U = iS
        · subst U; rw [(hf₁_sizes (Ne.symm hUZ)).2.1, hs.fAcc_card_other hU, hnear.2.2.1]
        · by_cases hZS_eq : Z_out = iS
          · subst hZS_eq; rw [hf₁_eq rfl, hs.fAcc_card_other hU, hnear.2.2.2.2 U hUS hUL]
          · rw [(hf₁_sizes hZS_eq).2.2 U hUZ hUS, hs.fAcc_card_other hU, hnear.2.2.2.2 U hUS hUL]

/-- Unified Capability 3 (`acc_reach_iS_of_swap`): after replacing `p` with `u` in `Hcur` (giving
`H' = insert u (Hcur.erase p)`), in ANY proper coloring `c'` agreeing with `c₀` on all `Y ∈ acc₀.erase H`
and having `colorClass c' H = H'`, EVERY `Y ∈ acc₀` STILL reaches `iS` in `acc₀`!
(Used BOTH to rule out extra access `accCount` growth AND to export a displaced vertex `z` into a
free accessible color!) -/
lemma acc_reach_iS_of_swap (hs : HelperState G c₀ iS X H v he)
    {p u : V} (hpH : p ∈ hs.Hcur)
    (hp_immov : ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) p)
    (hu_miss_wit : he.MissesTestedWitnesses u)
    {c' : V → Fin r}
    (hc'_other : ∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c' Y = colorClass c₀ Y)
    (hc'_H : colorClass c' H = insert u (hs.Hcur.erase p)) :
    ∀ Y ∈ accClasses G c₀ iS, ReachesIn G c' (accClasses G c₀ iS) Y iS := by
  have hHacc := he.hH_acc
  -- Helper: any `ReachesIn G c₀ S_dom` inside `S_dom ⊆ acc₀.erase H` transfers unchanged to `c'`!
  have htransfer : ∀ {S_dom : Finset (Fin r)}, S_dom ⊆ (accClasses G c₀ iS).erase H →
      ∀ {A B : Fin r}, ReachesIn G c₀ S_dom A B → ReachesIn G c' (accClasses G c₀ iS) A B := by
    intro S_dom hS_sub A B hr
    rcases hr with ⟨hA, hrt⟩
    refine ⟨(Finset.mem_erase.mp (hS_sub hA)).2, ?_⟩
    induction hrt with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases hstep with ⟨h1, h2, ⟨w, hne, hcw, hmiss⟩⟩
      have hcw_in : w ∈ colorClass c₀ _ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩
      rw [← hc'_other _ (hS_sub h1)] at hcw_in
      refine Relation.ReflTransGen.tail ih ⟨(Finset.mem_erase.mp (hS_sub h1)).2, (Finset.mem_erase.mp (hS_sub h2)).2,
        ⟨w, hne, (Finset.mem_filter.mp hcw_in).2, fun z hz => hmiss z (by rw [← hc'_other _ (hS_sub h2)]; exact hz)⟩⟩
  cases he with
  | terminal d =>
    have hother : ∀ Y ∈ (accClasses G c₀ iS).erase H, ReachesIn G c' (accClasses G c₀ iS) Y iS :=
      fun Y hY => htransfer (Finset.Subset.refl _) (d.hH_term.2.2 Y (Finset.mem_erase.mp hY).2 (Finset.mem_erase.mp hY).1)
    intro Y hY
    by_cases hYH : Y = H
    · subst Y
      obtain ⟨q, _, _, hq_head, hq_last, hq_ch⟩ := exists_simple_path_of_reachesIn ((mem_accClasses_iff G c₀ iS H).mp hHacc)
      cases q with
      | nil => simp at hq_head
      | cons a t =>
        cases t with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hq_head
          simp only [List.getLast?_singleton, Option.some.injEq] at hq_last
          exact False.elim (d.hH_ne_S (hq_head.symm.trans hq_last))
        | cons Z rest =>
          simp only [List.head?_cons, Option.some.injEq] at hq_head; subst a
          rw [List.isChain_cons_cons] at hq_ch
          rcases hq_ch.1 with ⟨w_out, hHZ, hcw_out, hw_miss⟩
          have hZ_acc : Z ∈ accClasses G c₀ iS := by
            have hlast_t : (Z :: rest).getLast? = some iS := by simpa [List.getLast?_cons_cons] using hq_last
            exact (mem_accClasses_iff G c₀ iS Z).mpr
              (reachesIn_of_chain (fun _ _ => Finset.mem_univ _) rfl hlast_t hq_ch.2)
          have hZ_er : Z ∈ (accClasses G c₀ iS).erase H := Finset.mem_erase.mpr ⟨Ne.symm hHZ, hZ_acc⟩
          have hw_Hcur : w_out ∈ hs.Hcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw_out⟩, fun hOut =>
              (not_meets_iff_misses G (colorClass c₀ Z) w_out).mpr hw_miss (hs.hOut_immov w_out hOut Z hZ_er)⟩))
          have hwp : w_out ≠ p := fun h =>
            (not_meets_iff_misses G (colorClass c₀ Z) w_out).mpr hw_miss (h ▸ hp_immov Z hZ_er)
          have hw_inH' : w_out ∈ colorClass c' H := by
            rw [hc'_H]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hwp, hw_Hcur⟩))
          have hcw' : c' w_out = H := (Finset.mem_filter.mp hw_inH').2
          exact reachesIn_trans (reachesIn_step hHacc hZ_acc
            ⟨w_out, hHZ, hcw', fun z hz => hw_miss z (by rw [← hc'_other Z hZ_er]; exact hz)⟩) (hother Z hZ_er)
    · exact hother Y (Finset.mem_erase.mpr ⟨hYH, hY⟩)
  | onlyExit d =>
    have hH_reach : ReachesIn G c' (accClasses G c₀ iS) H iS := by
      by_cases hHS : H = iS
      · subst H; exact reachesIn_refl hHacc
      · let O_dom := (accClasses G c₀ iS) \ insert H d.𝒰
        rcases d.hfull_exit hHS with ⟨⟨w_out, hw_out_H0, Z_out, hZ_out_O, hw_out_miss⟩, hO_reach⟩
        have hO_sub_er : O_dom ⊆ (accClasses G c₀ iS).erase H := fun Z hZ =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hZ).2 (by rw [h]; exact Finset.mem_insert_self _ _),
            (Finset.mem_sdiff.mp hZ).1⟩
        have hZ_er : Z_out ∈ (accClasses G c₀ iS).erase H := hO_sub_er hZ_out_O
        have hw_Hcur : w_out ∈ hs.Hcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
          ⟨hw_out_H0, fun hOut => hw_out_miss (hs.hOut_immov w_out hOut Z_out hZ_er)⟩))
        have hwp : w_out ≠ p := fun h => hw_out_miss (h ▸ hp_immov Z_out hZ_er)
        have hw_inH' : w_out ∈ colorClass c' H := by
          rw [hc'_H]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hwp, hw_Hcur⟩))
        have hcw' : c' w_out = H := (Finset.mem_filter.mp hw_inH').2
        exact reachesIn_trans (reachesIn_step hHacc (Finset.mem_erase.mp hZ_er).2
          ⟨w_out, (Finset.mem_erase.mp hZ_er).1.symm, hcw', fun z hz hadj =>
            hw_out_miss ⟨z, by rw [← hc'_other Z_out hZ_er]; exact hz, hadj⟩⟩)
          (htransfer hO_sub_er (hO_reach Z_out hZ_out_O))
    intro Y hY
    by_cases hYH : Y = H
    · subst Y; exact hH_reach
    · by_cases hY𝒰 : Y ∈ d.𝒰
      · rcases hu_miss_wit Y hY𝒰 with ⟨U_last, hU_last, hreach_U, w_last, hw_mem, hw_miss_H0, hw_miss_v, hw_miss_u, hw_no_solo⟩
        have hU_er : U_last ∈ (accClasses G c₀ iS).erase H := d.h𝒰_sub hU_last
        have hw_inU' : w_last ∈ colorClass c' U_last := by rw [hc'_other U_last hU_er]; exact hw_mem
        have hcw' : c' w_last = U_last := (Finset.mem_filter.mp hw_inU').2
        have hw_miss_H' : ¬ Meets G (colorClass c' H) w_last := by
          rintro ⟨z, hz, hadj⟩
          rw [hc'_H] at hz
          rcases Finset.mem_insert.mp hz with rfl | hzH
          · exact hw_miss_u hadj
          · exact hs.onlyExit_lastWitness_misses_Hcur hU_last hw_mem hw_miss_H0 hw_miss_v hw_no_solo
              z (Finset.mem_erase.mp hzH).2 hadj
        have hU_to_H : ReachesIn G c' (accClasses G c₀ iS) U_last H :=
          reachesIn_step (Finset.mem_erase.mp hU_er).2 hHacc
            ⟨w_last, (Finset.mem_erase.mp hU_er).1, hcw', fun z hz hadj => hw_miss_H' ⟨z, hz, hadj⟩⟩
        exact reachesIn_trans (htransfer d.h𝒰_sub hreach_U) (reachesIn_trans hU_to_H hH_reach)
      · have hHneS : H ≠ iS := fun h => hY𝒰 (by rw [d.hshort_full h]; exact Finset.mem_erase.mpr ⟨by rw [← h]; exact hYH, hY⟩)
        let O_dom := (accClasses G c₀ iS) \ insert H d.𝒰
        have hO_sub_er : O_dom ⊆ (accClasses G c₀ iS).erase H := fun Z hZ =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hZ).2 (by rw [h]; exact Finset.mem_insert_self _ _),
            (Finset.mem_sdiff.mp hZ).1⟩
        have hYO : Y ∈ O_dom := Finset.mem_sdiff.mpr ⟨hY, fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2; exact hYH h1; exact hY𝒰 h2⟩
        exact htransfer hO_sub_er ((d.hfull_exit hHneS).2 Y hYO)

/-- **Section 8.2 Main Solo Lemma (`solo_adj_at_H`)**: if `u ∈ Dcur` is a deletable solo at
`p ∈ Hcur` with `accCount + 1 ≤ G.degree u` (and `u` misses tested witnesses when `OnlyExit`),
then EVERY OTHER solo `w ∈ Dcur` at `p` in `Hcur` MUST be adjacent to `u` (`G.Adj u w`)! -/
theorem solo_adj_at_H (hs : HelperState G c₀ iS X H v he)
    (hmax : HasMaxAccess G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (hore : HasOreDegreeLe G (2 * r))
    {p u : V} (hpH : p ∈ hs.Hcur) (huD : u ∈ hs.Dcur)
    (hu_solo : N_in G hs.Hcur u = {p})
    (hu_deg : accCount G c₀ iS + 1 ≤ G.degree u)
    (hu_del : EquitablyColorableFin (G.induce (hs.Dcur.erase u : Set V)) (inaccCount G c₀ iS))
    (hu_miss_wit : he.MissesTestedWitnesses u)
    {w : V} (hwD : w ∈ hs.Dcur) (hw_ne : w ≠ u) (hw_solo : N_in G hs.Hcur w = {p}) :
    G.Adj u w := by
  have hnear := hmax.1
  have hHacc := he.hH_acc
  have hHL : H ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hHacc)
  have hp_immov := hs.solo_immovable_at_H hnear hfail hpH huD hu_solo hu_del hu_miss_wit
  have hp_adj_u : G.Adj u p := (mem_N_in.mp (by rw [hu_solo]; exact Finset.mem_singleton_self p)).1
  have hdeg_p : degIn G hs.Dcur p ≤ 2 * inaccCount G c₀ iS :=
    hs.solo_degIn_Dcur_le_two_mul_b hore hpH hp_adj_u hu_deg hp_immov
  by_contra huw_nadj
  -- Unpack balanced `b`-coloring `fB` of `hs.Dcur.erase u` (all `b` classes of size `s`)!
  let b := inaccCount G c₀ iS
  rcases hu_del with ⟨fB, hfB_prop, hfB_eq⟩
  have hcard_Du : (hs.Dcur.erase u).card = b * s := by
    have h1 := Finset.card_erase_add_one huD
    have h2 := hs.card_Dcur
    have h3 : (Bset G c₀ iS).card = b * s + 1 := (card_Aset_and_Bset hnear hfail).2
    omega
  have hfB_all_s : ∀ j : Fin b, (colorClass fB j).card = s := by
    have hcardB : Fintype.card ↥(hs.Dcur.erase u : Set V) = b * s := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact hcard_Du
    have hsum : ∑ j : Fin b, (colorClass fB j).card = b * s := by
      rw [← hcardB, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fB) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]; rfl
    intro j; by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ∀ k : Fin b, (colorClass fB k).card ≤ s := fun k => by
        have h1 : (colorClass fB k).card ≤ (colorClass fB j).card + 1 := hfB_eq k j; omega
      have hlt' := Finset.sum_lt_sum (fun k _ => hle k) ⟨j, Finset.mem_univ j, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt'; omega
    · have hge : ∀ k : Fin b, s ≤ (colorClass fB k).card := fun k => by
        have h1 : (colorClass fB j).card ≤ (colorClass fB k).card + 1 := hfB_eq j k; omega
      have hgt' := Finset.sum_lt_sum (fun k _ => hge k) ⟨j, Finset.mem_univ j, hgt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hgt'; omega
  -- Helper: given ANY proper coloring `g_ext : V → Fin r` that agrees with `c₀` on `acc₀.erase H`,
  -- puts `insert u (Hcur.erase p)` into `H`, puts `Dcur.erase u` (with at most `p` added/swapped into
  -- one class `iL'`) into `inacc₀`, forming a near coloring `(g_ext, iS, iL')` in which `w` is in
  -- some `j_w ∈ inacc₀` and misses `H'` (`insert u (Hcur.erase p)`), we contradict `HasMaxAccess`!
  have hcontra_near : ∀ (c' : V → Fin r) (iL' : Fin r),
      IsNearColoring G r s c' iS iL' →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c' Y = colorClass c₀ Y) →
      colorClass c' H = insert u (hs.Hcur.erase p) →
      c' w ∉ accClasses G c₀ iS → False := by
    intro c' iL' hc'_near hc'_other hc'_H hcw_inacc
    have hreach_all := hs.acc_reach_iS_of_swap hpH hp_immov hu_miss_wit hc'_other hc'_H
    have hsub_acc : accClasses G c₀ iS ⊆ accClasses G c' iS :=
      fun Y hY => (mem_accClasses_iff G c' iS Y).mpr (reachesIn_mono (Finset.subset_univ _) (hreach_all Y hY))
    have hw_miss_H' : ¬ Meets G (colorClass c' H) w := by
      rintro ⟨z, hz, hadj⟩
      rw [hc'_H] at hz
      rcases Finset.mem_insert.mp hz with rfl | hzH
      · exact huw_nadj hadj.symm
      · have h1 : z ∈ N_in G hs.Hcur w := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hzH).2⟩
        rw [hw_solo] at h1; exact (Finset.mem_erase.mp hzH).1 (Finset.mem_singleton.mp h1)
    have hcw_acc' : c' w ∈ accClasses G c' iS := by
      rw [mem_accClasses_iff]
      exact reachesIn_trans (reachesIn_step (Finset.mem_univ _) (Finset.mem_univ _)
        ⟨w, fun h => hcw_inacc (h ▸ hHacc), rfl, fun z hz hadj => hw_miss_H' ⟨z, hz, hadj⟩⟩)
        (reachesIn_mono (Finset.subset_univ _) (hreach_all H hHacc))
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_acc, fun h => hcw_inacc (h ▸ hcw_acc')⟩)
    have hle := hmax.2 c' iS iL' hc'_near
    unfold accCount at hle; omega
  -- Helper: build a proper coloring on `V` from `eB : Fin b ≃ inaccClasses G c₀ iS` and a proper coloring
  -- `gD : ↥(insert p (hs.Dcur.erase u) : Set V) → Fin b` with one class `jL` of size `s + 1` and rest `s`!
  let eB : Fin b ≃ inaccClasses G c₀ iS := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  have hp_not_Du : p ∉ hs.Dcur.erase u := fun h => by
    have hpA : p ∈ hs.Acur := Finset.mem_union.mpr (Or.inr hpH)
    rw [hs.Acur_eq_compl_Dcur] at hpA
    exact (Finset.mem_sdiff.mp hpA).2 (Finset.mem_erase.mp h).2
  have hu_not_A : u ∉ hs.Acur := by rw [hs.Acur_eq_compl_Dcur]; simp [huD]
  have hu_miss_Her : ∀ z ∈ hs.Hcur.erase p, ¬ G.Adj u z := fun z hz hadj => by
    have h1 : z ∈ N_in G hs.Hcur u := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hz).2⟩
    rw [hu_solo] at h1; exact (Finset.mem_erase.mp hz).1 (Finset.mem_singleton.mp h1)
  have hbuild_near : ∀ (gD : ↥((insert p (hs.Dcur.erase u) : Finset V) : Set V) → Fin b) (jL : Fin b),
      IsProper (G.induce ((insert p (hs.Dcur.erase u) : Finset V) : Set V)) gD →
      (colorClass gD jL).card = s + 1 →
      (∀ j : Fin b, j ≠ jL → (colorClass gD j).card = s) → False := by
    intro gD jL hgD_prop hgD_L hgD_oth
    let D' : Finset V := insert p (hs.Dcur.erase u)
    let c' : V → Fin r := fun x =>
      if hxD : x ∈ D' then (eB (gD ⟨x, Finset.mem_coe.mpr hxD⟩)).1
      else if hxu : x = u then H
      else hs.fAcc ⟨x, Finset.mem_coe.mpr (by
        have hx_not_Du : x ∉ hs.Dcur.erase u := fun h => hxD (Finset.mem_insert.mpr (Or.inr h))
        rw [hs.Acur_eq_compl_Dcur]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hx_not_Du (Finset.mem_erase.mpr ⟨hxu, h⟩)⟩)⟩
    have hc'_other : ∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c' Y = colorClass c₀ Y := by
      intro Y hY
      ext x; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxD : x ∈ D'
      · simp only [c', hxD, ↓reduceDIte]
        constructor
        · intro h; exact False.elim ((Finset.mem_sdiff.mp (eB _).2).2 (h ▸ (Finset.mem_erase.mp hY).2))
        · intro hxY
          have hxA := ((hs.fAcc_fiber_other hY x).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxY⟩)).1
          rcases Finset.mem_insert.mp hxD with hxp | hxDu
          · subst x; exact False.elim ((Finset.mem_erase.mp hY).1 (by
              have h1 := ((hs.fAcc_fiber_other hY p).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxY⟩)).2
              simp only [fAcc, hpH, ↓reduceIte] at h1; exact h1.symm))
          · rw [hs.Acur_eq_compl_Dcur] at hxA
            exact False.elim ((Finset.mem_sdiff.mp hxA).2 (Finset.mem_erase.mp hxDu).2)
      · by_cases hxu : x = u
        · subst x; simp only [c', hxD, ↓reduceDIte]
          exact ⟨fun h => False.elim ((Finset.mem_erase.mp hY).1 h.symm),
            fun h => False.elim (hu_not_A ((hs.fAcc_fiber_other hY u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).1)⟩
        · simp only [c', hxD, hxu, ↓reduceDIte]
          constructor
          · intro h; exact (Finset.mem_filter.mp ((hs.fAcc_fiber_other hY x).mp ⟨_, h⟩)).2
          · intro h
            have h1 := (hs.fAcc_fiber_other hY x).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact h1.2
    have hc'_H : colorClass c' H = insert u (hs.Hcur.erase p) := by
      ext x; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      by_cases hxD : x ∈ D'
      · simp only [c', hxD, ↓reduceDIte]
        constructor
        · intro h; exact False.elim ((Finset.mem_sdiff.mp (eB _).2).2 (h ▸ hHacc))
        · rintro (hxu | ⟨hxp, hxH⟩)
          · subst x; exfalso
            rcases Finset.mem_insert.mp hxD with hup | huDu
            · exact hu_not_A (hup ▸ Finset.mem_union.mpr (Or.inr hpH))
            · exact (Finset.mem_erase.mp huDu).1 rfl
          · exfalso
            rcases Finset.mem_insert.mp hxD with hxp' | hxDu
            · exact hxp hxp'
            · have hxA : x ∈ hs.Acur := Finset.mem_union.mpr (Or.inr hxH)
              rw [hs.Acur_eq_compl_Dcur] at hxA
              exact (Finset.mem_sdiff.mp hxA).2 (Finset.mem_erase.mp hxDu).2
      · by_cases hxu : x = u
        · subst hxu; simp [c', hxD]
        · simp only [c', hxD, hxu, ↓reduceDIte]
          have hxp : x ≠ p := fun h => hxD (h ▸ Finset.mem_insert_self _ _)
          simp only [hxp, ne_eq, not_false_eq_true, true_and, false_or]
          exact ⟨fun h => (hs.fAcc_fiber_H x).mp ⟨_, h⟩, fun hxH => ((hs.fAcc_fiber_H x).mpr hxH).2⟩
    have hc'_inacc : ∀ j : Fin b, (colorClass c' (eB j).1).card = (colorClass gD j).card := by
      intro j
      refine Finset.card_bij
        (fun x hx => ⟨x, Finset.mem_coe.mpr (by
          by_contra hxD
          have hxD' : x ∉ D' := fun h => hxD (Finset.mem_coe.mpr h)
          have hcx := (Finset.mem_filter.mp hx).2
          by_cases hxu : x = u
          · subst x; simp only [c', hxD', ↓reduceDIte] at hcx
            exact (Finset.mem_sdiff.mp (eB j).2).2 (hcx.symm ▸ hHacc)
          · simp only [c', hxD', hxu, ↓reduceDIte] at hcx
            exact (Finset.mem_sdiff.mp (eB j).2).2 (hcx.symm ▸ hs.fAcc_mem_acc _))⟩)
        (fun x hx => by
          have hxD : x ∈ D' := by
            by_contra hxD; have hcx := (Finset.mem_filter.mp hx).2
            by_cases hxu : x = u
            · subst x; simp only [c', hxD, ↓reduceDIte] at hcx; exact (Finset.mem_sdiff.mp (eB j).2).2 (hcx.symm ▸ hHacc)
            · simp only [c', hxD, hxu, ↓reduceDIte] at hcx; exact (Finset.mem_sdiff.mp (eB j).2).2 (hcx.symm ▸ hs.fAcc_mem_acc _)
          have hcx := (Finset.mem_filter.mp hx).2; simp only [c', hxD, ↓reduceDIte] at hcx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eB.injective (Subtype.ext hcx)⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun z hz => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hz2 : z.1 ∈ D' := Finset.mem_coe.mp z.2
          simp only [c', hz2, ↓reduceDIte]
          exact congrArg (fun k => (eB k).1) (Finset.mem_filter.mp hz).2⟩, Subtype.ext rfl⟩)
    have hc'_prop : IsProper G c' := by
      intro x y hxy hEq
      by_cases hxD : x ∈ D' <;> by_cases hyD : y ∈ D'
      · simp only [c', hxD, hyD, ↓reduceDIte] at hEq
        exact hgD_prop ⟨x, Finset.mem_coe.mpr hxD⟩ ⟨y, Finset.mem_coe.mpr hyD⟩ hxy (eB.injective (Subtype.ext hEq))
      · simp only [c', hxD, hyD, ↓reduceDIte] at hEq
        by_cases hyu : y = u
        · simp only [hyu, ↓reduceDIte] at hEq; exact (Finset.mem_sdiff.mp (eB _).2).2 (hEq ▸ hHacc)
        · simp only [hyu, ↓reduceDIte] at hEq; exact (Finset.mem_sdiff.mp (eB _).2).2 (hEq ▸ hs.fAcc_mem_acc _)
      · simp only [c', hxD, hyD, ↓reduceDIte] at hEq
        by_cases hxu : x = u
        · simp only [hxu, ↓reduceDIte] at hEq; exact (Finset.mem_sdiff.mp (eB _).2).2 (hEq.symm ▸ hHacc)
        · simp only [hxu, ↓reduceDIte] at hEq; exact (Finset.mem_sdiff.mp (eB _).2).2 (hEq.symm ▸ hs.fAcc_mem_acc _)
      · simp only [c', hxD, hyD, ↓reduceDIte] at hEq
        by_cases hxu : x = u <;> by_cases hyu : y = u
        · exact hxy.ne (hxu.trans hyu.symm)
        · simp only [hxu, hyu, ↓reduceDIte] at hEq
          have hyH : y ∈ hs.Hcur := (hs.fAcc_fiber_H y).mp ⟨_, hEq.symm⟩
          exact hu_miss_Her y (Finset.mem_erase.mpr ⟨fun h => hyD (h ▸ Finset.mem_insert_self _ _), hyH⟩) (hxu ▸ hxy)
        · simp only [hxu, hyu, ↓reduceDIte] at hEq
          have hxH : x ∈ hs.Hcur := (hs.fAcc_fiber_H x).mp ⟨_, hEq⟩
          exact hu_miss_Her x (Finset.mem_erase.mpr ⟨fun h => hxD (h ▸ Finset.mem_insert_self _ _), hxH⟩) (hyu ▸ hxy.symm)
        · simp only [hxu, hyu, ↓reduceDIte] at hEq
          exact hs.fAcc_proper hnear.2.1 ⟨x, _⟩ ⟨y, _⟩ hxy hEq
    have hc'_near : IsNearColoring G r s c' iS (eB jL).1 := by
      have hcard_H' : (colorClass c' H).card = (colorClass c₀ H).card := by
        rw [hc'_H, Finset.card_insert_of_notMem (fun h => hu_not_A (Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mp h).2)))]
        have h1 := Finset.card_erase_add_one hpH; have h2 := hs.card_Hcur; omega
      refine ⟨fun h => (Finset.mem_sdiff.mp (eB jL).2).2 (h ▸ mem_accClasses_self G c₀ iS),
        hc'_prop, ?_, by rw [hc'_inacc jL]; exact hgD_L, ?_⟩
      · by_cases hHS : H = iS
        · rw [← hHS, hcard_H', hHS]; exact hnear.2.2.1
        · rw [hc'_other iS (Finset.mem_erase.mpr ⟨Ne.symm hHS, mem_accClasses_self G c₀ iS⟩)]; exact hnear.2.2.1
      · intro k hkS hkL
        by_cases hkAcc : k ∈ accClasses G c₀ iS
        · by_cases hkH : k = H
          · subst k; rw [hcard_H', hnear.2.2.2.2 H hkS hHL]
          · rw [hc'_other k (Finset.mem_erase.mpr ⟨hkH, hkAcc⟩)]
            exact hnear.2.2.2.2 k hkS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hkAcc))
        · have hkIn : k ∈ inaccClasses G c₀ iS := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkAcc⟩
          let j : Fin b := eB.symm ⟨k, hkIn⟩
          have hkj : (eB j).1 = k := congrArg Subtype.val (eB.apply_symm_apply ⟨k, hkIn⟩)
          have hj_ne : j ≠ jL := fun h => hkL (by rw [← hkj, h])
          rw [← hkj, hc'_inacc j]; exact hgD_oth j hj_ne
    have hw_in_D' : w ∈ D' := Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hw_ne, hwD⟩))
    have hcw_inacc : c' w ∉ accClasses G c₀ iS := by
      simp only [c', hw_in_D', ↓reduceDIte]; exact (Finset.mem_sdiff.mp (eB _).2).2
    exact hcontra_near c' (eB jL).1 hc'_near hc'_other hc'_H hcw_inacc
  -- Now split into the 3 cases of Lemma 6.1 (`solo`) for the neighbors of `p` in `fB`!
  let Np : Fin b → Finset ↥(hs.Dcur.erase u : Set V) :=
    fun j => (colorClass fB j).filter (fun z => G.Adj p z.1)
  have hsum_Np : ∑ j : Fin b, (Np j).card ≤ 2 * b - 1 := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin b)) : Set (Fin b)) Np := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z h1 h2
      exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
    have hbij : (Finset.univ.biUnion Np).card ≤ (N_in G (hs.Dcur.erase u) p).card := by
      refine Finset.card_le_card_of_injOn (fun z => z.1)
        (fun z hz => by
          rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hz) with ⟨j, _, hzj⟩
          exact Finset.mem_coe.mpr (mem_N_in.mpr ⟨(Finset.mem_filter.mp hzj).2, Finset.mem_coe.mp z.2⟩))
        (fun _ _ _ _ h => Subtype.ext h)
    rw [Finset.card_biUnion hdisj] at hbij
    have hNeq : N_in G (hs.Dcur.erase u) p = (N_in G hs.Dcur p).erase u := by
      ext z; simp only [mem_N_in, Finset.mem_erase]; tauto
    have hu_in_Np : u ∈ N_in G hs.Dcur p := mem_N_in.mpr ⟨hp_adj_u.symm, huD⟩
    have h1 := Finset.card_erase_add_one hu_in_Np
    rw [hNeq] at hbij; unfold degIn at hdeg_p; omega
  -- Case A: `p` misses some payer color `j₀` → put `p` into `j₀` and apply `hbuild_near`!
  by_cases hmiss : ∃ j₀ : Fin b, Np j₀ = ∅
  · rcases hmiss with ⟨j₀, hj₀⟩
    let D' : Finset V := insert p (hs.Dcur.erase u)
    let gD : ↥(D' : Set V) → Fin b := fun z =>
      if hzp : z.1 = p then j₀
      else fB ⟨z.1, Finset.mem_coe.mpr ((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left hzp)⟩
    refine hbuild_near gD j₀ ?_ ?_ ?_
    · intro x y hxy hEq
      by_cases hxp : x.1 = p <;> by_cases hyp : y.1 = p
      · exact hxy.ne (Subtype.ext (hxp.trans hyp.symm))
      · simp only [gD, hxp, hyp, ↓reduceDIte] at hEq
        have hmem : (⟨y.1, Finset.mem_coe.mpr ((Finset.mem_insert.mp (Finset.mem_coe.mp y.2)).resolve_left hyp)⟩ :
            ↥(hs.Dcur.erase u : Set V)) ∈ Np j₀ := by
          change G.Adj x.1 y.1 at hxy; rw [hxp] at hxy
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩, hxy⟩
        rw [hj₀] at hmem; exact Finset.notMem_empty _ hmem
      · simp only [gD, hxp, hyp, ↓reduceDIte] at hEq
        have hmem : (⟨x.1, Finset.mem_coe.mpr ((Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left hxp)⟩ :
            ↥(hs.Dcur.erase u : Set V)) ∈ Np j₀ := by
          change G.Adj x.1 y.1 at hxy; rw [hyp] at hxy
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩, hxy.symm⟩
        rw [hj₀] at hmem; exact Finset.notMem_empty _ hmem
      · simp only [gD, hxp, hyp, ↓reduceDIte] at hEq
        exact hfB_prop ⟨x.1, _⟩ ⟨y.1, _⟩ hxy hEq
    · let p' : ↥(D' : Set V) := ⟨p, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
      have hp'_mem : p' ∈ colorClass gD j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [gD, p']⟩
      have hbij : ((colorClass gD j₀).erase p').card = (colorClass fB j₀).card := by
        refine Finset.card_bij
          (fun z hz => ⟨z.1, Finset.mem_coe.mpr ((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left
            (fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h)))⟩)
          (fun z hz => by
            have hne : z.1 ≠ p := fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h)
            have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
            simp only [gD, hne, ↓reduceDIte] at h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun z hz => by
            have hne : z.1 ≠ p := fun h => hp_not_Du (h ▸ Finset.mem_coe.mp z.2)
            refine ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_coe.mp z.2)))⟩,
              Finset.mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [gD, hne, ↓reduceDIte]; exact (Finset.mem_filter.mp hz).2⟩⟩,
              Subtype.ext rfl⟩)
      have h1 := Finset.card_erase_add_one hp'_mem; rw [hbij, hfB_all_s j₀] at h1; omega
    · intro j hj
      rw [← hfB_all_s j]
      refine Finset.card_bij
        (fun z hz => ⟨z.1, Finset.mem_coe.mpr ((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left
          (fun h => by have h1 := (Finset.mem_filter.mp hz).2; simp only [gD, h, ↓reduceDIte] at h1; exact hj h1.symm))⟩)
        (fun z hz => by
          have hne : z.1 ≠ p := fun h => by have h1 := (Finset.mem_filter.mp hz).2; simp only [gD, h, ↓reduceDIte] at h1; exact hj h1.symm
          have h1 := (Finset.mem_filter.mp hz).2; simp only [gD, hne, ↓reduceDIte] at h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun z hz => by
          have hne : z.1 ≠ p := fun h => hp_not_Du (h ▸ Finset.mem_coe.mp z.2)
          refine ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_coe.mp z.2)))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [gD, hne, ↓reduceDIte]; exact (Finset.mem_filter.mp hz).2⟩,
            Subtype.ext rfl⟩)
  -- Case B: `p` sees EVERY payer color (`∀ j, 1 ≤ (Np j).card`).
  -- Subcase B1: `p` sees EVERY payer color ONCE (`∀ j, (Np j).card = 1`), in particular `w` is the
  -- UNIQUE neighbor of `p` in its class `j_w = fB w` → replace `w` by `p` and apply `insert_pair_into_H`!
  push Not at hmiss
  have hNp_pos : ∀ j : Fin b, 1 ≤ (Np j).card := fun j => Finset.card_pos.mpr (hmiss j)
  by_cases hall1 : ∀ j : Fin b, (Np j).card = 1
  · let w_sub : ↥(hs.Dcur.erase u : Set V) := ⟨w, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw_ne, hwD⟩)⟩
    let jw : Fin b := fB w_sub
    have hw_in_Np : w_sub ∈ Np jw :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        (mem_N_in.mp (by rw [hw_solo]; exact Finset.mem_singleton_self p)).1.symm⟩
    have hNp_jw : Np jw = {w_sub} := by
      rcases Finset.card_eq_one.mp (hall1 jw) with ⟨y, hy⟩
      have : w_sub = y := Finset.mem_singleton.mp (hy ▸ hw_in_Np); rwa [this]
    let Dstar : Finset V := insert p ((hs.Dcur.erase u).erase w)
    let gS : ↥(Dstar : Set V) → Fin b := fun z =>
      if hzp : z.1 = p then jw
      else fB ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left hzp)).2⟩
    have hbal_star : EquitablyColorableFin (G.induce (Dstar : Set V)) b := by
      refine ⟨gS, ?_, ?_⟩
      · intro x y hxy hEq
        by_cases hxp : x.1 = p <;> by_cases hyp : y.1 = p
        · exact hxy.ne (Subtype.ext (hxp.trans hyp.symm))
        · simp only [gS, hxp, hyp, ↓reduceDIte] at hEq
          have hy_er := (Finset.mem_insert.mp (Finset.mem_coe.mp y.2)).resolve_left hyp
          have hmem : (⟨y.1, Finset.mem_coe.mpr (Finset.mem_erase.mp hy_er).2⟩ : ↥(hs.Dcur.erase u : Set V)) ∈ Np jw := by
            change G.Adj x.1 y.1 at hxy; rw [hxp] at hxy
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩, hxy⟩
          rw [hNp_jw] at hmem
          exact (Finset.mem_erase.mp hy_er).1 (congrArg Subtype.val (Finset.mem_singleton.mp hmem))
        · simp only [gS, hxp, hyp, ↓reduceDIte] at hEq
          have hx_er := (Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left hxp
          have hmem : (⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mp hx_er).2⟩ : ↥(hs.Dcur.erase u : Set V)) ∈ Np jw := by
            change G.Adj x.1 y.1 at hxy; rw [hyp] at hxy
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩, hxy.symm⟩
          rw [hNp_jw] at hmem
          exact (Finset.mem_erase.mp hx_er).1 (congrArg Subtype.val (Finset.mem_singleton.mp hmem))
        · simp only [gS, hxp, hyp, ↓reduceDIte] at hEq
          exact hfB_prop ⟨x.1, _⟩ ⟨y.1, _⟩ hxy hEq
      · have hcard_gS : ∀ j : Fin b, (colorClass gS j).card = s := by
          intro j
          rw [← hfB_all_s j]
          by_cases hjj : j = jw
          · subst j
            refine Finset.card_bij
              (fun z _ => if hzp : z.1 = p then w_sub else ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left hzp)).2⟩)
              (fun z hz => by
                by_cases hzp : z.1 = p
                · simp only [hzp, ↓reduceDIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                · simp only [hzp, ↓reduceDIte]
                  have h1 := (Finset.mem_filter.mp hz).2; simp only [gS, hzp, ↓reduceDIte] at h1
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
              (fun z₁ _ z₂ _ h => by
                by_cases h1 : z₁.1 = p <;> by_cases h2 : z₂.1 = p
                · exact Subtype.ext (h1.trans h2.symm)
                · simp only [h1, h2, ↓reduceDIte] at h
                  exact False.elim ((Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp z₂.2)).resolve_left h2)).1 (congrArg Subtype.val h.symm))
                · simp only [h1, h2, ↓reduceDIte] at h
                  exact False.elim ((Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp z₁.2)).resolve_left h1)).1 (congrArg Subtype.val h))
                · simp only [h1, h2, ↓reduceDIte] at h; exact Subtype.ext (Subtype.mk.inj h))
              (fun z hz => by
                by_cases hzw : z = w_sub
                · subst hzw
                  exact ⟨⟨p, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [gS]⟩, by simp⟩
                · have hne_w : z.1 ≠ w := fun h => hzw (Subtype.ext h)
                  have hne_p : z.1 ≠ p := fun h => hp_not_Du (h ▸ Finset.mem_coe.mp z.2)
                  refine ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne_w, Finset.mem_coe.mp z.2⟩)))⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [gS, hne_p, ↓reduceDIte]; exact (Finset.mem_filter.mp hz).2⟩,
                    by simp [hne_p]⟩)
          · refine Finset.card_bij
              (fun z hz => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left
                (fun h => by have h1 := (Finset.mem_filter.mp hz).2; simp only [gS, h, ↓reduceDIte] at h1; exact hjj h1.symm))).2⟩)
              (fun z hz => by
                have hne : z.1 ≠ p := fun h => by have h1 := (Finset.mem_filter.mp hz).2; simp only [gS, h, ↓reduceDIte] at h1; exact hjj h1.symm
                have h1 := (Finset.mem_filter.mp hz).2; simp only [gS, hne, ↓reduceDIte] at h1
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
              (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
              (fun z hz => by
                have hne_w : z.1 ≠ w := fun h => hjj ((Finset.mem_filter.mp hz).2.symm.trans (by
                  have : z = w_sub := Subtype.ext h; rw [this]))
                have hne_p : z.1 ≠ p := fun h => hp_not_Du (h ▸ Finset.mem_coe.mp z.2)
                refine ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne_w, Finset.mem_coe.mp z.2⟩)))⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [gS, hne_p, ↓reduceDIte]; exact (Finset.mem_filter.mp hz).2⟩,
                  Subtype.ext rfl⟩)
        intro i j; change (colorClass gS i).card ≤ (colorClass gS j).card + 1; rw [hcard_gS i, hcard_gS j]; omega
    exact hfail (hs.insert_pair_into_H hnear hfail hpH huD hwD hw_ne.symm huw_nadj hu_solo hw_solo hp_immov hbal_star)
  -- Subcase B2: `∑ (Np j).card ∈ [b + 1, 2b - 1]`, so `p` is LARGE (`G.degree p ≥ r + 1`), and
  -- some class `j₁` has a UNIQUE neighbor `z` of `p` (`G.degree z < r`, so `z` has a free color)!
  push Not at hall1
  rcases hall1 with ⟨j_big, hj_big⟩
  have hsum_ge : b + 1 ≤ ∑ j : Fin b, (Np j).card := by
    have h2 : 2 ≤ (Np j_big).card := by have := hNp_pos j_big; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_big)]
    have hrest : b - 1 ≤ ∑ j ∈ Finset.univ.erase j_big, (Np j).card := by
      calc b - 1 = (Finset.univ.erase j_big).card := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        _ = ∑ _j ∈ Finset.univ.erase j_big, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun j _ => hNp_pos j)
    have hb_pos : 1 ≤ b := Fin.pos j_big
    omega
  have hex_j1 : ∃ j₁ : Fin b, (Np j₁).card = 1 := by
    by_contra hall2
    push Not at hall2
    have hge2 : ∀ j : Fin b, 2 ≤ (Np j).card := fun j => by have := hNp_pos j; have := hall2 j; omega
    have hge2b : 2 * b ≤ ∑ j : Fin b, (Np j).card := by
      calc 2 * b = ∑ _j : Fin b, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun j _ => hge2 j)
    omega
  rcases hex_j1 with ⟨j₁, hj₁⟩
  rcases Finset.card_eq_one.mp hj₁ with ⟨z_sub, hz_eq⟩
  have hz_mem : z_sub ∈ Np j₁ := by rw [hz_eq]; exact Finset.mem_singleton_self _
  have hz_col : fB z_sub = j₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hz_mem).1).2
  have hpz : G.Adj p z_sub.1 := (Finset.mem_filter.mp hz_mem).2
  -- Show `G.degree p ≥ r + 1`, hence `G.degree z_sub.1 ≤ r - 1`!
  have hdeg_p_ge : r + 1 ≤ G.degree p := by
    have hdeg_D_ge : b + 2 ≤ degIn G hs.Dcur p := by
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin b)) : Set (Fin b)) Np := by
        intro j₁' _ j₂' _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z h1 h2
        exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
      have hle : (Finset.univ.biUnion Np).card ≤ ((N_in G hs.Dcur p).erase u).card := by
        refine Finset.card_le_card_of_injOn (fun z => z.1)
          (fun z hz => by
            rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hz) with ⟨j, _, hzj⟩
            have h1 := Finset.mem_erase.mp (Finset.mem_coe.mp z.2)
            exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h1.1, mem_N_in.mpr ⟨(Finset.mem_filter.mp hzj).2, h1.2⟩⟩))
          (fun _ _ _ _ h => Subtype.ext h)
      rw [Finset.card_biUnion hdisj] at hle
      have hu_in : u ∈ N_in G hs.Dcur p := mem_N_in.mpr ⟨hp_adj_u.symm, huD⟩
      have h1 := Finset.card_erase_add_one hu_in
      unfold degIn; omega
    have hdeg_other : accCount G c₀ iS - 1 ≤ degIn G (otherAcc G c₀ iS H) p := by
      have hdisj : Set.PairwiseDisjoint (((accClasses G c₀ iS).erase H) : Set (Fin r))
          (fun Y => N_in G (colorClass c₀ Y) p) := by
        intro Y₁ _ Y₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z h1 h2
        exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans
          (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
      have hsub : ((accClasses G c₀ iS).erase H).biUnion (fun Y => N_in G (colorClass c₀ Y) p) ⊆
          N_in G (otherAcc G c₀ iS H) p := by
        intro z hz; rcases Finset.mem_biUnion.mp hz with ⟨Y, hY, hzY⟩
        exact mem_N_in.mpr ⟨(mem_N_in.mp hzY).1,
          mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (mem_N_in.mp hzY).2).2.symm ▸ hY)⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_biUnion hdisj] at hc
      have hge : ((accClasses G c₀ iS).erase H).card ≤ ∑ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) p).card := by
        calc ((accClasses G c₀ iS).erase H).card = ∑ _Y ∈ (accClasses G c₀ iS).erase H, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
              rcases hp_immov Y hY with ⟨z, hzY, hzp⟩
              exact Finset.card_pos.mpr ⟨z, mem_N_in.mpr ⟨hzp, hzY⟩⟩)
      have her : ((accClasses G c₀ iS).erase H).card = accCount G c₀ iS - 1 := by rw [Finset.card_erase_of_mem hHacc]; rfl
      unfold degIn; omega
    have hdisj_OD : Disjoint (otherAcc G c₀ iS H) hs.Dcur :=
      Finset.disjoint_of_subset_left Finset.subset_union_left
        (by rw [← Acur, hs.Acur_eq_compl_Dcur]; exact Finset.sdiff_disjoint)
    have hsum : degIn G (otherAcc G c₀ iS H) p + degIn G hs.Dcur p ≤ G.degree p := by
      have h1 : Disjoint (N_in G (otherAcc G c₀ iS H) p) (N_in G hs.Dcur p) :=
        Finset.disjoint_left.mpr (fun z h1 h2 => Finset.disjoint_left.mp hdisj_OD (mem_N_in.mp h1).2 (mem_N_in.mp h2).2)
      have h2 : N_in G (otherAcc G c₀ iS H) p ∪ N_in G hs.Dcur p ⊆ G.neighborFinset p := by
        intro z hz; rcases Finset.mem_union.mp hz with h | h <;> exact (G.mem_neighborFinset p z).mpr (mem_N_in.mp h).1
      have hc := Finset.card_le_card h2
      rw [Finset.card_union_of_disjoint h1, SimpleGraph.card_neighborFinset_eq_degree] at hc; exact hc
    have hr := accCount_add_inaccCount G c₀ iS; have ha := accCount_pos G c₀ iS; omega
  have hdeg_z_lt : G.degree z_sub.1 < r := by have := hore p z_sub.1 hpz; omega
  -- If `z_sub.1 = w`, `w` already misses `H' = insert u (Hcur.erase p)`! Wait: more generally, in the
  -- `(r)`-coloring `c_mid` of `V \ {z_sub.1}` where `p` replaced `z_sub.1` in `eB j₁` and `u` replaced `p` in `H`,
  -- `z_sub.1` has degree `< r`, so there is a FREE color `k_free : Fin r` missed by `z_sub.1`!
  let c_mid : V → Fin r := fun x =>
    if hx_p : x = p then (eB j₁).1
    else if hx_u : x = u then H
    else if hx_D : x ∈ hs.Dcur.erase u then (eB (fB ⟨x, Finset.mem_coe.mpr hx_D⟩)).1
    else hs.fAcc ⟨x, Finset.mem_coe.mpr (by
      rw [hs.Acur_eq_compl_Dcur]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hx_D (Finset.mem_erase.mpr ⟨hx_u, h⟩)⟩)⟩
  have hex_free : ∃ k_free : Fin r, ∀ y : V, y ≠ z_sub.1 → G.Adj z_sub.1 y → c_mid y ≠ k_free := by
    by_contra hall
    push Not at hall
    have hsurj : Finset.univ ⊆ (G.neighborFinset z_sub.1).image c_mid := by
      intro k _
      rcases hall k with ⟨y, _, hyadj, hyk⟩
      exact Finset.mem_image.mpr ⟨y, (G.mem_neighborFinset z_sub.1 y).mpr hyadj, hyk⟩
    have hle := Finset.card_le_card hsurj
    have him := Finset.card_image_le (f := c_mid) (s := G.neighborFinset z_sub.1)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    rw [SimpleGraph.card_neighborFinset_eq_degree] at him
    omega
  rcases hex_free with ⟨k_free, hk_free⟩
  -- Note `k_free ≠ (eB j₁).1` since `G.Adj z_sub.1 p` and `c_mid p = (eB j₁).1`!
  have hzp_ne : p ≠ z_sub.1 := hpz.ne
  have hk_ne_j1 : k_free ≠ (eB j₁).1 := by
    intro h; exact hk_free p hzp_ne hpz.symm (by simp [c_mid, h])
  by_cases hk_acc : k_free ∈ accClasses G c₀ iS
  · -- Free ACCESSIBLE color `k_free`: put `z_sub.1` in `k_free` (`k_free` has size `s + 1` or `s` if `k_free = iS`),
    -- and shift along `k_free → ... → iS` using `acc_reach_iS_of_swap` → equal `r`-coloring!
    -- Wait: construct `c_tmp : V → Fin r` with `c_tmp z_sub.1 = (eB j₁).1` first (only to extract the
    -- `acc_reach_iS_of_swap` path on `accClasses`, which ONLY depends on `accClasses` colors!).
    -- Even cleaner: `c_mid` restricted to `V \ {z_sub.1}` is ALREADY proper and agrees with `c₀` on `acc₀.erase H`
    -- and has `H` = `insert u (Hcur.erase p)`!
    -- Apply `acc_reach_iS_of_swap` to `c_mid` (since `c_mid z_sub.1 = (eB j₁).1 ∉ acc₀`, `z_sub.1` isn't in any `acc₀` fiber of `c_mid`!):
    have hz_in_Du : z_sub.1 ∈ hs.Dcur.erase u := Finset.mem_coe.mp z_sub.2
    have hzu_ne : z_sub.1 ≠ u := (Finset.mem_erase.mp hz_in_Du).1
    have hcmid_z : c_mid z_sub.1 = (eB j₁).1 := by
      simp only [c_mid, hzp_ne.symm, hzu_ne, hz_in_Du, ↓reduceDIte]
      exact congrArg (fun j => (eB j).1) hz_col
    have hcmid_other : ∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_mid Y = colorClass c₀ Y := by
      intro Y hY; ext x; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxp : x = p
      · subst x; simp only [c_mid, ↓reduceDIte]
        refine ⟨fun h => False.elim ((Finset.mem_sdiff.mp (eB j₁).2).2 (h ▸ (Finset.mem_erase.mp hY).2)), fun hxY => ?_⟩
        have h1 := ((hs.fAcc_fiber_other hY p).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxY⟩)).2
        simp only [fAcc, hpH, ↓reduceIte] at h1; exact False.elim ((Finset.mem_erase.mp hY).1 h1.symm)
      · by_cases hxu : x = u
        · subst x; simp only [c_mid, hxp, ↓reduceDIte]
          exact ⟨fun h => False.elim ((Finset.mem_erase.mp hY).1 h.symm),
            fun hxY => False.elim (hu_not_A ((hs.fAcc_fiber_other hY u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxY⟩)).1)⟩
        · by_cases hxD : x ∈ hs.Dcur.erase u
          · simp only [c_mid, hxp, hxu, hxD, ↓reduceDIte]
            refine ⟨fun h => False.elim ((Finset.mem_sdiff.mp (eB _).2).2 (h ▸ (Finset.mem_erase.mp hY).2)), fun hxY => ?_⟩
            have hxA := ((hs.fAcc_fiber_other hY x).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxY⟩)).1
            rw [hs.Acur_eq_compl_Dcur] at hxA
            exact False.elim ((Finset.mem_sdiff.mp hxA).2 (Finset.mem_erase.mp hxD).2)
          · simp only [c_mid, hxp, hxu, hxD, ↓reduceDIte]
            exact ⟨fun h => (Finset.mem_filter.mp ((hs.fAcc_fiber_other hY x).mp ⟨_, h⟩)).2,
              fun h => ((hs.fAcc_fiber_other hY x).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).2⟩
    have hcmid_H : colorClass c_mid H = insert u (hs.Hcur.erase p) := by
      ext x; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      by_cases hxp : x = p
      · subst x; simp only [c_mid, ↓reduceDIte]
        exact ⟨fun h => False.elim ((Finset.mem_sdiff.mp (eB j₁).2).2 (h ▸ hHacc)),
          fun h => False.elim (by rcases h with h1 | ⟨h2, _⟩; exact hu_not_A (h1 ▸ Finset.mem_union.mpr (Or.inr hpH)); exact h2 rfl)⟩
      · by_cases hxu : x = u
        · subst x; simp [c_mid, hxp]
        · by_cases hxD : x ∈ hs.Dcur.erase u
          · simp only [c_mid, hxp, hxu, hxD, ↓reduceDIte]
            refine ⟨fun h => False.elim ((Finset.mem_sdiff.mp (eB _).2).2 (h ▸ hHacc)), fun h => False.elim ?_⟩
            rcases h with h1 | ⟨_, hxH⟩
            · exact h1
            · have hxA : x ∈ hs.Acur := Finset.mem_union.mpr (Or.inr hxH)
              rw [hs.Acur_eq_compl_Dcur] at hxA; exact (Finset.mem_sdiff.mp hxA).2 (Finset.mem_erase.mp hxD).2
          · simp only [c_mid, hxp, hxu, hxD, ↓reduceDIte, ne_eq, not_false_eq_true, true_and, false_or]
            exact ⟨fun h => (hs.fAcc_fiber_H x).mp ⟨_, h⟩, fun hxH => ((hs.fAcc_fiber_H x).mpr hxH).2⟩
    -- Build balanced `b`-coloring of `Dstar_z := insert p ((hs.Dcur.erase u).erase z_sub.1)` and shift `k_free → iS` on `A_z`!
    let Dstar_z : Finset V := insert p ((hs.Dcur.erase u).erase z_sub.1)
    let gSz : ↥(Dstar_z : Set V) → Fin b := fun x =>
      if hxp : x.1 = p then j₁
      else fB ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left hxp)).2⟩
    have hbal_z : EquitablyColorableFin (G.induce (Dstar_z : Set V)) b := by
      refine ⟨gSz, ?_, ?_⟩
      · intro x y hxy hEq
        by_cases hxp : x.1 = p <;> by_cases hyp : y.1 = p
        · exact hxy.ne (Subtype.ext (hxp.trans hyp.symm))
        · simp only [gSz, hxp, hyp, ↓reduceDIte] at hEq
          have hy_er := (Finset.mem_insert.mp (Finset.mem_coe.mp y.2)).resolve_left hyp
          have hmem : (⟨y.1, Finset.mem_coe.mpr (Finset.mem_erase.mp hy_er).2⟩ : ↥(hs.Dcur.erase u : Set V)) ∈ Np j₁ := by
            change G.Adj x.1 y.1 at hxy; rw [hxp] at hxy
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩, hxy⟩
          rw [hz_eq] at hmem
          exact (Finset.mem_erase.mp hy_er).1 (congrArg Subtype.val (Finset.mem_singleton.mp hmem))
        · simp only [gSz, hxp, hyp, ↓reduceDIte] at hEq
          have hx_er := (Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left hxp
          have hmem : (⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mp hx_er).2⟩ : ↥(hs.Dcur.erase u : Set V)) ∈ Np j₁ := by
            change G.Adj x.1 y.1 at hxy; rw [hyp] at hxy
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩, hxy.symm⟩
          rw [hz_eq] at hmem
          exact (Finset.mem_erase.mp hx_er).1 (congrArg Subtype.val (Finset.mem_singleton.mp hmem))
        · simp only [gSz, hxp, hyp, ↓reduceDIte] at hEq
          exact hfB_prop ⟨x.1, _⟩ ⟨y.1, _⟩ hxy hEq
      · have hcard_gSz : ∀ j : Fin b, (colorClass gSz j).card = s := by
          intro j; rw [← hfB_all_s j]
          by_cases hjj : j = j₁
          · subst j
            refine Finset.card_bij
              (fun x _ => if hxp : x.1 = p then z_sub else ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left hxp)).2⟩)
              (fun x hx => by
                by_cases hxp : x.1 = p
                · simp only [hxp, ↓reduceDIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_col⟩
                · simp only [hxp, ↓reduceDIte]
                  have h1 := (Finset.mem_filter.mp hx).2; simp only [gSz, hxp, ↓reduceDIte] at h1
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
              (fun x₁ _ x₂ _ h => by
                by_cases h1 : x₁.1 = p <;> by_cases h2 : x₂.1 = p
                · exact Subtype.ext (h1.trans h2.symm)
                · simp only [h1, h2, ↓reduceDIte] at h
                  exact False.elim ((Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp x₂.2)).resolve_left h2)).1 (congrArg Subtype.val h.symm))
                · simp only [h1, h2, ↓reduceDIte] at h
                  exact False.elim ((Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp x₁.2)).resolve_left h1)).1 (congrArg Subtype.val h))
                · simp only [h1, h2, ↓reduceDIte] at h; exact Subtype.ext (Subtype.mk.inj h))
              (fun x hx => by
                by_cases hxz : x = z_sub
                · subst hxz
                  exact ⟨⟨p, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [gSz]⟩, by simp⟩
                · have hne_z : x.1 ≠ z_sub.1 := fun h => hxz (Subtype.ext h)
                  have hne_p : x.1 ≠ p := fun h => hp_not_Du (h ▸ Finset.mem_coe.mp x.2)
                  refine ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne_z, Finset.mem_coe.mp x.2⟩)))⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [gSz, hne_p, ↓reduceDIte]; exact (Finset.mem_filter.mp hx).2⟩,
                    by simp [hne_p]⟩)
          · refine Finset.card_bij
              (fun x hx => ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mp ((Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left
                (fun h => by have h1 := (Finset.mem_filter.mp hx).2; simp only [gSz, h, ↓reduceDIte] at h1; exact hjj h1.symm))).2⟩)
              (fun x hx => by
                have hne : x.1 ≠ p := fun h => by have h1 := (Finset.mem_filter.mp hx).2; simp only [gSz, h, ↓reduceDIte] at h1; exact hjj h1.symm
                have h1 := (Finset.mem_filter.mp hx).2; simp only [gSz, hne, ↓reduceDIte] at h1
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
              (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
              (fun x hx => by
                have hne_z : x.1 ≠ z_sub.1 := fun h => hjj ((Finset.mem_filter.mp hx).2.symm.trans (by
                  have : x = z_sub := Subtype.ext h; rw [this, hz_col]))
                have hne_p : x.1 ≠ p := fun h => hp_not_Du (h ▸ Finset.mem_coe.mp x.2)
                refine ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne_z, Finset.mem_coe.mp x.2⟩)))⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [gSz, hne_p, ↓reduceDIte]; exact (Finset.mem_filter.mp hx).2⟩,
                  Subtype.ext rfl⟩)
        intro i j; change (colorClass gSz i).card ≤ (colorClass gSz j).card + 1; rw [hcard_gSz i, hcard_gSz j]; omega
    -- Now shift `k_free → ... → iS` in `c_mid` on `A_base := insert u (hs.Acur.erase p)`!
    let A_base : Finset V := insert u (hs.Acur.erase p)
    have hA_base_eq : A_base = (Finset.univ \ Dstar_z).erase z_sub.1 := by
      dsimp only [A_base]; rw [hs.Acur_eq_compl_Dcur]
      ext x; simp only [Dstar_z, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hxz : x = z_sub.1
      · subst x; simp [hzu_ne, (Finset.mem_erase.mp hz_in_Du).2]
      · by_cases hxp : x = p
        · subst x
          have hpu : p ≠ u := fun h => hu_not_A (h ▸ Finset.mem_union.mpr (Or.inr hpH))
          simp [hxz, hpu]
        · by_cases hxu : x = u
          · subst x; simp [hxz, hxp]
          · simp [hxz, hxp, hxu]
    have hcmid_prop_base : IsProper (G.induce (A_base : Set V)) (fun x : ↥(A_base : Set V) => c_mid x.1) := by
      intro x y hxy hEq
      have hx_not_p : x.1 ≠ p := by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with h1 | h2
        · exact fun h => hu_not_A ((h1.symm.trans h) ▸ Finset.mem_union.mpr (Or.inr hpH))
        · exact (Finset.mem_erase.mp h2).1
      have hy_not_p : y.1 ≠ p := by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp y.2) with h1 | h2
        · exact fun h => hu_not_A ((h1.symm.trans h) ▸ Finset.mem_union.mpr (Or.inr hpH))
        · exact (Finset.mem_erase.mp h2).1
      have hx_not_Du : x.1 ∉ hs.Dcur.erase u := by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with h1 | h2
        · exact fun h => (Finset.mem_erase.mp h).1 h1
        · have hxA := (Finset.mem_erase.mp h2).2; rw [hs.Acur_eq_compl_Dcur] at hxA
          exact fun h => (Finset.mem_sdiff.mp hxA).2 (Finset.mem_erase.mp h).2
      have hy_not_Du : y.1 ∉ hs.Dcur.erase u := by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp y.2) with h1 | h2
        · exact fun h => (Finset.mem_erase.mp h).1 h1
        · have hyA := (Finset.mem_erase.mp h2).2; rw [hs.Acur_eq_compl_Dcur] at hyA
          exact fun h => (Finset.mem_sdiff.mp hyA).2 (Finset.mem_erase.mp h).2
      by_cases hxu : x.1 = u <;> by_cases hyu : y.1 = u
      · exact hxy.ne (Subtype.ext (hxu.trans hyu.symm))
      · have hup : u ≠ p := hxu ▸ hx_not_p
        simp only [c_mid, hy_not_p, hxu, hup, hyu, hy_not_Du, ↓reduceDIte] at hEq
        have hyH : y.1 ∈ hs.Hcur := (hs.fAcc_fiber_H y.1).mp ⟨_, hEq.symm⟩
        change G.Adj x.1 y.1 at hxy; rw [hxu] at hxy
        exact hu_miss_Her y.1 (Finset.mem_erase.mpr ⟨hy_not_p, hyH⟩) hxy
      · have hup : u ≠ p := hyu ▸ hy_not_p
        simp only [c_mid, hx_not_p, hxu, hyu, hup, hx_not_Du, ↓reduceDIte] at hEq
        have hxH : x.1 ∈ hs.Hcur := (hs.fAcc_fiber_H x.1).mp ⟨_, hEq⟩
        change G.Adj x.1 y.1 at hxy; rw [hyu] at hxy
        exact hu_miss_Her x.1 (Finset.mem_erase.mpr ⟨hx_not_p, hxH⟩) hxy.symm
      · simp only [c_mid, hx_not_p, hy_not_p, hxu, hyu, hx_not_Du, hy_not_Du, ↓reduceDIte] at hEq
        exact hs.fAcc_proper hnear.2.1 ⟨x.1, _⟩ ⟨y.1, _⟩ hxy hEq
    have hcmid_base_mem : ∀ U ∈ accClasses G c₀ iS, ∀ x : V,
        (∃ h : x ∈ A_base, c_mid x = U) ↔ x ∈ colorClass c_mid U := by
      intro U hU x; constructor
      · rintro ⟨_, hxU⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU⟩
      · intro hxU
        have hcx : c_mid x = U := (Finset.mem_filter.mp hxU).2
        refine ⟨?_, hcx⟩
        rw [hA_base_eq, Finset.mem_erase, Finset.mem_sdiff]
        refine ⟨fun h => (Finset.mem_sdiff.mp (eB j₁).2).2 (hcmid_z ▸ h ▸ hcx ▸ hU), Finset.mem_univ _, fun hxD => ?_⟩
        rcases Finset.mem_insert.mp hxD with rfl | hxEr
        · simp only [c_mid, ↓reduceDIte] at hcx; exact (Finset.mem_sdiff.mp (eB j₁).2).2 (hcx ▸ hU)
        · have hxDu := (Finset.mem_erase.mp hxEr).2
          have hxp : x ≠ p := fun h => hp_not_Du (h ▸ hxDu)
          have hxu : x ≠ u := (Finset.mem_erase.mp hxDu).1
          simp only [c_mid, hxp, hxu, hxDu, ↓reduceDIte] at hcx
          exact (Finset.mem_sdiff.mp (eB _).2).2 (hcx ▸ hU)
    have hreach_k : ReachesIn G c_mid (accClasses G c₀ iS) k_free iS :=
      hs.acc_reach_iS_of_swap hpH hp_immov hu_miss_wit hcmid_other hcmid_H k_free hk_acc
    obtain ⟨q, hq_nd, hq_mem, hq_head, hq_last, hq_ch⟩ := exists_simple_path_of_reachesIn hreach_k
    have hq_ch_base : q.IsChain (MoveArc (G.induce (A_base : Set V)) (fun x => c_mid x.1)) := by
      have haux : ∀ l : List (Fin r), (∀ K ∈ l, K ∈ accClasses G c₀ iS) → l.IsChain (MoveArc G c_mid) →
          l.IsChain (MoveArc (G.induce (A_base : Set V)) (fun x => c_mid x.1)) := by
        intro l hl hch; induction l with
        | nil => simp
        | cons a t ih =>
          cases t with
          | nil => simp
          | cons b' rest =>
            rw [List.isChain_cons_cons] at hch ⊢
            refine ⟨?_, ih (fun K hK => hl K (List.mem_cons_of_mem a hK)) hch.2⟩
            rcases hch.1 with ⟨w', hab', hcw', hmiss'⟩
            have haA := hl a (by simp); have hbA := hl b' (by simp)
            rcases (hcmid_base_mem a haA w').mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw'⟩) with ⟨hw'A, hcw'A⟩
            exact ⟨⟨w', Finset.mem_coe.mpr hw'A⟩, hab', hcw'A, fun y hy hadj =>
              hmiss' y.1 ((hcmid_base_mem b' hbA y.1).mp ⟨Finset.mem_coe.mp y.2, (Finset.mem_filter.mp hy).2⟩) hadj⟩
      exact haux q hq_mem hq_ch
    obtain ⟨fA_base, hfA_prop, hfA_sub_k, _, _, hfA_moved, hfA_eq, hfA_sizes⟩ :=
      shift_simple_path_keep_last hcmid_prop_base hq_nd hq_head hq_last hq_ch_base
    have hcard_base : ∀ U ∈ accClasses G c₀ iS,
        (Finset.univ.filter (fun x : ↥(A_base : Set V) => c_mid x.1 = U)).card = (colorClass c₀ U).card := by
      intro U hU
      have h1 : (Finset.univ.filter (fun x : ↥(A_base : Set V) => c_mid x.1 = U)).card = (colorClass c_mid U).card :=
        Finset.card_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => by
            rcases (hcmid_base_mem U hU x).mpr hx with ⟨hxA, hcx⟩
            exact ⟨⟨x, Finset.mem_coe.mpr hxA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩, rfl⟩)
      rw [h1]
      by_cases hUH : U = H
      · subst U; rw [hcmid_H, Finset.card_insert_of_notMem (fun h => hu_not_A (Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mp h).2)))]
        have := Finset.card_erase_add_one hpH; have := hs.card_Hcur; omega
      · rw [hcmid_other U (Finset.mem_erase.mpr ⟨hUH, hU⟩)]
    have hz_in_compl : z_sub.1 ∈ Finset.univ \ Dstar_z := by
      rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun h => ?_⟩
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hzp_ne h1.symm
      · exact (Finset.mem_erase.mp h2).1 rfl
    have hcard_Dstar_z : Dstar_z.card = b * s := by
      have hp_not_er : p ∉ (hs.Dcur.erase u).erase z_sub.1 := fun h => hp_not_Du (Finset.mem_erase.mp h).2
      rw [Finset.card_insert_of_notMem hp_not_er]
      have := Finset.card_erase_add_one hz_in_Du; omega
    let fA : ↥(Finset.univ \ Dstar_z : Finset V) → Fin r := fun x =>
      if hxz : x.1 = z_sub.1 then k_free
      else fA_base ⟨x.1, Finset.mem_coe.mpr (by rw [hA_base_eq]; exact Finset.mem_erase.mpr ⟨hxz, Finset.mem_coe.mp x.2⟩)⟩
    apply hfail
    refine equal_coloring_of_split hcard_Dstar_z hbal_z fA ?_ ?_ ?_
    · intro x y hxy hEq
      by_cases hxz : x.1 = z_sub.1 <;> by_cases hyz : y.1 = z_sub.1
      · exact hxy.ne (Subtype.ext (hxz.trans hyz.symm))
      · simp only [fA, hxz, hyz, ↓reduceDIte] at hEq
        change G.Adj x.1 y.1 at hxy; rw [hxz] at hxy
        exact hk_free y.1 hyz hxy (Finset.mem_filter.mp (hfA_sub_k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩))).2
      · simp only [fA, hxz, hyz, ↓reduceDIte] at hEq
        change G.Adj x.1 y.1 at hxy; rw [hyz] at hxy
        exact hk_free x.1 hxz hxy.symm (Finset.mem_filter.mp (hfA_sub_k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩))).2
      · simp only [fA, hxz, hyz, ↓reduceDIte] at hEq
        exact hfA_prop ⟨x.1, _⟩ ⟨y.1, _⟩ hxy hEq
    · intro x
      by_cases hxz : x.1 = z_sub.1
      · simp only [fA, hxz, ↓reduceDIte]; exact hk_acc
      · simp only [fA, hxz, ↓reduceDIte]
        let x' : ↥(A_base : Set V) := ⟨x.1, Finset.mem_coe.mpr (by rw [hA_base_eq]; exact Finset.mem_erase.mpr ⟨hxz, Finset.mem_coe.mp x.2⟩)⟩
        by_cases hchg : fA_base x' = c_mid x'.1
        · rw [hchg]
          by_cases hxu : x'.1 = u
          · have hup : u ≠ p := fun h => hu_not_A (h ▸ Finset.mem_union.mpr (Or.inr hpH))
            simp only [c_mid, hxu, hup, ↓reduceDIte]; exact hHacc
          · have hxp : x'.1 ≠ p := fun h => (Finset.mem_sdiff.mp (Finset.mem_coe.mp x.2)).2 (h ▸ Finset.mem_insert_self _ _)
            have hxDu : x'.1 ∉ hs.Dcur.erase u := fun h => (Finset.mem_sdiff.mp (Finset.mem_coe.mp x.2)).2
              (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hxz, h⟩)))
            simp only [c_mid, hxp, hxu, hxDu, ↓reduceDIte]; exact hs.fAcc_mem_acc _
        · exact hq_mem _ (hfA_moved x' hchg).2.2
    · intro U hU
      have hUL : U ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hU)
      by_cases hUk : U = k_free
      · subst U
        let z' : ↥(Finset.univ \ Dstar_z : Finset V) := ⟨z_sub.1, Finset.mem_coe.mpr hz_in_compl⟩
        have hz'_mem : z' ∈ Finset.univ.filter (fun x => fA x = k_free) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fA, z']⟩
        have hbij : ((Finset.univ.filter (fun x => fA x = k_free)).erase z').card =
            (Finset.univ.filter (fun x : ↥(A_base : Set V) => fA_base x = k_free)).card := by
          refine Finset.card_bij
            (fun x hx => ⟨x.1, Finset.mem_coe.mpr (by rw [hA_base_eq]; exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h), Finset.mem_coe.mp x.2⟩)⟩)
            (fun x hx => by
              have hne : x.1 ≠ z_sub.1 := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
              have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2; simp only [fA, hne, ↓reduceDIte] at h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun x hx => by
              have hx_er : x.1 ∈ (Finset.univ \ Dstar_z).erase z_sub.1 := by
                let v₀ : V := x.1; have h1 : v₀ ∈ A_base := Finset.mem_coe.mp x.2; rwa [hA_base_eq] at h1
              have hne : x.1 ≠ z_sub.1 := (Finset.mem_erase.mp hx_er).1
              have hxC : x.1 ∈ Finset.univ \ Dstar_z := (Finset.mem_erase.mp hx_er).2
              refine ⟨⟨x.1, Finset.mem_coe.mpr hxC⟩,
                Finset.mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [fA, hne, ↓reduceDIte]; exact (Finset.mem_filter.mp hx).2⟩⟩,
                Subtype.ext rfl⟩)
        have h1 := Finset.card_erase_add_one hz'_mem
        have h2 : (Finset.univ.filter (fun x : ↥(A_base : Set V) => fA_base x = k_free)).card + 1 = s := by
          by_cases hkS : k_free = iS
          · subst k_free; rw [hfA_eq rfl, hcard_base iS hk_acc]; exact hnear.2.2.1
          · have h3 := (hfA_sizes hkS).1; unfold colorClass at h3
            rw [hcard_base k_free hk_acc, hnear.2.2.2.2 k_free hkS hUL] at h3; exact h3
        omega
      · have hbij : (Finset.univ.filter (fun x : ↥(Finset.univ \ Dstar_z : Finset V) => fA x = U)).card =
            (Finset.univ.filter (fun x : ↥(A_base : Set V) => fA_base x = U)).card := by
          refine Finset.card_bij
            (fun x hx => ⟨x.1, Finset.mem_coe.mpr (by
              rw [hA_base_eq]; refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_coe.mp x.2⟩
              have h1 := (Finset.mem_filter.mp hx).2; simp only [fA, h, ↓reduceDIte] at h1; exact hUk h1.symm)⟩)
            (fun x hx => by
              have hne : x.1 ≠ z_sub.1 := fun h => by
                have h1 := (Finset.mem_filter.mp hx).2; simp only [fA, h, ↓reduceDIte] at h1; exact hUk h1.symm
              have h1 := (Finset.mem_filter.mp hx).2; simp only [fA, hne, ↓reduceDIte] at h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun x hx => by
              have hx_er : x.1 ∈ (Finset.univ \ Dstar_z).erase z_sub.1 := by
                let v₀ : V := x.1; have h1 : v₀ ∈ A_base := Finset.mem_coe.mp x.2; rwa [hA_base_eq] at h1
              have hne : x.1 ≠ z_sub.1 := (Finset.mem_erase.mp hx_er).1
              have hxC : x.1 ∈ Finset.univ \ Dstar_z := (Finset.mem_erase.mp hx_er).2
              refine ⟨⟨x.1, Finset.mem_coe.mpr hxC⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [fA, hne, ↓reduceDIte]; exact (Finset.mem_filter.mp hx).2⟩,
                Subtype.ext rfl⟩)
        rw [hbij]
        by_cases hUS : U = iS
        · subst U; have h3 := (hfA_sizes (Ne.symm hUk)).2.1; unfold colorClass at h3
          rw [h3, hcard_base iS hU, hnear.2.2.1]
        · by_cases hkS : k_free = iS
          · subst k_free; rw [hfA_eq rfl, hcard_base U hU, hnear.2.2.2.2 U hUS hUL]
          · have h3 := (hfA_sizes hkS).2.2 U hUk hUS; unfold colorClass at h3
            rw [h3, hcard_base U hU, hnear.2.2.2.2 U hUS hUL]
  · -- Free INACCESSIBLE color `k_free = (eB j₂).1` (`j₂ ≠ j₁`): put `z_sub.1` in `j₂` and `p` in `j₁`,
    -- giving a near coloring with surplus at `j₂` and `w` still in `D'` — contradicts `hbuild_near`!
    have hk_inacc : k_free ∈ inaccClasses G c₀ iS := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk_acc⟩
    let j₂ : Fin b := eB.symm ⟨k_free, hk_inacc⟩
    have hj₂_eq : (eB j₂).1 = k_free := congrArg Subtype.val (eB.apply_symm_apply ⟨k_free, hk_inacc⟩)
    have hj21_ne : j₂ ≠ j₁ := fun h => hk_ne_j1 (by rw [← hj₂_eq, h])
    let D' : Finset V := insert p (hs.Dcur.erase u)
    let gD : ↥(D' : Set V) → Fin b := fun x =>
      if hxp : x.1 = p then j₁
      else if hxz : x.1 = z_sub.1 then j₂
      else fB ⟨x.1, Finset.mem_coe.mpr ((Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left hxp)⟩
    refine hbuild_near gD j₂ ?_ ?_ ?_
    · intro x y hxy hEq
      have hcase : ∀ a b' : ↥(D' : Set V), G.Adj a.1 b'.1 → gD a = gD b' → (a.1 = p ∨ a.1 = z_sub.1) → False := by
        intro a b' hab hEq' ha
        rcases ha with hap | haz
        · have hbp : b'.1 ≠ p := fun h => hab.ne (hap.trans h.symm)
          simp only [gD, hap, hbp, ↓reduceDIte] at hEq'
          by_cases hbz : b'.1 = z_sub.1
          · simp only [hbz, ↓reduceDIte] at hEq'; exact hj21_ne hEq'.symm
          · simp only [hbz, ↓reduceDIte] at hEq'
            have hbDu := (Finset.mem_insert.mp (Finset.mem_coe.mp b'.2)).resolve_left hbp
            have hmem : (⟨b'.1, Finset.mem_coe.mpr hbDu⟩ : ↥(hs.Dcur.erase u : Set V)) ∈ Np j₁ :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq'.symm⟩, hap ▸ hab⟩
            rw [hz_eq] at hmem; exact hbz (congrArg Subtype.val (Finset.mem_singleton.mp hmem))
        · have hbz : b'.1 ≠ z_sub.1 := fun h => hab.ne (haz.trans h.symm)
          simp only [gD, haz, hzp_ne.symm, ↓reduceDIte] at hEq'
          by_cases hbp : b'.1 = p
          · simp only [hbp, ↓reduceDIte] at hEq'; exact hj21_ne hEq'
          · simp only [hbp, hbz, ↓reduceDIte] at hEq'
            have hbDu := (Finset.mem_insert.mp (Finset.mem_coe.mp b'.2)).resolve_left hbp
            have hbu : b'.1 ≠ u := (Finset.mem_erase.mp hbDu).1
            exact hk_free b'.1 hbz (haz ▸ hab) (by
              simp only [c_mid, hbp, hbu, hbDu, ↓reduceDIte]
              rw [← hEq', hj₂_eq])
      by_cases hx : x.1 = p ∨ x.1 = z_sub.1
      · exact hcase x y hxy hEq hx
      · by_cases hy : y.1 = p ∨ y.1 = z_sub.1
        · exact hcase y x hxy.symm hEq.symm hy
        · push Not at hx hy
          simp only [gD, hx.1, hx.2, hy.1, hy.2, ↓reduceDIte] at hEq
          exact hfB_prop ⟨x.1, _⟩ ⟨y.1, _⟩ hxy hEq
    · -- `colorClass gD j₂` has size `s + 1` (`z_sub` added to `fB`'s `j₂` class!)
      let z' : ↥(D' : Set V) := ⟨z_sub.1, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_coe.mp z_sub.2)))⟩
      have hz'_mem : z' ∈ colorClass gD j₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [gD, z', hzp_ne.symm]⟩
      have hbij : ((colorClass gD j₂).erase z').card = (colorClass fB j₂).card := by
        refine Finset.card_bij
          (fun x hx => ⟨x.1, Finset.mem_coe.mpr ((Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left (fun h => by
            have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2; simp only [gD, h, ↓reduceDIte] at h1; exact hj21_ne h1.symm))⟩)
          (fun x hx => by
            have hne_z : x.1 ≠ z_sub.1 := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
            have hne_p : x.1 ≠ p := fun h => by
              have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2; simp only [gD, h, ↓reduceDIte] at h1; exact hj21_ne h1.symm
            have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2; simp only [gD, hne_p, hne_z, ↓reduceDIte] at h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun x hx => by
            have hne_z : x.1 ≠ z_sub.1 := fun h => hj21_ne ((Finset.mem_filter.mp hx).2.symm.trans (by
              have : x = z_sub := Subtype.ext h; rw [this, hz_col]))
            have hne_p : x.1 ≠ p := fun h => hp_not_Du (h ▸ Finset.mem_coe.mp x.2)
            refine ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_coe.mp x.2)))⟩,
              Finset.mem_erase.mpr ⟨fun h => hne_z (congrArg (fun t : ↥(D' : Set V) => t.1) h),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [gD, hne_p, hne_z, ↓reduceDIte]; exact (Finset.mem_filter.mp hx).2⟩⟩,
              Subtype.ext rfl⟩)
      have h1 := Finset.card_erase_add_one hz'_mem; rw [hbij, hfB_all_s j₂] at h1; omega
    · intro j hj
      rw [← hfB_all_s j]
      by_cases hjj : j = j₁
      · subst j
        refine Finset.card_bij
          (fun x _ => if hxp : x.1 = p then z_sub else ⟨x.1, Finset.mem_coe.mpr ((Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left hxp)⟩)
          (fun x hx => by
            by_cases hxp : x.1 = p
            · simp only [hxp, ↓reduceDIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_col⟩
            · have hxz : x.1 ≠ z_sub.1 := fun h => by
                have h1 := (Finset.mem_filter.mp hx).2; simp only [gD, h, hzp_ne.symm, ↓reduceDIte] at h1; exact hj21_ne h1
              simp only [hxp, ↓reduceDIte]
              have h1 := (Finset.mem_filter.mp hx).2; simp only [gD, hxp, hxz, ↓reduceDIte] at h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          (fun x₁ hx₁ x₂ hx₂ h => by
            by_cases h1 : x₁.1 = p <;> by_cases h2 : x₂.1 = p
            · exact Subtype.ext (h1.trans h2.symm)
            · simp only [h1, h2, ↓reduceDIte] at h
              have h2z : x₂.1 ≠ z_sub.1 := fun hz => by
                have h' := (Finset.mem_filter.mp hx₂).2; simp only [gD, hz, hzp_ne.symm, ↓reduceDIte] at h'; exact hj21_ne h'
              exact False.elim (h2z (congrArg Subtype.val h.symm))
            · simp only [h1, h2, ↓reduceDIte] at h
              have h1z : x₁.1 ≠ z_sub.1 := fun hz => by
                have h' := (Finset.mem_filter.mp hx₁).2; simp only [gD, hz, hzp_ne.symm, ↓reduceDIte] at h'; exact hj21_ne h'
              exact False.elim (h1z (congrArg Subtype.val h))
            · simp only [h1, h2, ↓reduceDIte] at h; exact Subtype.ext (Subtype.mk.inj h))
          (fun x hx => by
            by_cases hxz : x = z_sub
            · subst hxz; exact ⟨⟨p, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [gD]⟩, by simp⟩
            · have hne_z : x.1 ≠ z_sub.1 := fun h => hxz (Subtype.ext h)
              have hne_p : x.1 ≠ p := fun h => hp_not_Du (h ▸ Finset.mem_coe.mp x.2)
              refine ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_coe.mp x.2)))⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [gD, hne_p, hne_z, ↓reduceDIte]; exact (Finset.mem_filter.mp hx).2⟩,
                by simp [hne_p]⟩)
      · refine Finset.card_bij
          (fun x hx => ⟨x.1, Finset.mem_coe.mpr ((Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left (fun h => by
            have h1 := (Finset.mem_filter.mp hx).2; simp only [gD, h, ↓reduceDIte] at h1; exact hjj h1.symm))⟩)
          (fun x hx => by
            have hne_p : x.1 ≠ p := fun h => by have h1 := (Finset.mem_filter.mp hx).2; simp only [gD, h, ↓reduceDIte] at h1; exact hjj h1.symm
            have hne_z : x.1 ≠ z_sub.1 := fun h => by have h1 := (Finset.mem_filter.mp hx).2; simp only [gD, h, hzp_ne.symm, ↓reduceDIte] at h1; exact hj h1.symm
            have h1 := (Finset.mem_filter.mp hx).2; simp only [gD, hne_p, hne_z, ↓reduceDIte] at h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun x hx => by
            have hne_z : x.1 ≠ z_sub.1 := fun h => hjj ((Finset.mem_filter.mp hx).2.symm.trans (by
              have : x = z_sub := Subtype.ext h; rw [this, hz_col]))
            have hne_p : x.1 ≠ p := fun h => hp_not_Du (h ▸ Finset.mem_coe.mp x.2)
            refine ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_coe.mp x.2)))⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [gD, hne_p, hne_z, ↓reduceDIte]; exact (Finset.mem_filter.mp hx).2⟩,
              Subtype.ext rfl⟩)

/-- **Advance `HelperState` by ONE exchange `(u, p)`** (`u ∈ Dcur ∩ B₀` enters `H`, `p ∈ H₀ \ OutH`
enters `D`), preserving ALL `HelperState` invariants! -/
noncomputable def step (hs : HelperState G c₀ iS X H v he)
    (hmax : HasMaxAccess G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (hore : HasOreDegreeLe G (2 * r))
    {u p : V} (huB : u ∈ Bset G c₀ iS) (hu_notIn : u ∉ hs.InH)
    (hpH0 : p ∈ colorClass c₀ H) (hp_notOut : p ∉ hs.OutH)
    (hu_solo : N_in G hs.Hcur u = {p})
    (hu_deg : accCount G c₀ iS + 1 ≤ G.degree u)
    (hu_del : EquitablyColorableFin (G.induce (hs.Dcur.erase u : Set V)) (inaccCount G c₀ iS))
    (hu_solo_or_v : u = v ∨ ∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) u).card = 1) :
    HelperState G c₀ iS X H v he := by
  have huD : u ∈ hs.Dcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨huB, hu_notIn⟩))
  have hpH : p ∈ hs.Hcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hpH0, hp_notOut⟩))
  have hu_miss_wit : he.MissesTestedWitnesses u := by
    cases he with
    | terminal _ => trivial
    | onlyExit d =>
      intro U hU
      rcases d.hpath_test U hU with ⟨U_last, hU_last, hreach, w_last, hw_mem, hw_H0, hw_v, hw_ns⟩
      refine ⟨U_last, hU_last, hreach, w_last, hw_mem, hw_H0, hw_v, ?_, hw_ns⟩
      rcases hu_solo_or_v with rfl | hsolo_all
      · exact hw_v
      · intro hadj
        have h1 := hsolo_all U_last (d.h𝒰_sub hU_last)
        have hw_in : w_last ∈ N_in G (colorClass c₀ U_last) u := mem_N_in.mpr ⟨hadj.symm, hw_mem⟩
        rcases Finset.card_eq_one.mp h1 with ⟨y, hy⟩
        have hwy : w_last = y := Finset.mem_singleton.mp (hy ▸ hw_in)
        exact hw_ns u huB (by rwa [hwy])
  have hp_immov := hs.solo_immovable_at_H hmax.1 hfail hpH huD hu_solo hu_del hu_miss_wit
  have hsolo_adj : ∀ {w : V}, w ∈ hs.Dcur → w ≠ u → N_in G hs.Hcur w = {p} → G.Adj u w :=
    fun hwD hw_ne hw_solo => hs.solo_adj_at_H hmax hfail hore hpH huD hu_solo hu_deg hu_del hu_miss_wit hwD hw_ne hw_solo
  have hup_adj : G.Adj u p := (mem_N_in.mp (show p ∈ N_in G hs.Hcur u by rw [hu_solo]; exact Finset.mem_singleton_self p)).1
  have hu_miss_Her : ∀ z ∈ hs.Hcur.erase p, ¬ G.Adj u z := fun z hz hadj => by
    have h1 : z ∈ N_in G hs.Hcur u := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hz).2⟩
    rw [hu_solo] at h1; exact (Finset.mem_erase.mp hz).1 (Finset.mem_singleton.mp h1)
  have hH'_eq : (colorClass c₀ H \ insert p hs.OutH) ∪ insert u hs.InH = insert u (hs.Hcur.erase p) := by
    have hdisj := disj_H0_B0 (G := G) he.hH_acc
    ext z; simp only [Hcur, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    by_cases hzu : z = u
    · subst z; simp
    · by_cases hzp : z = p
      · subst z
        have hp_nIn : p ∉ hs.InH := fun h => Finset.disjoint_left.mp hdisj hpH0 (hs.hIn_sub h)
        simp [hzu, hp_nIn]
      · simp [hzu, hzp]
  have hD'_eq : (Bset G c₀ iS \ insert u hs.InH) ∪ insert p hs.OutH = insert p (hs.Dcur.erase u) := by
    have hdisj := disj_H0_B0 (G := G) he.hH_acc
    ext z; simp only [Dcur, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    by_cases hzp : z = p
    · subst z; simp
    · by_cases hzu : z = u
      · subst z
        have hu_nOut : u ∉ hs.OutH := fun h => Finset.disjoint_right.mp hdisj huB (hs.hOut_sub h)
        simp [hzp, hu_nOut]
      · simp [hzp, hzu]
  refine
    { InH := insert u hs.InH
      OutH := insert p hs.OutH
      hIn_sub := Finset.insert_subset_iff.mpr ⟨huB, hs.hIn_sub⟩
      hOut_sub := Finset.insert_subset_iff.mpr ⟨hpH0, hs.hOut_sub⟩
      hcard_eq := by rw [Finset.card_insert_of_notMem hu_notIn, Finset.card_insert_of_notMem hp_notOut, hs.hcard_eq]
      hH_indep := fun x hx y hy hadj => by
        rw [hH'_eq] at hx hy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hadj.ne rfl
        · exact hu_miss_Her y hy' hadj
        · exact hu_miss_Her x hx' hadj.symm
        · exact hs.hH_indep x (Finset.mem_erase.mp hx').2 y (Finset.mem_erase.mp hy').2 hadj
      hD_meets_other := fun w hw Y hY => by
        rw [hD'_eq] at hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hp_immov Y hY
        · exact hs.hD_meets_other w (Finset.mem_erase.mp hw').2 Y hY
      hD_meets_H := fun w hw => by
        rw [hD'_eq] at hw; rw [hH'_eq]
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact ⟨u, Finset.mem_insert_self _ _, hup_adj.symm⟩
        · have hwD := (Finset.mem_erase.mp hw').2
          have hw_ne := (Finset.mem_erase.mp hw').1
          by_cases hsolo_w : N_in G hs.Hcur w = {p}
          · exact ⟨u, Finset.mem_insert_self _ _, (hsolo_adj hwD hw_ne hsolo_w).symm⟩
          · rcases hs.hD_meets_H w hwD with ⟨q, hqH, hqw⟩
            by_cases hqp : q = p
            · subst q
              -- `p ∈ N_in G hs.Hcur w` and `N_in G hs.Hcur w ≠ {p}`, so there is another `q' ∈ N_in G hs.Hcur w`!
              have hex_q' : ∃ q' ∈ N_in G hs.Hcur w, q' ≠ p := by
                by_contra hall; push Not at hall
                apply hsolo_w; ext z; simp only [Finset.mem_singleton]
                exact ⟨fun hz => hall z hz, fun h => h ▸ (mem_N_in.mpr ⟨hqw, hqH⟩ : p ∈ N_in G hs.Hcur w)⟩
              rcases hex_q' with ⟨q', hq'N, hq'p⟩
              exact ⟨q', Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hq'p, (mem_N_in.mp hq'N).2⟩)),
                (mem_N_in.mp hq'N).1⟩
            · exact ⟨q, Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hqp, hqH⟩)), hqw⟩
      hIn_solo_or_v := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu_solo_or_v
        · exact hs.hIn_solo_or_v z hz'
      hOut_immov := fun z hz Y hY => by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hp_immov Y hY
        · exact hs.hOut_immov z hz' Y hY }

end HelperState

end HelperExits

end KKOre
