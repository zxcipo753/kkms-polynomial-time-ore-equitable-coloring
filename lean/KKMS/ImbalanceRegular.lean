module

public import KKMS.SpecGate
public import KKMS.Imbalance

@[expose] public section

/-!
# Section 9.4–9.5: Regular `K_r`-Free Case (`lem:mutual`–`lem:square`), Theorem 9.1, and Rigidity Equivalence

This module completes Section 9:
1. `regular_of_Kfree_no_local`: `K_r`-free + no local moves ⇒ `r`-regular, `outDeg = inDeg = r - 2`,
   unique duplicated neighbor color `dupCol v`, and `(r - 1)`-clique `Q_v = insert v (inNbrsDf G V f v)`.
2. `mutualSwitch` and depth-3 `trialSwaps` search.
3. **Lemma 9.5 (`lem:mutual`)** & **Lemma 9.6 (`lem:threecycle`)**: `r = 3` regular case.
4. **Lemma 9.7 (`lem:overlap`)**: `r ≥ 4` overlap bounds (`r - 3 ≤ |Q_1 ∩ Q_2| ≤ 2`, closing `r ≥ 6`).
5. **Lemma 9.8 (`lem:five`)**: `r = 5` ⇒ every component is an induced `F_1`.
6. **Lemma 9.9 (`lem:bow`)** & **Lemma 9.10 (`lem:square`)**: `r = 4` bow-tie → 6-vertex path square,
   4-vertex descent, direct lift, and 8-vertex `F_2` uniqueness.
7. **`imbalanceSolve`**, **Theorem 9.1 (`theorem9_1_imbalance`)**, and **Corollary `isRigidOn_iff_hasBasicDecomp`**
   (self-contained proof of KK09 Theorem 22 / KK10 Theorem 4!).
-/

namespace KKMS

open SimpleGraph

namespace ImbalanceRegular

open Imbalance

variable {N : ℕ}

instance instDecidableIsProperOn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) : Decidable (IsProperOn G V r c) := by
  unfold IsProperOn
  infer_instance

instance instDecidableIsEqualOn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) : Decidable (IsEqualOn G V r c) := by
  unfold IsEqualOn
  infer_instance

private lemma classCardSplit {r : ℕ} {V T : Finset (Fin N)} (hT : T ⊆ V)
    (g : Fin N → Fin r) (j : Fin r) :
    (colorClassOn V g j).card =
      (colorClassOn (V \ T) g j).card + (colorClassOn T g j).card := by
  unfold colorClassOn
  conv_lhs => rw [← Finset.sdiff_union_of_subset hT]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter Finset.sdiff_disjoint

private lemma thirdColor {a b c d : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hdb : d ≠ b) (hdc : d ≠ c) : d = a := by
  by_contra hda
  have hle := Finset.card_le_univ ({d, a, b, c} : Finset (Fin 3))
  rw [Finset.card_insert_of_notMem (by simp [hda, hdb, hdc]),
      Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_pair hbc, Fintype.card_fin] at hle
  omega

/-! ### 1. Regularity & `D_f` Structure in the `K_r`-Free Case -/

/-- The incidence argument only needs degree and indegree bounds.
It does not inspect the incoming pairs. -/
theorem regular_counts (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r}
    (hr : 3 ≤ r) (hprop : IsProperOn G V r f)
    (hall_cols : ∀ v ∈ V, ∀ col : Fin r, col ≠ f v → ∃ y ∈ nbrsIn G V v, f y = col)
    (hmin_deg : ∀ v ∈ V, r - 1 ≤ degIn G V v)
    (hmax_deg : ∀ v ∈ V, degIn G V v ≤ r)
    (hin_le : ∀ v ∈ V, (inNbrsDf G V f v).card ≤ r - 2) :
    (∀ v ∈ V, degIn G V v = r) ∧
    (∀ v ∈ V, (outNbrsDf G V f v).card = r - 2 ∧ (inNbrsDf G V f v).card = r - 2) ∧
    (∀ v ∈ V, ∃ (a b : Fin N), a ≠ b ∧ a ∈ nbrsIn G V v ∧ b ∈ nbrsIn G V v ∧
      f a = f b ∧ nbrsIn G V v \ outNbrsDf G V f v = {a, b} ∧
      ∀ w ∈ outNbrsDf G V f v, f w ≠ f a) := by
  -- Step 2: For every `v ∈ V`, `outNbrsDf G V f v` has card `≥ r - 2` (and `≥ r - 1` if `degIn G V v = r - 1`!)
  have hout_ge : ∀ v ∈ V, (if degIn G V v = r - 1 then r - 1 else r - 2) ≤ (outNbrsDf G V f v).card := by
    intro v hv
    let fib (col : Fin r) : Finset (Fin N) := (nbrsIn G V v).filter (fun w => f w = col)
    have hfib_pos : ∀ col ∈ (Finset.univ : Finset (Fin r)).erase (f v), 1 ≤ (fib col).card := fun col hcol => by
      obtain ⟨y, hy, rfl⟩ := hall_cols v hv col (Finset.mem_erase.mp hcol).1
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
    have hfib_sum : ∑ col ∈ (Finset.univ : Finset (Fin r)).erase (f v), (fib col).card = degIn G V v := by
      unfold degIn
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := (Finset.univ : Finset (Fin r)).erase (f v))]
      intro w hw
      exact Finset.mem_erase.mpr ⟨(hprop v hv w ((mem_nbrsIn G).mp hw).1 ((mem_nbrsIn G).mp hw).2).symm, Finset.mem_univ _⟩
    -- Every color `col ≠ f v` with `(fib col).card = 1` gives its unique vertex in `outNbrsDf G V f v`!
    let singles := ((Finset.univ : Finset (Fin r)).erase (f v)).filter (fun col => (fib col).card = 1)
    have hsing_le_out : singles.card ≤ (outNbrsDf G V f v).card := by
      -- Map each `col ∈ singles` to its unique `w ∈ fib col`; injective since `f w = col`!
      have hex : ∀ col ∈ singles, ∃ w ∈ outNbrsDf G V f v, f w = col := fun col hcol => by
        have ⟨_, hc1⟩ := Finset.mem_filter.mp hcol
        obtain ⟨w, hweq⟩ := Finset.card_eq_one.mp hc1
        have hwm := Finset.mem_filter.mp (hweq.symm ▸ Finset.mem_singleton_self w)
        refine ⟨w, Finset.mem_filter.mpr ⟨hwm.1, hv, ((mem_nbrsIn G).mp hwm.1).1, ((mem_nbrsIn G).mp hwm.1).2, fun u hu hfu => ?_⟩, hwm.2⟩
        have : u ∈ fib col := Finset.mem_filter.mpr ⟨hu, hfu.trans hwm.2⟩
        rw [hweq, Finset.mem_singleton] at this; exact this
      choose g hg using hex
      have hsub : (outNbrsDf G V f v).image f ⊇ singles := fun col hcol =>
        Finset.mem_image.mpr ⟨g col hcol, (hg col hcol).1, (hg col hcol).2⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    -- Count: `∑_{col ∉ singles} ((fib col).card - 1) = degIn G V v - (r - 1)`!
    let mults := ((Finset.univ : Finset (Fin r)).erase (f v)).filter (fun col => 2 ≤ (fib col).card)
    have hpart : singles.card + mults.card = r - 1 := by
      have h1 : singles ∪ mults = (Finset.univ : Finset (Fin r)).erase (f v) := by
        ext col; simp only [singles, mults, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; have hpos := hfib_pos col h; by_cases h1 : (fib col).card = 1; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, by omega⟩
      have hdisj : Disjoint singles mults := Finset.disjoint_left.mpr (fun col h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
      rw [← Finset.card_union_of_disjoint hdisj, h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hsum_mult : singles.card + 2 * mults.card ≤ degIn G V v := by
      have h1 : singles ∪ mults = (Finset.univ : Finset (Fin r)).erase (f v) := by
        ext col; simp only [singles, mults, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; have hpos := hfib_pos col h; by_cases h1 : (fib col).card = 1; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, by omega⟩
      have hdisj : Disjoint singles mults := Finset.disjoint_left.mpr (fun col h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
      rw [← hfib_sum, ← h1, Finset.sum_union hdisj]
      have hs1 : singles.card = ∑ col ∈ singles, (fib col).card := by
        calc
          singles.card = ∑ _col ∈ singles, 1 := by simp
          _ = ∑ col ∈ singles, (fib col).card :=
            Finset.sum_congr rfl fun _ hcol => (Finset.mem_filter.mp hcol).2.symm
      have hm2 : 2 * mults.card ≤ ∑ col ∈ mults, (fib col).card := by
        calc 2 * mults.card = ∑ _col ∈ mults, 2 := by simp [mul_comm]
          _ ≤ ∑ col ∈ mults, (fib col).card := Finset.sum_le_sum (fun col hcol => (Finset.mem_filter.mp hcol).2)
      omega
    have hdm := hmax_deg v hv
    by_cases hdr1 : degIn G V v = r - 1
    · simp only [eq_true hdr1, ↓reduceIte]; omega
    · simp only [eq_false hdr1, ↓reduceIte]; omega
  -- Step 3: Double counting `∑_{v ∈ V} |outNbrsDf v| = ∑_{v ∈ V} |inNbrsDf v|` forces equality at EVERY `v ∈ V`!
  have hsum_eq : ∑ v ∈ V, (outNbrsDf G V f v).card = ∑ v ∈ V, (inNbrsDf G V f v).card := by
    have h1 : ∑ v ∈ V, (outNbrsDf G V f v).card = ((V ×ˢ V).filter (fun p => PointsTo G V f p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      unfold outNbrsDf; rw [Finset.card_filter]
      have hsub : (nbrsIn G V v).filter (fun w => PointsTo G V f v w) = V.filter (fun w => PointsTo G V f v w) := by
        ext w; simp only [Finset.mem_filter, mem_nbrsIn]
        exact ⟨fun ⟨⟨hw, _⟩, hp⟩ => ⟨hw, hp⟩, fun ⟨hw, hp⟩ => ⟨⟨hw, hp.2.2.1⟩, hp⟩⟩
      rw [← Finset.card_filter, hsub, Finset.card_filter]
    have h2 : ∑ v ∈ V, (inNbrsDf G V f v).card = ((V ×ˢ V).filter (fun p => PointsTo G V f p.2 p.1)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      unfold inNbrsDf; rw [Finset.card_filter]
      have hsub : (nbrsIn G V v).filter (fun w => PointsTo G V f w v) = V.filter (fun w => PointsTo G V f w v) := by
        ext w; simp only [Finset.mem_filter, mem_nbrsIn]
        exact ⟨fun ⟨⟨hw, _⟩, hp⟩ => ⟨hw, hp⟩, fun ⟨hw, hp⟩ => ⟨⟨hw, hp.2.2.1.symm⟩, hp⟩⟩
      rw [← Finset.card_filter, hsub, Finset.card_filter]
    rw [h1, h2]
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; have ⟨h1, h2⟩ := Finset.mem_filter.mp hp; have ⟨ha, hb⟩ := Finset.mem_product.mp h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, h2⟩
    · intro p₁ _ p₂ _ h; cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro q hq; have ⟨h1, h2⟩ := Finset.mem_filter.mp hq; have ⟨ha, hb⟩ := Finset.mem_product.mp h1
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, h2⟩, rfl⟩
  have hsum_le_r2 : ∑ v ∈ V, (inNbrsDf G V f v).card ≤ ∑ _v ∈ V, (r - 2) := Finset.sum_le_sum hin_le
  have hsum_ge_r2 : ∑ _v ∈ V, (r - 2) ≤ ∑ v ∈ V, (outNbrsDf G V f v).card :=
    Finset.sum_le_sum (fun v hv => by have := hout_ge v hv; split_ifs at this <;> omega)
  have hout_eq : ∀ v ∈ V, (outNbrsDf G V f v).card = r - 2 := fun v hv => by
    by_contra hne
    have hgt : r - 2 < (outNbrsDf G V f v).card := by have := hout_ge v hv; split_ifs at this <;> omega
    have hlt := Finset.sum_lt_sum (f := fun _ => r - 2) (g := fun u => (outNbrsDf G V f u).card)
      (fun u hu => by have := hout_ge u hu; split_ifs at this <;> omega) ⟨v, hv, hgt⟩
    omega
  have hin_eq : ∀ v ∈ V, (inNbrsDf G V f v).card = r - 2 := fun v hv => by
    by_contra hne
    have hlt1 : (inNbrsDf G V f v).card < r - 2 := by have := hin_le v hv; omega
    have hlt := Finset.sum_lt_sum (f := fun u => (inNbrsDf G V f u).card) (g := fun _ => r - 2) hin_le ⟨v, hv, hlt1⟩
    omega
  have hreg : ∀ v ∈ V, degIn G V v = r := fun v hv => by
    have h1 := hmin_deg v hv; have h2 := hmax_deg v hv
    have h3 := hout_ge v hv; have h4 := hout_eq v hv
    by_cases hdr1 : degIn G V v = r - 1
    · simp only [eq_true hdr1, ↓reduceIte] at h3; omega
    · omega
  refine ⟨hreg, fun v hv => ⟨hout_eq v hv, hin_eq v hv⟩, fun v hv => ?_⟩
  · -- Show `nbrsIn G V v \ outNbrsDf G V f v` has card `2`, say `{a, b}`, with `f a = f b` and `∀ w ∈ outNbrsDf, f w ≠ f a`!
    have hsub_out : outNbrsDf G V f v ⊆ nbrsIn G V v := Finset.filter_subset _ _
    have hdiff2 : (nbrsIn G V v \ outNbrsDf G V f v).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub_out, hout_eq v hv]
      have := hreg v hv; unfold degIn at this; omega
    obtain ⟨a, b, hab, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff2
    have ha_s := Finset.mem_sdiff.mp (hdiff_eq.symm ▸ Finset.mem_insert_self a {b})
    have hb_s := Finset.mem_sdiff.mp (hdiff_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    -- Since `a ∉ outNbrsDf G V f v`, `a` is NOT unique in its color among `nbrsIn G V v`, so SOME `w ∈ nbrsIn G V v` (`w ≠ a`) has `f w = f a`!
    -- That `w` is ALSO not in `outNbrsDf G V f v`, so `w ∈ {a, b}`, forcing `w = b`, hence `f a = f b`!
    have hex_dup : ∃ w ∈ nbrsIn G V v, f w = f a ∧ w ≠ a := by
      by_contra hno; push Not at hno
      exact ha_s.2 (Finset.mem_filter.mpr ⟨ha_s.1, hv, ((mem_nbrsIn G).mp ha_s.1).1, ((mem_nbrsIn G).mp ha_s.1).2,
        hno⟩)
    obtain ⟨w, hwN, hfwa, hwa⟩ := hex_dup
    have hwNotOut : w ∉ outNbrsDf G V f v := fun hwo =>
      hwa ((Finset.mem_filter.mp hwo).2.2.2.2 a ha_s.1 hfwa.symm).symm
    have hwb : w = b := by
      have : w ∈ nbrsIn G V v \ outNbrsDf G V f v := Finset.mem_sdiff.mpr ⟨hwN, hwNotOut⟩
      rw [hdiff_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left hwa
    subst w
    refine ⟨a, b, hab, ha_s.1, hb_s.1, hfwa.symm, hdiff_eq, fun u hu heq => ?_⟩
    have hupt := (Finset.mem_filter.mp hu).2.2.2.2
    have hua : a = u := hupt a ha_s.1 heq.symm
    have hub : b = u := hupt b hb_s.1 (hfwa.trans heq.symm)
    exact hab (hua.trans hub.symm)

/-- Under `3 ≤ r`, `HasOreOn G V (2 * r)`, `IsProperOn G V r f`, `tryLocalMoves G V r f = none`,
and `K_r`-freeness on `V`:
1. `G[V]` is `r`-regular (`∀ v ∈ V, degIn G V v = r`),
2. Every `v ∈ V` has `(outNbrsDf G V f v).card = r - 2` and `(inNbrsDf G V f v).card = r - 2`,
3. Every `v ∈ V` has a unique duplicated neighbor color `c_dup ≠ f v` occurring TWICE in `nbrsIn G V v`,
   and the two neighbors of color `c_dup` are precisely `(nbrsIn G V v) \ (outNbrsDf G V f v)`,
4. `insert v (inNbrsDf G V f v)` is an `(r - 1)`-clique! -/
theorem regular_of_Kfree_no_local (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r}
    (hr : 3 ≤ r) (hOre : HasOreOn G V (2 * r)) (hprop : IsProperOn G V r f)
    (hKfree : ∀ Q ⊆ V, Q.card = r → ¬ IsCliqueIn G Q)
    (hnone : tryLocalMoves G V r f = none) :
    (∀ v ∈ V, degIn G V v = r) ∧
    (∀ v ∈ V, (outNbrsDf G V f v).card = r - 2 ∧ (inNbrsDf G V f v).card = r - 2) ∧
    (∀ v ∈ V, IsCliqueIn G (insert v (inNbrsDf G V f v)) ∧ (insert v (inNbrsDf G V f v)).card = r - 1) ∧
    (∀ v ∈ V, ∃ (a b : Fin N), a ≠ b ∧ a ∈ nbrsIn G V v ∧ b ∈ nbrsIn G V v ∧
      f a = f b ∧ nbrsIn G V v \ outNbrsDf G V f v = {a, b} ∧
      ∀ w ∈ outNbrsDf G V f v, f w ≠ f a) := by
  obtain ⟨hall_cols, hmin_deg, hmax_deg, hin_clique⟩ := tryLocalMoves_none_spec G hr hOre hprop hnone
  -- Step 1: For every `v ∈ V`, `inNbrsDf G V f v` has card `≤ r - 2` (since `insert v (inNbrsDf G V f v)` is a clique and `G[V]` is `K_r`-free!)
  have hin_le : ∀ v ∈ V, (inNbrsDf G V f v).card ≤ r - 2 := by
    intro v hv
    have hvNot : v ∉ inNbrsDf G V f v := fun h => G.loopless.irrefl v ((mem_nbrsIn G).mp (Finset.mem_filter.mp h).1).2
    have hcl : IsCliqueIn G (insert v (inNbrsDf G V f v)) := by
      intro u hu w hw huw
      rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact absurd rfl huw
      · exact ((mem_nbrsIn G).mp (Finset.mem_filter.mp hw').1).2
      · exact ((mem_nbrsIn G).mp (Finset.mem_filter.mp hu').1).2.symm
      · exact hin_clique v hv u hu' w hw' huw
    have hsubV : insert v (inNbrsDf G V f v) ⊆ V :=
      Finset.insert_subset hv (fun u hu => ((mem_nbrsIn G).mp (Finset.mem_filter.mp hu).1).1)
    by_contra hgt
    have hge_r : r ≤ (insert v (inNbrsDf G V f v)).card := by
      rw [Finset.card_insert_of_notMem hvNot]; omega
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hge_r
    exact hKfree Q (Finset.Subset.trans hQsub hsubV) hQcard (fun a ha b hb hab => hcl a (hQsub ha) b (hQsub hb) hab)
  obtain ⟨hreg, hdeg, hdup⟩ :=
    regular_counts G hr hprop hall_cols hmin_deg hmax_deg hin_le
  refine ⟨hreg, hdeg, fun v hv => ?_, hdup⟩
  · have hvNot : v ∉ inNbrsDf G V f v := fun h => G.loopless.irrefl v ((mem_nbrsIn G).mp (Finset.mem_filter.mp h).1).2
    refine ⟨fun u hu w hw huw => ?_, by rw [Finset.card_insert_of_notMem hvNot, (hdeg v hv).2]; omega⟩
    rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact absurd rfl huw
    · exact ((mem_nbrsIn G).mp (Finset.mem_filter.mp hw').1).2
    · exact ((mem_nbrsIn G).mp (Finset.mem_filter.mp hu').1).2.symm
    · exact hin_clique v hv u hu' w hw' huw

/-! ### 2. Mutual Switches and Depth-3 Search (`trialSwaps`) -/

/-- Exchange the colors of `x` and `y` in `f`. -/
def swapColors {r : ℕ} (f : Fin N → Fin r) (x y : Fin N) : Fin N → Fin r :=
  Function.update (Function.update f x (f y)) y (f x)

/-- Two vertices `x, y ∈ V` form a mutual pair in `D_f` iff `x →_f y` and `y →_f x`. -/
def IsMutualPair (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (f : Fin N → Fin r) (x y : Fin N) : Prop :=
  PointsTo G V f x y ∧ PointsTo G V f y x

instance instDecidableIsMutualPair (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (f : Fin N → Fin r) (x y : Fin N) :
    Decidable (IsMutualPair G V f x y) :=
  inferInstanceAs (Decidable (PointsTo G V f x y ∧ PointsTo G V f y x))

/-- Swapping a mutual pair preserves `IsEqualOn G V r` (and every color-class cardinality)! -/
lemma swapColors_mutual_equal (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r} {x y : Fin N}
    (heq : IsEqualOn G V r f) (hmut : IsMutualPair G V f x y) :
    IsEqualOn G V r (swapColors f x y) ∧
    ∀ j : Fin r, (colorClassOn V (swapColors f x y) j).card = (colorClassOn V f j).card := by
  have hxV : x ∈ V := hmut.1.1
  have hyV : y ∈ V := hmut.1.2.1
  have hxy : x ≠ y := G.ne_of_adj hmut.1.2.2.1
  have hfx_ne : f x ≠ f y := heq.1 x hxV y hyV hmut.1.2.2.1
  have hsw_x : swapColors f x y x = f y := by unfold swapColors; rw [Function.update_of_ne hxy, Function.update_self]
  have hsw_y : swapColors f x y y = f x := by unfold swapColors; rw [Function.update_self]
  have hsw_o : ∀ u, u ≠ x → u ≠ y → swapColors f x y u = f u := fun u hux huy => by
    unfold swapColors; rw [Function.update_of_ne huy, Function.update_of_ne hux]
  have hprop : IsProperOn G V r (swapColors f x y) := by
    intro u hu v hv huv
    have hcase : ∀ a ∈ V, ∀ b ∈ V, G.Adj a b → (a = x ∨ a = y) → swapColors f x y a ≠ swapColors f x y b := by
      intro a _ b hb hab ha2
      rcases ha2 with ha | ha <;> subst a
      · rw [hsw_x]
        by_cases hby : b = y
        · subst hby; rw [hsw_y]; exact hfx_ne.symm
        · have hbx : b ≠ x := (G.ne_of_adj hab).symm
          rw [hsw_o b hbx hby]
          intro heqc; exact hby (hmut.1.2.2.2 b ((mem_nbrsIn G).mpr ⟨hb, hab⟩) heqc.symm)
      · rw [hsw_y]
        by_cases hbx : b = x
        · subst hbx; rw [hsw_x]; exact hfx_ne
        · have hby : b ≠ y := (G.ne_of_adj hab).symm
          rw [hsw_o b hbx hby]
          intro heqc; exact hbx (hmut.2.2.2.2 b ((mem_nbrsIn G).mpr ⟨hb, hab⟩) heqc.symm)
    by_cases hu2 : u = x ∨ u = y
    · exact hcase u hu v hv huv hu2
    · by_cases hv2 : v = x ∨ v = y
      · exact (hcase v hv u hu huv.symm hv2).symm
      · push Not at hu2 hv2
        rw [hsw_o u hu2.1 hu2.2, hsw_o v hv2.1 hv2.2]; exact heq.1 u hu v hv huv
  have hcc : ∀ j : Fin r, (colorClassOn V (swapColors f x y) j).card = (colorClassOn V f j).card := by
    intro j
    have hsub : ({x, y} : Finset (Fin N)) ⊆ V := Finset.insert_subset hxV (Finset.singleton_subset_iff.mpr hyV)
    have hsp : ∀ g : Fin N → Fin r, (colorClassOn V g j).card =
        (colorClassOn (V \ {x, y}) g j).card + (colorClassOn {x, y} g j).card := fun g => classCardSplit hsub g j
    have hout : colorClassOn (V \ {x, y}) (swapColors f x y) j = colorClassOn (V \ {x, y}) f j := by
      ext u; simp only [colorClassOn, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨huV, huN⟩, h⟩; push Not at huN; exact ⟨⟨huV, by simp [huN]⟩, (hsw_o u huN.1 huN.2).symm.trans h⟩
      · rintro ⟨⟨huV, huN⟩, h⟩; push Not at huN; exact ⟨⟨huV, by simp [huN]⟩, (hsw_o u huN.1 huN.2).trans h⟩
    have hpair : (colorClassOn {x, y} (swapColors f x y) j).card = (colorClassOn {x, y} f j).card := by
      unfold colorClassOn
      simp only [Finset.card_filter, Finset.sum_insert (show x ∉ ({y} : Finset (Fin N)) by simp [hxy]),
        Finset.sum_singleton, hsw_x, hsw_y]
      ac_rfl
    rw [hsp, hsp, hout, hpair]
  exact ⟨⟨hprop, fun i j => by rw [hcc i, hcc j]; exact heq.2 i j⟩, hcc⟩

/-- Bounded-depth DFS over mutual switches (`trial_swaps`), testing `tryLocalMoves` at every state
reached by at most `depth` consecutive mutual switches! -/
def trialSwaps (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) : ℕ → (Fin N → Fin r) → Option (Fin N → Fin r)
  | 0, f => tryLocalMoves G V r f
  | depth + 1, f =>
    match tryLocalMoves G V r f with
    | some c' => some c'
    | none =>
      (V.sort (· ≤ ·)).findSome? fun x =>
        ((nbrsIn G V x).sort (· ≤ ·)).findSome? fun y =>
          if x < y ∧ IsMutualPair G V f x y then
            trialSwaps G V r depth (swapColors f x y)
          else none

lemma trialSwaps_sound (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r s : ℕ} (hr : 1 ≤ r) (hcard : V.card = r * s) :
    ∀ (depth : ℕ) (f c' : Fin N → Fin r),
      IsEqualOn G V r f → trialSwaps G V r depth f = some c' → IsNearOn G V r c' := by
  intro depth; induction depth with
  | zero => intro f c' heq hres; exact tryLocalMoves_sound G hr hcard heq hres
  | succ depth ih =>
    intro f c' heq hres
    unfold trialSwaps at hres
    cases hloc : tryLocalMoves G V r f with
    | some c0 =>
      rw [hloc] at hres; simp only [Option.some.injEq] at hres; subst hres
      exact tryLocalMoves_sound G hr hcard heq hloc
    | none =>
      rw [hloc] at hres
      obtain ⟨x, _, hx_some⟩ := List.exists_of_findSome?_eq_some hres
      obtain ⟨y, _, hy_some⟩ := List.exists_of_findSome?_eq_some hx_some
      by_cases hcond : x < y ∧ IsMutualPair G V f x y
      · simp only [eq_true hcond, ↓reduceIte] at hy_some
        exact ih (swapColors f x y) c' (swapColors_mutual_equal G heq hcond.2).1 hy_some
      · simp only [eq_false hcond, ↓reduceIte] at hy_some; cases hy_some

/-- Monotonicity / step lemmas for `trialSwaps = none`! -/
lemma trialSwaps_none_local (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r depth : ℕ} {f : Fin N → Fin r}
    (hnone : trialSwaps G V r depth f = none) :
    tryLocalMoves G V r f = none := by
  cases depth with
  | zero => exact hnone
  | succ d =>
    unfold trialSwaps at hnone
    cases hloc : tryLocalMoves G V r f with
    | none => rfl
    | some _ => rw [hloc] at hnone; cases hnone

lemma trialSwaps_none_step (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r depth : ℕ} {f : Fin N → Fin r} {x y : Fin N}
    (hnone : trialSwaps G V r (depth + 1) f = none)
    (hmut : IsMutualPair G V f x y) :
    trialSwaps G V r depth (swapColors f x y) = none := by
  have hloc := trialSwaps_none_local G hnone
  unfold trialSwaps at hnone; rw [hloc] at hnone
  have hxy : x ≠ y := G.ne_of_adj hmut.1.2.2.1
  have hswap_symm : swapColors f y x = swapColors f x y := by
    ext u; unfold swapColors
    by_cases hux : u = x
    · subst hux; rw [Function.update_self, Function.update_of_ne hxy, Function.update_self]
    · by_cases huy : u = y
      · subst huy; rw [Function.update_of_ne hxy.symm, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hux, Function.update_of_ne huy, Function.update_of_ne huy, Function.update_of_ne hux]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have h1 := List.findSome?_eq_none_iff.mp hnone x ((Finset.mem_sort (· ≤ ·)).mpr hmut.1.1)
    have h2 := List.findSome?_eq_none_iff.mp h1 y ((Finset.mem_sort (· ≤ ·)).mpr
      ((mem_nbrsIn G).mpr ⟨hmut.1.2.1, hmut.1.2.2.1⟩))
    simp only [eq_true (And.intro hlt hmut), ↓reduceIte] at h2; exact h2
  · have hmut' : IsMutualPair G V f y x := ⟨hmut.2, hmut.1⟩
    have h1 := List.findSome?_eq_none_iff.mp hnone y ((Finset.mem_sort (· ≤ ·)).mpr hmut.1.2.1)
    have h2 := List.findSome?_eq_none_iff.mp h1 x ((Finset.mem_sort (· ≤ ·)).mpr
      ((mem_nbrsIn G).mpr ⟨hmut.1.1, hmut.1.2.2.1.symm⟩))
    simp only [eq_true (And.intro hgt hmut'), ↓reduceIte] at h2
    rwa [hswap_symm] at h2

/-! ### 3. Three-Color Regular Case: Lemmas 9.5 (`lem:mutual`) and 9.6 (`lem:threecycle`) -/

/-- **Lemma 9.5 (`lem:mutual`)**: In the 3-color regular `K_3`-free case, if `trialSwaps G V 3 1 f = none`,
then NO mutual pair exists in `D_f`! (Even stronger than depth 2: notice the proof only uses 1 mutual switch!) -/
theorem no_mutual_pair_r3 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {f : Fin N → Fin 3}
    (hOre : HasOreOn G V 6) (heq : IsEqualOn G V 3 f)
    (hKfree : ∀ Q ⊆ V, Q.card = 3 → ¬ IsCliqueIn G Q)
    (hnone : trialSwaps G V 3 1 f = none) :
    ∀ x y : Fin N, ¬ IsMutualPair G V f x y := by
  have hloc0 := trialSwaps_none_local G hnone
  obtain ⟨hreg, hdeg1, _, hdup⟩ := regular_of_Kfree_no_local G (by omega) hOre heq.1 hKfree hloc0
  -- Helper: given a 3-color regular `K_3`-free state `g` with `tryLocalMoves = none`,
  -- each `u ∈ V` has a UNIQUE out-neighbor `succ u` and UNIQUE in-neighbor `pred u`!
  have hno_tri : ∀ a b c : Fin N, a ∈ V → b ∈ V → c ∈ V → G.Adj a b → G.Adj a c → ¬ G.Adj b c := fun a b c ha hb hc hab hac hbc => by
    have hne_ab : a ≠ b := G.ne_of_adj hab
    have hne_ac : a ≠ c := G.ne_of_adj hac
    have hne_bc : b ≠ c := G.ne_of_adj hbc
    refine hKfree {a, b, c} (Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc)))
      (by rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]), Finset.card_insert_of_notMem (by simp [hne_bc]), Finset.card_singleton]) ?_
    intro u hu v hv huv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first | exact absurd rfl huv | assumption | exact SimpleGraph.Adj.symm (by assumption)
  -- First prove the core case: if `x, y` is mutual AND some neighbor `w ≠ y` of `x` has a mutual partner `z` (i.e. `w` has `pred w = succ w = z`),
  -- then switching `x, y` gives `tryLocalMoves ≠ none`!
  have hcore : ∀ (g : Fin N → Fin 3) (x y w z : Fin N),
      IsEqualOn G V 3 g → tryLocalMoves G V 3 g = none →
      tryLocalMoves G V 3 (swapColors g x y) = none →
      IsMutualPair G V g x y → w ∈ nbrsIn G V x → w ≠ y →
      IsMutualPair G V g w z → False := by
    intro g x y w z hgeq hgloc hg1loc hmut hwN hwy hmut_wz
    obtain ⟨_, hdeg_g, _, hdup_g⟩ := regular_of_Kfree_no_local G (by omega) hOre hgeq.1 hKfree hgloc
    obtain ⟨_, hdeg_g1, _, _⟩ := regular_of_Kfree_no_local G (by omega) hOre (swapColors_mutual_equal G hgeq hmut).1.1 hKfree hg1loc
    have hxV : x ∈ V := hmut.1.1; have hyV : y ∈ V := hmut.1.2.1
    have hwV : w ∈ V := ((mem_nbrsIn G).mp hwN).1; have hxw : G.Adj x w := ((mem_nbrsIn G).mp hwN).2
    have hzV : z ∈ V := hmut_wz.1.2.1; have hwz : G.Adj w z := hmut_wz.1.2.2.1
    have hxy : G.Adj x y := hmut.1.2.2.1
    have hne_xy : x ≠ y := G.ne_of_adj hxy
    have hgx_ne_gy : g x ≠ g y := hgeq.1 x hxV y hyV hxy
    have hgw_ne_gx : g w ≠ g x := (hgeq.1 x hxV w hwV hxw).symm
    have hgw_ne_gy : g w ≠ g y := fun h => hwy (hmut.1.2.2.2 w hwN h)
    -- So `{g x, g y, g w}` are all 3 colors of `Fin 3`!
    -- Since `y` already points to `x` and `inDeg(x) = 1`, `w` CANNOT point to `x` (`w ≠ y`), so `z ≠ x` and `g z = g y`!
    have hzx : z ≠ x := fun h => by
      subst x
      have hy_in : y ∈ inNbrsDf G V g z := Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hyV, hxy⟩, hmut.2⟩
      have hw_in : w ∈ inNbrsDf G V g z := Finset.mem_filter.mpr ⟨hwN, hmut_wz.1⟩
      have h1 := (hdeg_g z hxV).2
      exact hwy (Finset.card_le_one.mp (h1.le : (inNbrsDf G V g z).card ≤ 1) w hw_in y hy_in)
    have hzy : z ≠ y := fun h => by
      subst z; exact hno_tri x y w hxV hyV hwV hxy hxw hwz.symm
    have hgz_eq_gy : g z = g y := by
      have hne_w : g z ≠ g w := (hgeq.1 w hwV z hzV hwz).symm
      -- `w` does NOT point to `x`, so `x` has the duplicated color at `w`, hence `z` (out-neighbor of `w`) has `g z ≠ g x`!
      obtain ⟨a, b, _, _, _, hfab, hdiff, hout_ne⟩ := hdup_g w hwV
      have hx_no : x ∈ nbrsIn G V w \ outNbrsDf G V g w := Finset.mem_sdiff.mpr
        ⟨(mem_nbrsIn G).mpr ⟨hxV, hxw.symm⟩, fun hxo => hzx ((Finset.card_le_one.mp ((hdeg_g w hwV).1.le : (outNbrsDf G V g w).card ≤ 1)
          z (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hzV, hwz⟩, hmut_wz.1⟩) x hxo))⟩
      have hgx_dup : g x = g a := by
        rw [hdiff] at hx_no; simp only [Finset.mem_insert, Finset.mem_singleton] at hx_no
        rcases hx_no with rfl | rfl; rfl; exact hfab.symm
      have hgz_ne_gx : g z ≠ g x := hgx_dup.symm ▸ hout_ne z (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hzV, hwz⟩, hmut_wz.1⟩)
      -- 3 colors `Fin 3`: `g z ∉ {g w, g x}` forces `g z = g y`!
      exact thirdColor hgx_ne_gy.symm hgw_ne_gy.symm hgw_ne_gx.symm hgz_ne_gx hne_w
    -- Look at the two OTHER neighbors `u1, u2` of `z` (`≠ w`): since `z → w`, BOTH `u1, u2` have color `g x`!
    obtain ⟨u1, u2, _, hu1N, hu2N, hfu12, hzdiff, hzout_ne⟩ := hdup_g z hzV
    have hgu1_eq_gx : g u1 = g x := by
      have hne_z : g u1 ≠ g z := (hgeq.1 z hzV u1 ((mem_nbrsIn G).mp hu1N).1 ((mem_nbrsIn G).mp hu1N).2).symm
      have hne_w : g u1 ≠ g w := (hzout_ne w (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hwV, hwz.symm⟩, hmut_wz.2⟩)).symm
      rw [hgz_eq_gy] at hne_z
      exact thirdColor hgx_ne_gy hgw_ne_gx.symm hgw_ne_gy.symm hne_z hne_w
    have hgu2_eq_gx : g u2 = g x := hfu12.symm.trans hgu1_eq_gx
    -- Neither `u1` nor `u2` is `x` or `y` (for `y`: `g y ≠ g x`; for `x`: `x`'s ONLY neighbor of color `g y` is `y`, and `g z = g y, z ≠ y`!)
    have hu_not_xy : ∀ u ∈ ({u1, u2} : Finset (Fin N)), u ≠ x ∧ u ≠ y ∧ ¬ G.Adj u x ∧ ¬ G.Adj u y := by
      intro u hu
      have huN : u ∈ nbrsIn G V z := by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
      have hgu : g u = g x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
      have huV : u ∈ V := ((mem_nbrsIn G).mp huN).1
      have hux : u ≠ x := fun h => by
        subst h; exact hzy (hmut.1.2.2.2 z ((mem_nbrsIn G).mpr ⟨hzV, ((mem_nbrsIn G).mp huN).2.symm⟩) hgz_eq_gy)
      have huy : u ≠ y := fun h => hgx_ne_gy (hgu.symm.trans (h ▸ rfl))
      have hna_ux : ¬ G.Adj u x := fun hadj => hgeq.1 u huV x hxV hadj hgu
      have hna_uy : ¬ G.Adj u y := fun hadj => hux (hmut.2.2.2.2 u ((mem_nbrsIn G).mpr ⟨huV, hadj.symm⟩) hgu)
      exact ⟨hux, huy, hna_ux, hna_uy⟩
    -- After switching `x, y` (`g1 := swapColors g x y`), `z` has ZERO in-neighbors in `D_{g1}` (`inDeg_{g1}(z) = 0`), contradicting `inDeg_{g1}(z) = 1`!
    set g1 := swapColors g x y
    have hzin1 : (inNbrsDf G V g1 z).card = 1 := (hdeg_g1 z hzV).2
    obtain ⟨p, hp_in⟩ := Finset.card_pos.mp (by omega : 0 < (inNbrsDf G V g1 z).card)
    have ⟨hpN, hppt⟩ := Finset.mem_filter.mp hp_in
    have hg1_z : g1 z = g z := by
      unfold g1 swapColors
      rw [Function.update_of_ne hzy, Function.update_of_ne hzx]
    by_cases hpw : p = w
    · subst p
      have hg1_x : g1 x = g y := by
        unfold g1 swapColors
        rw [Function.update_of_ne hne_xy, Function.update_self]
      exact hzx (hppt.2.2.2 x ((mem_nbrsIn G).mpr ⟨hxV, hxw.symm⟩)
        (hg1_x.trans (hg1_z.trans hgz_eq_gy).symm)).symm
    · have hwout : w ∈ outNbrsDf G V g z :=
        Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hwV, hwz.symm⟩, hmut_wz.2⟩
      have hpdup : p ∈ ({u1, u2} : Finset (Fin N)) := by
        rw [← hzdiff]
        exact Finset.mem_sdiff.mpr ⟨hpN, fun h =>
          hpw (Finset.card_le_one.mp (hdeg_g z hzV).1.le p h w hwout)⟩
      have ⟨_, _, hna_x, hna_y⟩ := hu_not_xy p hpdup
      -- The switch leaves every neighbor of p unchanged, so p already pointed to z.
      have hpt : PointsTo G V g p z := by
        refine ⟨hppt.1, hzV, hppt.2.2.1, fun v hv hgv => hppt.2.2.2 v hv ?_⟩
        have hvx : v ≠ x := fun h => hna_x (h ▸ ((mem_nbrsIn G).mp hv).2)
        have hvy : v ≠ y := fun h => hna_y (h ▸ ((mem_nbrsIn G).mp hv).2)
        rw [hg1_z]
        unfold g1 swapColors
        rw [Function.update_of_ne hvy, Function.update_of_ne hvx, hgv]
      have hw_in : w ∈ inNbrsDf G V g z :=
        Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hwV, hwz.symm⟩, hmut_wz.1⟩
      exact hpw (Finset.card_le_one.mp (hdeg_g z hzV).2.le p
        (Finset.mem_filter.mpr ⟨hpN, hpt⟩) w hw_in)
  -- Now prove `∀ x y, ¬ IsMutualPair G V f x y`!
  intro x y hmut
  have hxV : x ∈ V := hmut.1.1; have hyV : y ∈ V := hmut.1.2.1; have hxy : G.Adj x y := hmut.1.2.2.1
  have hne_xy : x ≠ y := G.ne_of_adj hxy
  have hf1_none : tryLocalMoves G V 3 (swapColors f x y) = none :=
    trialSwaps_none_local G (trialSwaps_none_step G hnone hmut)
  -- Pick a neighbor `w ≠ y` of `x` (`deg(x) = 3`)!
  obtain ⟨w, hw_er⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ((mem_nbrsIn G).mpr ⟨hyV, hxy⟩)]; have := hreg x hxV; unfold degIn at this; omega :
    0 < ((nbrsIn G V x).erase y).card)
  have ⟨hwy, hwN⟩ := Finset.mem_erase.mp hw_er
  have hwV : w ∈ V := ((mem_nbrsIn G).mp hwN).1; have hxw : G.Adj x w := ((mem_nbrsIn G).mp hwN).2
  -- Let `z` be the unique in-neighbor of `w` and `z'` the unique out-neighbor of `w`!
  obtain ⟨z, hz_in⟩ := Finset.card_pos.mp (by have := (hdeg1 w hwV).2; omega : 0 < (inNbrsDf G V f w).card)
  obtain ⟨z', hz'_out⟩ := Finset.card_pos.mp (by have := (hdeg1 w hwV).1; omega : 0 < (outNbrsDf G V f w).card)
  have hzpt : PointsTo G V f z w := (Finset.mem_filter.mp hz_in).2
  have hz'pt : PointsTo G V f w z' := (Finset.mem_filter.mp hz'_out).2
  by_cases hzz' : z = z'
  · subst z'; exact hcore f x y w z heq hloc0 hf1_none hmut hwN hwy ⟨hz'pt, hzpt⟩
  · -- `z ≠ z'`: since `w` does NOT point to `x` (else `w = y`), `w`'s two non-out-neighbors are `{x, z}` (same color `f x`!),
    -- and after switching `x, y` (`f1 := swapColors f x y`), `x, y` REMAINS mutual AND `w, z` BECOMES mutual!
    -- Applying `hcore` to `f1` (whose inverse switch `swapColors f1 x y = f` has `hloc0 = none`!) gives a contradiction!
    have hfx_ne_fy : f x ≠ f y := heq.1 x hxV y hyV hxy
    have hfw_ne_fx : f w ≠ f x := (heq.1 x hxV w hwV hxw).symm
    have hfw_ne_fy : f w ≠ f y := fun h => hwy (hmut.1.2.2.2 w hwN h)
    have hzx : z ≠ x := fun h => by
      subst x
      have h1 := Finset.card_le_one.mp ((hdeg1 z hxV).1.le : (outNbrsDf G V f z).card ≤ 1)
        y (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hyV, hxy⟩, hmut.1⟩)
        w (Finset.mem_filter.mpr ⟨hwN, hzpt⟩)
      exact hwy h1.symm
    have hzy : z ≠ y := fun h => by subst z; exact hno_tri x y w hxV hyV hwV hxy hxw hzpt.2.2.1
    have hwx_not_out : x ∉ outNbrsDf G V f w := fun hxo => by
      have h1 := Finset.card_le_one.mp ((hdeg1 x hxV).2.le : (inNbrsDf G V f x).card ≤ 1)
        y (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hyV, hxy⟩, hmut.2⟩)
        w (Finset.mem_filter.mpr ⟨hwN, (Finset.mem_filter.mp hxo).2⟩)
      exact hwy h1.symm
    have hwz_not_out : z ∉ outNbrsDf G V f w := fun hzo =>
      hzz' (Finset.card_le_one.mp ((hdeg1 w hwV).1.le : (outNbrsDf G V f w).card ≤ 1) z hzo z' hz'_out)
    obtain ⟨a, b, hab, _, _, hfab, hwdiff, hwout_ne⟩ := hdup w hwV
    have hxz_pair : ({x, z} : Finset (Fin N)) = nbrsIn G V w \ outNbrsDf G V f w := by
      refine Finset.eq_of_subset_of_card_le (fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨(mem_nbrsIn G).mpr ⟨hxV, hxw.symm⟩, hwx_not_out⟩
        · exact Finset.mem_sdiff.mpr ⟨(mem_nbrsIn G).mpr ⟨hzpt.1, hzpt.2.2.1.symm⟩, hwz_not_out⟩) ?_
      rw [Finset.card_pair hzx.symm, hwdiff, Finset.card_pair hab]
    have hfz_eq_fx : f z = f x := by
      have hx_in : x ∈ ({a, b} : Finset (Fin N)) := hwdiff ▸ hxz_pair ▸ Finset.mem_insert_self x {z}
      have hz_in' : z ∈ ({a, b} : Finset (Fin N)) := hwdiff ▸ hxz_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hz_in'
      rcases hx_in with rfl | rfl <;> rcases hz_in' with rfl | rfl <;> simp [hfab]
    have hfz'_eq_fy : f z' = f y := by
      have hne1 : f z' ≠ f w := (heq.1 w hwV z' hz'pt.2.1 hz'pt.2.2.1).symm
      have hx_in : x ∈ ({a, b} : Finset (Fin N)) := hwdiff ▸ hxz_pair ▸ Finset.mem_insert_self x {z}
      have hfx_a : f x = f a := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in; rcases hx_in with rfl | rfl; rfl; exact hfab.symm
      have hne2 : f z' ≠ f x := hfx_a.symm ▸ hwout_ne z' hz'_out
      exact thirdColor hfx_ne_fy.symm hfw_ne_fy.symm hfw_ne_fx.symm hne2 hne1
    -- `z` misses both `x` and `y` (`f z = f x` so `¬ G.Adj z x`, and `y → x` so `y`'s ONLY neighbor of color `f x` is `x`, hence `¬ G.Adj z y`!)
    have hna_zx : ¬ G.Adj z x := fun h => heq.1 z hzpt.1 x hxV h hfz_eq_fx
    have hna_zy : ¬ G.Adj z y := fun h => hzx (hmut.2.2.2.2 z ((mem_nbrsIn G).mpr ⟨hzpt.1, h.symm⟩) hfz_eq_fx)
    -- Show `f1 := swapColors f x y` satisfies: `swapColors f1 x y = f`, `IsMutualPair G V f1 x y`, AND `IsMutualPair G V f1 w z`!
    set f1 := swapColors f x y
    have hinv : swapColors f1 x y = f := by
      ext u; unfold f1 swapColors
      by_cases huy : u = y
      · subst huy; simp [hne_xy]
      · by_cases hux : u = x
        · subst hux; simp [hne_xy]
        · simp [hux, huy]
    have hf1_x : f1 x = f y := by unfold f1 swapColors; rw [Function.update_of_ne hne_xy, Function.update_self]
    have hf1_y : f1 y = f x := by unfold f1 swapColors; rw [Function.update_self]
    have hf1_o : ∀ u, u ≠ x → u ≠ y → f1 u = f u := fun u h1 h2 => by unfold f1 swapColors; rw [Function.update_of_ne h2, Function.update_of_ne h1]
    have hmut1_xy : IsMutualPair G V f1 x y := by
      constructor
      · refine ⟨hxV, hyV, hxy, fun u hu hfu => ?_⟩
        by_contra huy
        have hux : u ≠ x := (G.ne_of_adj ((mem_nbrsIn G).mp hu).2).symm
        rw [hf1_o u hux huy, hf1_y] at hfu
        exact heq.1 x hxV u ((mem_nbrsIn G).mp hu).1 ((mem_nbrsIn G).mp hu).2 hfu.symm
      · refine ⟨hyV, hxV, hxy.symm, fun u hu hfu => ?_⟩
        by_contra hux
        have huy : u ≠ y := (G.ne_of_adj ((mem_nbrsIn G).mp hu).2).symm
        rw [hf1_o u hux huy, hf1_x] at hfu
        exact heq.1 y hyV u ((mem_nbrsIn G).mp hu).1 ((mem_nbrsIn G).mp hu).2 hfu.symm
    have hmut1_wz : IsMutualPair G V f1 w z := by
      have hwx : w ≠ x := (G.ne_of_adj hxw).symm
      constructor
      · refine ⟨hwV, hzpt.1, hzpt.2.2.1.symm, fun u hu hfu => ?_⟩
        -- The two neighbors other than z both have color f y after the swap.
        have hna_wy : ¬ G.Adj w y := fun h => hno_tri x y w hxV hyV hwV hxy hxw h.symm
        have hf1_z : f1 z = f x := (hf1_o z hzx hzy).trans hfz_eq_fx
        by_cases hux : u = x
        · subst hux; rw [hf1_x, hf1_z] at hfu; exact absurd hfu.symm hfx_ne_fy
        · by_cases huy : u = y
          · subst huy; exact absurd ((mem_nbrsIn G).mp hu).2 hna_wy
          · rw [hf1_o u hux huy, hf1_z] at hfu
            by_cases huz' : u = z'
            · subst huz'; exact absurd (hfz'_eq_fy.symm.trans hfu) hfx_ne_fy.symm
            · -- `u ∈ nbrsIn G V w \ outNbrsDf G V f w = {x, z}`!
              have huNotOut : u ∉ outNbrsDf G V f w := fun huo =>
                huz' (Finset.card_le_one.mp ((hdeg1 w hwV).1.le : (outNbrsDf G V f w).card ≤ 1) u huo z' hz'_out)
              have : u ∈ ({x, z} : Finset (Fin N)) := hxz_pair.symm ▸ Finset.mem_sdiff.mpr ⟨hu, huNotOut⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.resolve_left hux
      · refine ⟨hzpt.1, hwV, hzpt.2.2.1, fun u hu hfu => ?_⟩
        have hux : u ≠ x := fun h => hna_zx (h ▸ ((mem_nbrsIn G).mp hu).2)
        have huy : u ≠ y := fun h => hna_zy (h ▸ ((mem_nbrsIn G).mp hu).2)
        rw [hf1_o u hux huy, hf1_o w hwx hwy] at hfu
        exact hzpt.2.2.2 u hu hfu
    exact hcore f1 x y w z (swapColors_mutual_equal G heq hmut).1 hf1_none (hinv ▸ hloc0) hmut1_xy hwN hwy hmut1_wz

/-- Unique successor in `D_f` for the 3-color regular case (`(outNbrsDf G V f u).card = 1`). -/
def succDf (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (f : Fin N → Fin 3) (u : Fin N) : Fin N :=
  ((outNbrsDf G V f u).sort (· ≤ ·)).headD u

/-- Trace the directed cycle of `succDf` starting at `u` (`fuel = V.card`). -/
def traceDfCycle (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (f : Fin N → Fin 3) (start : Fin N) :
    ℕ → Fin N → List (Fin N) → List (Fin N)
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
    let nxt := succDf G V f cur
    if nxt = start then acc ++ [cur]
    else traceDfCycle G V f start fuel nxt (acc ++ [cur])

/-- Rotate colors along a directed cycle `C` (`f' u := f (succDf u)` for `u ∈ C`). -/
def rotateDfCycle (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (f : Fin N → Fin 3) (C : List (Fin N)) : Fin N → Fin 3 :=
  fun u => if u ∈ C then f (succDf G V f u) else f u

/-- Matching-shift of Lemma 9.6 (`lem:threecycle`, lines 2527–2540):
given two equal-length cycles `C1 = [v0, v1, ..., v_{k-1}]` (`v0` matched to `w0`) and
`C2 = [w0, w1, ..., w_{k-1}]` where `v1` is matched to `w_{j-1}` (0-indexed: `v[0]-w[0]`, `v[1]-w[idx]`,
so `idx = j - 1`), swap `v[0] ↔ v[1]`, set `w[0] ↦ f v[0]`, and shift `w[idx .. k-1]` to their
successors' old colors (wrapping `w[k-1] ↦ old f w[0]`)! -/
def matchShiftThreeCycle (f : Fin N → Fin 3) (C1 C2 : List (Fin N)) (idx : ℕ) : Fin N → Fin 3 :=
  match C1, C2 with
  | v0 :: v1 :: _, w0 :: _ =>
    fun u =>
      if u = v0 then f v1
      else if u = v1 then f v0
      else if u = w0 then f v0
      else
        match C2.idxOf? u with
        | some t =>
          if ht : idx ≤ t ∧ t < C2.length then
            f (C2[(t + 1) % C2.length]'(Nat.mod_lt _ (by omega)))
          else f u
        | none => f u
  | _, _ => f

/-- **Complete 3-Color Regular Solver (`tryThreeCycle`, Lemma 9.6 `lem:threecycle`)**:
1. Try rotating every directed cycle `C` of `D_f` and running `trialSwaps G V 3 1`.
2. Try every adjacent cross-cycle pair `(v0, w0)` with `C1.length = C2.length`, running
   `matchShiftThreeCycle` + `tryLocalMoveA`! -/
def tryThreeCycle (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (f : Fin N → Fin 3) : Option (Fin N → Fin 3) :=
  -- Phase 1: rotate every directed cycle and run `trialSwaps` depth 1!
  match (V.sort (· ≤ ·)).findSome? fun u =>
    let C := traceDfCycle G V f u V.card u []
    let f' := rotateDfCycle G V f C
    if decide (IsEqualOn G V 3 f') then
      trialSwaps G V 3 1 f'
    else none with
  | some c' => some c'
  | none =>
    -- Phase 2: try every cross-cycle edge `(v0, w0)`!
    (V.sort (· ≤ ·)).findSome? fun v0 =>
      let C1 := traceDfCycle G V f v0 V.card v0 []
      match C1 with
      | _ :: v1 :: _ =>
        ((nbrsIn G V v0).sort (· ≤ ·)).findSome? fun w0 =>
          if w0 ∉ C1 then
            let C2 := traceDfCycle G V f w0 V.card w0 []
            if C2.length = C1.length then
              ((nbrsIn G V v1).sort (· ≤ ·)).findSome? fun wj =>
                match C2.idxOf? wj with
                | some idx =>
                  let f' := matchShiftThreeCycle f C1 C2 idx
                  if decide (IsEqualOn G V 3 f') then
                    tryLocalMoveA G V 3 f'
                  else none
                | none => none
            else none
          else none
      | _ => none

lemma tryThreeCycle_sound (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} {f c' : Fin N → Fin 3}
    (hcard : V.card = 3 * s) (hres : tryThreeCycle G V f = some c') :
    IsNearOn G V 3 c' := by
  unfold tryThreeCycle at hres
  generalize hp1 : (V.sort (· ≤ ·)).findSome? (fun u =>
    let C := traceDfCycle G V f u V.card u []
    let f' := rotateDfCycle G V f C
    if decide (IsEqualOn G V 3 f') then
      trialSwaps G V 3 1 f'
    else none) = p1 at hres
  cases p1 with
  | some c0 =>
    simp only [Option.some.injEq] at hres; subst c'
    obtain ⟨u, _, hu⟩ := List.exists_of_findSome?_eq_some hp1
    dsimp only at hu
    by_cases hc : IsEqualOn G V 3 (rotateDfCycle G V f (traceDfCycle G V f u V.card u []))
    · simp only [decide_eq_true hc, ↓reduceIte] at hu
      exact trialSwaps_sound G (by omega) hcard 1 _ c0 hc hu
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hu; cases hu
  | none =>
    dsimp only at hres
    obtain ⟨v0, _, hv0⟩ := List.exists_of_findSome?_eq_some hres
    cases hC1 : traceDfCycle G V f v0 V.card v0 [] with
    | nil => rw [hC1] at hv0; cases hv0
    | cons a tl => cases tl with
      | nil => rw [hC1] at hv0; cases hv0
      | cons v1 tl2 =>
        simp only [hC1] at hv0
        obtain ⟨w0, _, hw0⟩ := List.exists_of_findSome?_eq_some hv0
        by_cases hnot : w0 ∉ a :: v1 :: tl2
        · simp only [eq_true hnot, ↓reduceIte] at hw0
          by_cases hlen : (traceDfCycle G V f w0 V.card w0 []).length = (a :: v1 :: tl2).length
          · simp only [eq_true hlen, ↓reduceIte] at hw0
            obtain ⟨wj, _, hwj⟩ := List.exists_of_findSome?_eq_some hw0
            cases hidx : (traceDfCycle G V f w0 V.card w0 []).idxOf? wj with
            | none => rw [hidx] at hwj; cases hwj
            | some idx =>
              simp only [hidx] at hwj
              set f' := matchShiftThreeCycle f (a :: v1 :: tl2) (traceDfCycle G V f w0 V.card w0 []) idx
              by_cases hc : IsEqualOn G V 3 f'
              · simp only [decide_eq_true hc, ↓reduceIte] at hwj
                exact tryLocalMoveA_sound G (by omega) hcard hc hwj
              · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hwj; cases hwj
          · simp only [eq_false hlen, ↓reduceIte] at hw0; cases hw0
        · simp only [eq_false hnot, ↓reduceIte] at hw0; cases hw0

/-- Helper: properties of `succDf` and `traceDfCycle` in the 3-color regular case. -/
lemma succDf_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {f : Fin N → Fin 3}
    (hOre : HasOreOn G V 6) (hprop : IsProperOn G V 3 f)
    (hKfree : ∀ Q ⊆ V, Q.card = 3 → ¬ IsCliqueIn G Q)
    (hloc : tryLocalMoves G V 3 f = none) :
    (∀ u ∈ V, PointsTo G V f u (succDf G V f u)) ∧
    (∀ u ∈ V, succDf G V f u ∈ V) ∧
    (∀ u ∈ V, ∀ v ∈ V, PointsTo G V f u v ↔ v = succDf G V f u) ∧
    (∀ u ∈ V, ∀ v ∈ V, succDf G V f u = succDf G V f v → u = v) ∧
    (∀ u ∈ V, ∃ p ∈ V, succDf G V f p = u) := by
  obtain ⟨_, hdeg1, _, _⟩ := regular_of_Kfree_no_local G (by omega) hOre hprop hKfree hloc
  have hpt : ∀ u ∈ V, PointsTo G V f u (succDf G V f u) := fun u hu => by
    have hcard1 : (outNbrsDf G V f u).card = 1 := (hdeg1 u hu).1
    have hlen1 : ((outNbrsDf G V f u).sort (· ≤ ·)).length = 1 := by rw [Finset.length_sort]; exact hcard1
    cases hs : (outNbrsDf G V f u).sort (· ≤ ·) with
    | nil => rw [hs] at hlen1; simp at hlen1
    | cons w tl =>
      have hsucc : succDf G V f u = w := by unfold succDf; rewrite [hs]; rfl
      rw [hsucc]
      have hw : w ∈ outNbrsDf G V f u := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ List.mem_cons_self)
      exact (Finset.mem_filter.mp hw).2
  have hmem : ∀ u ∈ V, succDf G V f u ∈ V := fun u hu => (hpt u hu).2.1
  have hiff : ∀ u ∈ V, ∀ v ∈ V, PointsTo G V f u v ↔ v = succDf G V f u := fun u hu v hv => by
    constructor
    · intro hp
      have hv_out : v ∈ outNbrsDf G V f u := Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hv, hp.2.2.1⟩, hp⟩
      have hs_out : succDf G V f u ∈ outNbrsDf G V f u :=
        Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hmem u hu, (hpt u hu).2.2.1⟩, hpt u hu⟩
      exact Finset.card_le_one.mp (by rw [(hdeg1 u hu).1]) v hv_out (succDf G V f u) hs_out
    · rintro rfl; exact hpt u hu
  have hinj : ∀ u ∈ V, ∀ v ∈ V, succDf G V f u = succDf G V f v → u = v := fun u hu v hv heq => by
    set w := succDf G V f u
    have hwV : w ∈ V := hmem u hu
    have hu_in : u ∈ inNbrsDf G V f w := Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hu, (hpt u hu).2.2.1.symm⟩, hpt u hu⟩
    have hv_in : v ∈ inNbrsDf G V f w :=
      Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hv, (heq ▸ hpt v hv).2.2.1.symm⟩, heq ▸ hpt v hv⟩
    exact Finset.card_le_one.mp (by rw [(hdeg1 w hwV).2]) u hu_in v hv_in
  have hsurj : ∀ u ∈ V, ∃ p ∈ V, succDf G V f p = u := fun u hu => by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [(hdeg1 u hu).2]; omega : 0 < (inNbrsDf G V f u).card)
    have ⟨hpN, hppt⟩ := Finset.mem_filter.mp hp
    have hpV : p ∈ V := ((mem_nbrsIn G).mp hpN).1
    exact ⟨p, hpV, ((hiff p hpV u hu).mp hppt).symm⟩
  exact ⟨hpt, hmem, hiff, hinj, hsurj⟩

/-- Tracing a permutation `g` of `V` via `traceDfCycle` produces a `Nodup` cycle of `g` of length `1 ≤ k ≤ V.card`! -/
lemma traceDfCycle_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {f : Fin N → Fin 3}
    (hmem : ∀ u ∈ V, succDf G V f u ∈ V)
    (hinj : ∀ u ∈ V, ∀ v ∈ V, succDf G V f u = succDf G V f v → u = v)
    {start : Fin N} (hstart : start ∈ V) :
    let C := traceDfCycle G V f start V.card start []
    C.Nodup ∧ 1 ≤ C.length ∧ (∀ x ∈ C, x ∈ V) ∧
    (∀ h0 : 0 < C.length, C[0]'h0 = start) ∧
    (∀ i (hi : i < C.length), succDf G V f (C[i]'hi) = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
  set g := succDf G V f
  have hg_iter_mem : ∀ k : ℕ, g^[k] start ∈ V := fun k => by
    induction k with
    | zero => exact hstart
    | succ k ih => rw [Function.iterate_succ_apply']; exact hmem _ ih
  -- Since `V` is finite, `t ↦ g^[t] start` cannot be injective on `Fin (V.card + 1)`, so some `a < b ≤ V.card` collide;
  -- by injectivity of `g` on `V`, `g^[b - a] start = start`, so there exists `1 ≤ k ≤ V.card` with `g^[k] start = start`!
  have hex_per : ∃ k : ℕ, 1 ≤ k ∧ k ≤ V.card ∧ g^[k] start = start := by
    by_contra hno; push Not at hno
    have hmap_sub : (Finset.range (V.card + 1)).image (fun t => g^[t] start) ⊆ V := fun x hx => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact hg_iter_mem t
    have hinj_t : Set.InjOn (fun t => g^[t] start) (Finset.range (V.card + 1) : Set ℕ) := by
      intro a ha b hb heq
      have ha' : a ≤ V.card := by simp only [Finset.mem_coe, Finset.mem_range] at ha; omega
      have hb' : b ≤ V.card := by simp only [Finset.mem_coe, Finset.mem_range] at hb; omega
      have hcancel : ∀ d t : ℕ, g^[t + d] start = g^[t] start → g^[d] start = start := by
        intro d t; induction t with
        | zero => simp
        | succ t iht =>
          intro h
          have h1 : g (g^[t + d] start) = g (g^[t] start) := by
            simpa [Nat.succ_add, Function.iterate_succ_apply'] using h
          exact iht (hinj _ (hg_iter_mem _) _ (hg_iter_mem _) h1)
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have := hcancel (b - a) a (by rw [show a + (b - a) = b by omega]; exact heq.symm)
        exact absurd this (hno (b - a) (by omega) (by omega))
      · rfl
      · have := hcancel (a - b) b (by rw [show b + (a - b) = a by omega]; exact heq)
        exact absurd this (hno (a - b) (by omega) (by omega))
    have hcard_le := Finset.card_le_card hmap_sub
    rw [Finset.card_image_of_injOn hinj_t, Finset.card_range] at hcard_le; omega
  -- Let `k` be the MINIMUM positive period (`1 ≤ k ≤ V.card`, `g^[k] start = start`, `∀ j, 1 ≤ j < k → g^[j] start ≠ start`).
  have hex_nat : ∃ m : ℕ, g^[m + 1] start = start := by
    obtain ⟨k, hk1, _, hkeq⟩ := hex_per; exact ⟨k - 1, by rwa [show k - 1 + 1 = k by omega]⟩
  set m0 := Nat.find hex_nat
  set k := m0 + 1
  have hk_eq : g^[k] start = start := Nat.find_spec hex_nat
  have hk_min : ∀ j : ℕ, 1 ≤ j → j < k → g^[j] start ≠ start := fun j hj1 hjk => by
    have hlt : j - 1 < m0 := by omega
    have hspec := Nat.find_min hex_nat hlt
    rwa [show j - 1 + 1 = j by omega] at hspec
  have hk_le : k ≤ V.card := by
    obtain ⟨k', hk'1, hk'le, hk'eq⟩ := hex_per
    have h1 : m0 ≤ k' - 1 := Nat.find_min' hex_nat (by rwa [show k' - 1 + 1 = k' by omega])
    omega
  -- Prove by induction on `rem` that `traceDfCycle G V f start fuel (g^[t] start) acc = acc ++ (List.range rem).map (fun d => g^[t + d] start)`
  -- when `t + rem = k`, `1 ≤ rem`, and `rem ≤ fuel`!
  have htrace : ∀ (rem : ℕ) (fuel t : ℕ) (acc : List (Fin N)),
      1 ≤ rem → rem ≤ fuel → t + rem = k →
      traceDfCycle G V f start fuel (g^[t] start) acc =
        acc ++ (List.range rem).map (fun d => g^[t + d] start) := by
    intro rem; induction rem with
    | zero => intro _ _ _ h1; omega
    | succ rem ih =>
      intro fuel t acc _ hrf htk
      cases fuel with
      | zero => omega
      | succ fuel =>
        unfold traceDfCycle
        have hnxt : succDf G V f (g^[t] start) = g^[t + 1] start := (Function.iterate_succ_apply' g t start).symm
        dsimp only
        rw [hnxt]
        cases rem with
        | zero =>
          have ht1 : t + 1 = k := by omega
          rw [ht1, hk_eq]; simp
        | succ rem' =>
          have hne : g^[t + 1] start ≠ start := hk_min (t + 1) (by omega) (by omega)
          simp only [eq_false hne, ↓reduceIte]
          rw [ih fuel (t + 1) (acc ++ [g^[t] start]) (by omega) (by omega) (by omega)]
          rw [List.append_assoc]; congr 1
          rw [List.range_succ_eq_map (n := rem' + 1), List.map_cons, List.map_map]
          simp only [Nat.add_zero, List.singleton_append, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
  have hC_eq : traceDfCycle G V f start V.card start [] = (List.range k).map (fun d => g^[d] start) := by
    have h0 := htrace k V.card 0 [] (by omega) hk_le (by omega)
    simpa using h0
  let P (C : List (Fin N)) := C.Nodup ∧ 1 ≤ C.length ∧ (∀ x ∈ C, x ∈ V) ∧
    (∀ h0 : 0 < C.length, C[0]'h0 = start) ∧
    (∀ i (hi : i < C.length), g (C[i]'hi) = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))
  change P (traceDfCycle G V f start V.card start [])
  rw [hC_eq]
  unfold P
  have hnd : ((List.range k).map (fun d => g^[d] start)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    have ha' : i.val < k := by simpa using i.isLt
    have hb' : j.val < k := by simpa using j.isLt
    simp only [List.getElem_map, List.getElem_range] at heq
    apply Fin.ext
    generalize i.val = a at ha' heq ⊢
    generalize j.val = b at hb' heq ⊢
    have hcancel : ∀ d t : ℕ, g^[t + d] start = g^[t] start → g^[d] start = start := by
      intro d t; induction t with
      | zero => simp
      | succ t iht =>
        intro h
        have h1 : g (g^[t + d] start) = g (g^[t] start) := by
          simpa [Nat.succ_add, Function.iterate_succ_apply'] using h
        exact iht (hinj _ (hg_iter_mem _) _ (hg_iter_mem _) h1)
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd (hcancel (b - a) a (by rw [show a + (b - a) = b by omega]; exact heq.symm))
        (hk_min (b - a) (by omega) (by omega))
    · rfl
    · exact absurd (hcancel (a - b) b (by rw [show b + (a - b) = a by omega]; exact heq))
        (hk_min (a - b) (by omega) (by omega))
  refine ⟨hnd, by simp [k], fun x hx => ?_, fun _ => by simp, fun i hi => ?_⟩
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx; exact hg_iter_mem d
  · have hilt : i < k := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    change g (g^[i] start) = g^[(i + 1) % k] start
    rw [← Function.iterate_succ_apply' g i start]
    change g^[i + 1] start = g^[(i + 1) % k] start
    by_cases hlast : i + 1 = k
    · rewrite [hlast, Nat.mod_self, hk_eq]; rfl
    · rw [Nat.mod_eq_of_lt (by omega)]

private lemma next_index_cases {k i : ℕ} (hi : i < k) :
    (i + 1) % k = i + 1 ∨ ((i + 1) % k = 0 ∧ i + 1 = k) := by
  by_cases h : i + 1 < k
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · have he : i + 1 = k := by omega
    exact Or.inr ⟨by rw [he, Nat.mod_self], he⟩

private lemma elemEq {α : Type} {C : List α} {i j : ℕ} {hi : i < C.length}
    {hj : j < C.length} (h : i = j) : C[i]'hi = C[j]'hj := by
  subst j
  rfl

set_option maxHeartbeats 6000000 in
/-- **Lemma 9.6 (`lem:threecycle`)**: In the 3-color regular `K_3`-free case (`V` nonempty),
if `trialSwaps G V 3 1 f = none`, then `tryThreeCycle G V f` MUST succeed (`≠ none`)! -/
theorem tryThreeCycle_complete (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {f : Fin N → Fin 3}
    (hOre : HasOreOn G V 6) (heq : IsEqualOn G V 3 f)
    (hKfree : ∀ Q ⊆ V, Q.card = 3 → ¬ IsCliqueIn G Q)
    (hVne : V.Nonempty)
    (hnone : trialSwaps G V 3 1 f = none) :
    tryThreeCycle G V f ≠ none := by
  intro htc_none
  have hloc := trialSwaps_none_local G hnone
  obtain ⟨hreg, _, _, hdup⟩ := regular_of_Kfree_no_local G (by omega) hOre heq.1 hKfree hloc
  obtain ⟨hpt, hmem, hiff, hinj, hsurj⟩ := succDf_spec G hOre heq.1 hKfree hloc
  have hnomut := no_mutual_pair_r3 G hOre heq hKfree hnone
  set g := succDf G V f
  -- Helper: cycle of any `u ∈ V`!
  let cyc (u : Fin N) : List (Fin N) := traceDfCycle G V f u V.card u []
  have hcyc : ∀ u ∈ V, (cyc u).Nodup ∧ 1 ≤ (cyc u).length ∧ (∀ x ∈ cyc u, x ∈ V) ∧
      (∀ h0 : 0 < (cyc u).length, (cyc u)[0]'h0 = u) ∧
      (∀ i (hi : i < (cyc u).length), g ((cyc u)[i]'hi) = (cyc u)[(i + 1) % (cyc u).length]'(Nat.mod_lt _ (by omega))) :=
    fun u hu => traceDfCycle_spec G hmem hinj hu
  have hstart_mem : ∀ u ∈ V, u ∈ cyc u := fun u hu => by
    have hm : (cyc u)[0]'((hcyc u hu).2.1) ∈ cyc u := List.getElem_mem (hcyc u hu).2.1
    rw [(hcyc u hu).2.2.2.1 (hcyc u hu).2.1] at hm
    exact hm
  have hget : ∀ u ∈ V, ∀ i (hi : i < (cyc u).length), (cyc u)[i]'hi = g^[i] u := by
    intro u hu i
    induction i with
    | zero => exact fun hi => (hcyc u hu).2.2.2.1 hi
    | succ i ih =>
      intro hi
      have hi' : i < (cyc u).length := by omega
      rw [Function.iterate_succ_apply', ← ih hi', (hcyc u hu).2.2.2.2 i hi']
      exact elemEq (Nat.mod_eq_of_lt hi).symm
  -- Helper: closedness under `g` and `g⁻¹`, and disjointness/equality of cycles!
  have hcyc_g_mem : ∀ u ∈ V, ∀ x ∈ cyc u, g x ∈ cyc u := fun u hu x hx => by
    obtain ⟨_, _, _, _, hstep⟩ := hcyc u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [hstep i hi]; exact List.getElem_mem (Nat.mod_lt _ (by omega))
  have hcyc_g_inv : ∀ u ∈ V, ∀ x ∈ V, g x ∈ cyc u → x ∈ cyc u := fun u hu x hx hgx => by
    obtain ⟨_, hlen, hsub, _, hstep⟩ := hcyc u hu
    obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hgx
    set k := (cyc u).length
    set j := (i + k - 1) % k
    have hj : j < k := Nat.mod_lt _ (by omega)
    have hstepj := hstep j hj
    have hj1 : (j + 1) % k = i := by
      dsimp only [j]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + k - 1 + 1 = i + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hgj : g ((cyc u)[j]'hj) = g x := by
      exact hstepj.trans ((elemEq (hi := Nat.mod_lt (j + 1) (show 0 < k by omega))
        (hj := hi) (C := cyc u) hj1).trans hgi)
    rw [← hinj _ (hsub _ (List.getElem_mem hj)) x hx hgj]
    exact List.getElem_mem hj
  have hcyc_same_set : ∀ u ∈ V, ∀ v ∈ cyc u, (∀ x, x ∈ cyc v ↔ x ∈ cyc u) ∧ (cyc v).length = (cyc u).length := by
    intro u hu v hv
    have hvV : v ∈ V := (hcyc u hu).2.2.1 v hv
    have hiter_in : ∀ w ∈ V, ∀ a ∈ cyc w, ∀ t : ℕ, g^[t] a ∈ cyc w := fun w hw a ha t => by
      induction t with
      | zero => exact ha
      | succ t ih => rw [Function.iterate_succ_apply']; exact hcyc_g_mem w hw _ ih
    have hsub1 : ∀ x, x ∈ cyc v → x ∈ cyc u := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [hget v hvV i hi]
      exact hiter_in u hu v hv i
    have hu_in_v : u ∈ cyc v := by
      obtain ⟨_, hlen, _, h0, hstep⟩ := hcyc u hu
      obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp hv
      have hget_mod : ∀ t : ℕ, g^[t] ((cyc u)[i]'hi) = (cyc u)[(i + t) % (cyc u).length]'(Nat.mod_lt _ (by omega)) := by
        intro t; induction t with
        | zero => simp [Nat.mod_eq_of_lt hi]
        | succ t iht =>
          rw [Function.iterate_succ_apply', iht, hstep _ (Nat.mod_lt _ (by omega))]
          have hm : ((i + t) % (cyc u).length + 1) % (cyc u).length =
              (i + (t + 1)) % (cyc u).length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          exact elemEq hm
      have hback := hget_mod ((cyc u).length - i)
      have hm : (i + ((cyc u).length - i)) % (cyc u).length = 0 := by
        rw [show i + ((cyc u).length - i) = (cyc u).length by omega, Nat.mod_self]
      have hback' : g^[(cyc u).length - i] v = u := by
        rw [← hvi, hback]
        exact (elemEq (C := cyc u) (hi := Nat.mod_lt _ hlen) (hj := hlen) hm).trans (h0 hlen)
      rw [← hback']
      exact hiter_in v hvV v (hstart_mem v hvV) _
    have hsub2 : ∀ x, x ∈ cyc u → x ∈ cyc v := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [hget u hu i hi]
      exact hiter_in v hvV u hu_in_v i
    have hiff_set : ∀ x, x ∈ cyc v ↔ x ∈ cyc u := fun x => ⟨hsub1 x, hsub2 x⟩
    refine ⟨hiff_set, ?_⟩
    have hfin : (cyc v).toFinset = (cyc u).toFinset := by ext x; simp [hiff_set]
    have h1 := congrArg Finset.card hfin
    rw [List.toFinset_card_of_nodup (hcyc v hvV).1, List.toFinset_card_of_nodup (hcyc u hu).1] at h1
    exact h1
  -- Structural facts on EVERY cycle `C = cyc u` (`u ∈ V`):
  -- (a) `C.length ≥ 6`, `3 ∣ C.length`,
  -- (b) `f (C[i]) = f (C[i % 3])` and `f (C[0]), f (C[1]), f (C[2])` are 3 distinct colors,
  -- (c) `C` is chordless: `∀ i j, G.Adj C[i] C[j] → j = (i+1)%k ∨ i = (j+1)%k`,
  -- (d) Every `x ∈ C` has a unique external neighbor `ext x ∈ V \ C` with `f (ext x) = f (pred x)`!
  have hcyc_struct : ∀ u ∈ V,
      let C := cyc u
      let k := C.length
      6 ≤ k ∧ k % 3 = 0 ∧
      (∀ i (hi : i < k), f (C[i]'hi) ≠ f (C[(i + 1) % k]'(Nat.mod_lt _ (by omega))) ∧
        f (C[i]'hi) ≠ f (C[(i + 2) % k]'(Nat.mod_lt _ (by omega))) ∧
        f (C[(i + 1) % k]'(Nat.mod_lt _ (by omega))) ≠ f (C[(i + 2) % k]'(Nat.mod_lt _ (by omega)))) ∧
      (∀ i (hi : i < k), f (C[(i + 3) % k]'(Nat.mod_lt _ (by omega))) = f (C[i]'hi)) ∧
      (∀ i (hi : i < k) j (hj : j < k), G.Adj (C[i]'hi) (C[j]'hj) → j = (i + 1) % k ∨ i = (j + 1) % k) := by
    intro u hu
    obtain ⟨hnd, hlen1, hsub, _, hstep⟩ := hcyc u hu
    set C := cyc u
    set k := C.length
    have hstep_pt : ∀ i (hi : i < k) j (hj : j < k), (i + 1) % k = j →
        PointsTo G V f (C[i]'hi) (C[j]'hj) := by
      intro i hi j hj hij
      apply (hiff _ (hsub _ (List.getElem_mem hi)) _ (hsub _ (List.getElem_mem hj))).mpr
      rw [hstep i hi]
      exact elemEq hij.symm
    have hk_ne1 : k ≠ 1 := by
      intro hk
      have hp := hstep_pt 0 hlen1 0 hlen1 (by rewrite [hk]; rfl)
      exact G.loopless.irrefl _ hp.2.2.1
    have hk_ne2 : k ≠ 2 := by
      intro hk
      have h1 : 1 < k := by omega
      exact hnomut _ _ ⟨hstep_pt 0 hlen1 1 h1 (by rewrite [hk]; rfl),
        hstep_pt 1 h1 0 hlen1 (by rewrite [hk]; rfl)⟩
    have hk3 : 3 ≤ k := by omega
    have hC3 : 3 ≤ C.length := hk3
    have htri_cols : ∀ i (hi : i < k),
        f (C[i]'hi) ≠ f (C[(i + 1) % k]'(Nat.mod_lt _ (by omega))) ∧
        f (C[i]'hi) ≠ f (C[(i + 2) % k]'(Nat.mod_lt _ (by omega))) ∧
        f (C[(i + 1) % k]'(Nat.mod_lt _ (by omega))) ≠ f (C[(i + 2) % k]'(Nat.mod_lt _ (by omega))) := by
      intro i hi
      have hpt1 : PointsTo G V f (C[i]'hi) (C[(i + 1) % k]'(Nat.mod_lt _ (by omega))) :=
        hstep_pt i hi _ (Nat.mod_lt _ (by omega)) rfl
      have hpt2 : PointsTo G V f (C[(i + 1) % k]'(Nat.mod_lt _ (by omega))) (C[(i + 2) % k]'(Nat.mod_lt _ (by omega))) := by
        have hmod : ((i + 1) % k + 1) % k = (i + 2) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        exact hstep_pt _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) hmod
      have hc1 : f (C[i]'hi) ≠ f (C[(i + 1) % k]'(Nat.mod_lt _ (by omega))) :=
        heq.1 _ hpt1.1 _ hpt1.2.1 hpt1.2.2.1
      have hc2 : f (C[(i + 1) % k]'(Nat.mod_lt _ (by omega))) ≠ f (C[(i + 2) % k]'(Nat.mod_lt _ (by omega))) :=
        heq.1 _ hpt2.1 _ hpt2.2.1 hpt2.2.2.1
      have hc3 : f (C[i]'hi) ≠ f (C[(i + 2) % k]'(Nat.mod_lt _ (by omega))) := fun heqc => by
        have heqv : C[i]'hi = C[(i + 2) % k]'(Nat.mod_lt _ (by omega)) :=
          hpt2.2.2.2 (C[i]'hi) ((mem_nbrsIn G).mpr ⟨hpt1.1, hpt1.2.2.1.symm⟩) heqc
        have hinjC := List.nodup_iff_injective_getElem.mp hnd
        have hi_eq := congrArg Fin.val (hinjC (a₁ := ⟨i, hi⟩) (a₂ := ⟨(i + 2) % k, Nat.mod_lt _ (by omega)⟩) heqv)
        dsimp only at hi_eq
        by_cases hlt : i + 2 < k
        · rw [Nat.mod_eq_of_lt hlt] at hi_eq; omega
        · have : (i + 2) % k = i + 2 - k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [this] at hi_eq; omega
      exact ⟨hc1, hc3, hc2⟩
    have hper3 : ∀ i (hi : i < k), f (C[(i + 3) % k]'(Nat.mod_lt _ (by omega))) = f (C[i]'hi) := by
      intro i hi
      have h1 := htri_cols i hi
      have h2 := htri_cols ((i + 1) % k) (Nat.mod_lt _ (by omega))
      have hm1 : ((i + 1) % k + 1) % k = (i + 2) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hm2 : ((i + 1) % k + 2) % k = (i + 3) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have ha : f (C[(i + 3) % k]'(Nat.mod_lt _ (by omega))) ≠ f (C[(i + 1) % k]'(Nat.mod_lt _ (by omega))) := by
        simpa only [hm2] using h2.2.1.symm
      have hb : f (C[(i + 3) % k]'(Nat.mod_lt _ (by omega))) ≠ f (C[(i + 2) % k]'(Nat.mod_lt _ (by omega))) := by
        simpa only [hm1, hm2] using h2.2.2.symm
      exact thirdColor h1.1 h1.2.1 h1.2.2 ha hb
    have hmod3 : ∀ t : ℕ, f (C[t % k]'(Nat.mod_lt _ (by omega))) = f (C[(t % 3) % k]'(Nat.mod_lt _ (by omega))) := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t iht =>
        by_cases hlt : t < 3
        · simp only [Nat.mod_eq_of_lt hlt]
        · have h1 := hper3 ((t - 3) % k) (Nat.mod_lt _ (by omega))
          have hm : ((t - 3) % k + 3) % k = t % k := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t - 3 + 3 = t by omega]
          have h2 : f (C[t % k]'(Nat.mod_lt _ (by omega))) = f (C[(t - 3) % k]'(Nat.mod_lt _ (by omega))) := by
            simpa only [hm] using h1
          rw [h2, iht (t - 3) (by omega)]
          have : (t - 3) % 3 = t % 3 := by omega
          simp only [this]
    have hdiv3 : k % 3 = 0 := by
      have hk0 := hmod3 k
      simp only [Nat.mod_self] at hk0
      have htri0 := htri_cols 0 (by omega)
      rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
      · exact h0
      · simp only [h1] at hk0; exact absurd hk0 htri0.1
      · simp only [h2] at hk0; exact absurd hk0 htri0.2.1
    have hk_ne3 : k ≠ 3 := fun hk3' => by
      have he01 := (hstep_pt 0 hlen1 1 (by omega) (by rewrite [hk3']; rfl)).2.2.1
      have he12 := (hstep_pt 1 (by omega) 2 (by omega) (by rewrite [hk3']; rfl)).2.2.1
      have he20 := (hstep_pt 2 (by omega) 0 hlen1 (by rewrite [hk3']; rfl)).2.2.1
      have hne01 : C[0]'(by omega) ≠ C[1]'(by omega) := G.ne_of_adj he01
      have hne02 : C[0]'(by omega) ≠ C[2]'(by omega) := (G.ne_of_adj he20).symm
      have hne12 : C[1]'(by omega) ≠ C[2]'(by omega) := G.ne_of_adj he12
      refine hKfree {C[0]'(by omega), C[1]'(by omega), C[2]'(by omega)}
        (Finset.insert_subset (hsub _ (List.getElem_mem (by omega)))
          (Finset.insert_subset (hsub _ (List.getElem_mem (by omega))) (Finset.singleton_subset_iff.mpr (hsub _ (List.getElem_mem (by omega))))))
        (by rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]) ?_
      intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals first | exact absurd rfl hab | assumption | exact SimpleGraph.Adj.symm (by assumption)
    have hk6 : 6 ≤ k := by omega
    have hchord : ∀ i (hi : i < k) j (hj : j < k), G.Adj (C[i]'hi) (C[j]'hj) → j = (i + 1) % k ∨ i = (j + 1) % k := by
      intro i hi j hj hadj
      by_contra hneither; push Not at hneither
      -- Look at `C[i]`: `C[j]` is NOT `succ(C[i])`, so `f(C[j])` equals the duplicated color at `C[i]`, which is `f(pred(C[i]))`!
      set pi := (i + k - 1) % k
      have hpi : pi < k := Nat.mod_lt _ (by omega)
      have hpi_succ : (pi + 1) % k = i := by
        dsimp only [pi]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + k - 1 + 1 = i + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hpi_adj : G.Adj (C[pi]'hpi) (C[i]'hi) := by
        exact (hstep_pt pi hpi i hi hpi_succ).2.2.1
      have hinjC := List.nodup_iff_injective_getElem.mp hnd
      have hpi_ne_s : C[pi]'hpi ≠ C[(i + 1) % k]'(Nat.mod_lt _ (by omega)) := fun h => by
        have := congrArg Fin.val (hinjC (a₁ := ⟨pi, hpi⟩) (a₂ := ⟨(i + 1) % k, Nat.mod_lt _ (by omega)⟩) h)
        change pi = (i + 1) % k at this
        have hprev := next_index_cases hpi
        have hnext := next_index_cases hi
        omega
      have hj_ne_s : C[j]'hj ≠ C[(i + 1) % k]'(Nat.mod_lt _ (by omega)) := fun h => by
        have := congrArg Fin.val (hinjC (a₁ := ⟨j, hj⟩) (a₂ := ⟨(i + 1) % k, Nat.mod_lt _ (by omega)⟩) h)
        dsimp only at this; exact hneither.1 this
      obtain ⟨a, b, _, _, _, hfab, hdiff, _⟩ := hdup (C[i]'hi) (hsub _ (List.getElem_mem hi))
      have hnot_out : ∀ w, w ∈ nbrsIn G V (C[i]'hi) → w ≠ C[(i + 1) % k]'(Nat.mod_lt _ (by omega)) → w ∈ ({a, b} : Finset (Fin N)) := by
        intro w hw hne
        have : w ∈ nbrsIn G V (C[i]'hi) \ outNbrsDf G V f (C[i]'hi) := Finset.mem_sdiff.mpr ⟨hw, fun hwo => by
          have hp := (Finset.mem_filter.mp hwo).2
          have := (hiff _ (hsub _ (List.getElem_mem hi)) w ((mem_nbrsIn G).mp hw).1).mp hp
          rw [hstep i hi] at this; exact hne this⟩
        rwa [hdiff] at this
      have hpi_ab := hnot_out _ ((mem_nbrsIn G).mpr ⟨hsub _ (List.getElem_mem hpi), hpi_adj.symm⟩) hpi_ne_s
      have hj_ab := hnot_out _ ((mem_nbrsIn G).mpr ⟨hsub _ (List.getElem_mem hj), hadj⟩) hj_ne_s
      have hfj_eq_fpi : f (C[j]'hj) = f (C[pi]'hpi) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpi_ab hj_ab
        rcases hpi_ab with h1 | h1 <;> rcases hj_ab with h2 | h2 <;> rw [h1, h2] <;> simp [hfab]
      -- Since `f(C[j]) = f(C[pi])` and `f` has period 3 (bijective on `0, 1, 2` mod 3!), `j % 3 = pi % 3`, so `(j+1) % 3 = i % 3`!
      have hj_mod3 : j % 3 = pi % 3 := by
        have h1 := hmod3 j; simp only [Nat.mod_eq_of_lt hj] at h1
        have h2 := hmod3 pi; simp only [Nat.mod_eq_of_lt hpi] at h2
        rw [h1, h2] at hfj_eq_fpi
        have ht0 := htri_cols 0 (by omega)
        have ht01 : f (C[0 % k]'(Nat.mod_lt _ (by omega))) ≠ f (C[1 % k]'(Nat.mod_lt _ (by omega))) := by
          simpa only [Nat.zero_mod] using ht0.1
        have ht02 : f (C[0 % k]'(Nat.mod_lt _ (by omega))) ≠ f (C[2 % k]'(Nat.mod_lt _ (by omega))) := by
          simpa only [Nat.zero_mod] using ht0.2.1
        rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with hjm | hjm | hjm <;>
          rcases (by omega : pi % 3 = 0 ∨ pi % 3 = 1 ∨ pi % 3 = 2) with hpm | hpm | hpm <;>
            simp only [hjm, hpm] at hfj_eq_fpi ⊢
        all_goals first
          | exact absurd hfj_eq_fpi ht01
          | exact absurd hfj_eq_fpi ht02
          | exact absurd hfj_eq_fpi ht0.2.2
          | exact absurd hfj_eq_fpi.symm ht01
          | exact absurd hfj_eq_fpi.symm ht02
          | exact absurd hfj_eq_fpi.symm ht0.2.2
      have hj1_eq_fi : f (C[(j + 1) % k]'(Nat.mod_lt _ (by omega))) = f (C[i]'hi) := by
        have h1 := hmod3 (j + 1)
        have h2 := hmod3 i; simp only [Nat.mod_eq_of_lt hi] at h2
        have h3 : (j + 1) % 3 = i % 3 := by
          have : (pi + 1) % 3 = i % 3 := by
            have := congrArg (· % 3) hpi_succ
            rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hdiv3)] at this; exact this
          omega
        rw [h1, h2]
        simp only [h3]
      -- Now `C[j] → C[(j + 1) % k]` AND `G.Adj C[j] C[i]` with `f(C[i]) = f(C[(j + 1) % k])` ⇒ `C[i] = C[(j + 1) % k]`!
      have hptj : PointsTo G V f (C[j]'hj) (C[(j + 1) % k]'(Nat.mod_lt _ (by omega))) :=
        hstep_pt j hj _ (Nat.mod_lt _ (by omega)) rfl
      have heqv := hptj.2.2.2 (C[i]'hi) ((mem_nbrsIn G).mpr ⟨hsub _ (List.getElem_mem hi), hadj.symm⟩) hj1_eq_fi.symm
      have hi_eq := congrArg Fin.val (hinjC (a₁ := ⟨i, hi⟩) (a₂ := ⟨(j + 1) % k, Nat.mod_lt _ (by omega)⟩) heqv)
      dsimp only at hi_eq
      exact hneither.2 hi_eq
    exact ⟨hk6, hdiv3, htri_cols, hper3, hchord⟩
  -- Helper: unique external neighbor of any `x ∈ C = cyc u`, and `f (ext) = f (pred)`!
  have hex_ext : ∀ u ∈ V, ∀ i (hi : i < (cyc u).length),
      ∃ y ∈ nbrsIn G V ((cyc u)[i]'hi), y ∉ cyc u ∧
        (∀ w ∈ nbrsIn G V ((cyc u)[i]'hi), w ∉ cyc u → w = y) ∧
        f y = f ((cyc u)[(i + (cyc u).length - 1) % (cyc u).length]'(Nat.mod_lt _ (by omega))) := by
    intro u hu i hi
    obtain ⟨hnd, _, hsub, _, hstep⟩ := hcyc u hu
    obtain ⟨hk6, _, _, _, hchord⟩ := hcyc_struct u hu
    set C := cyc u; set k := C.length
    set pi := (i + k - 1) % k; set si := (i + 1) % k
    have hpi : pi < k := Nat.mod_lt _ (by omega)
    have hsi : si < k := Nat.mod_lt _ (by omega)
    have hpi_succ : (pi + 1) % k = i := by
      dsimp only [pi]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + k - 1 + 1 = i + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hpi_adj : G.Adj (C[pi]'hpi) (C[i]'hi) := by
      have hs : g (C[pi]'hpi) = C[i]'hi :=
        (hstep pi hpi).trans (elemEq hpi_succ)
      exact ((hiff _ (hsub _ (List.getElem_mem hpi)) _ (hsub _ (List.getElem_mem hi))).mpr hs.symm).2.2.1
    have hsi_adj : G.Adj (C[i]'hi) (C[si]'hsi) :=
      ((hiff _ (hsub _ (List.getElem_mem hi)) _ (hsub _ (List.getElem_mem hsi))).mpr
        (hstep i hi).symm).2.2.1
    have hinjC := List.nodup_iff_injective_getElem.mp hnd
    have hne_ps : C[pi]'hpi ≠ C[si]'hsi := fun h => by
      have := congrArg Fin.val (hinjC (a₁ := ⟨pi, hpi⟩) (a₂ := ⟨si, hsi⟩) h)
      change pi = (i + 1) % k at this
      have hprev := next_index_cases hpi
      have hnext := next_index_cases hi
      omega
    have hsub_ps : ({C[pi]'hpi, C[si]'hsi} : Finset (Fin N)) ⊆ nbrsIn G V (C[i]'hi) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (mem_nbrsIn G).mpr ⟨hsub _ (List.getElem_mem hpi), hpi_adj.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hsub _ (List.getElem_mem hsi), hsi_adj⟩
    have hdiff1 : (nbrsIn G V (C[i]'hi) \ {C[pi]'hpi, C[si]'hsi}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub_ps, Finset.card_pair hne_ps]
      have := hreg _ (hsub _ (List.getElem_mem hi)); unfold degIn at this; omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hdiff1
    have hy_mem := Finset.mem_sdiff.mp (show y ∈ nbrsIn G V (C[i]'hi) \ {C[pi]'hpi, C[si]'hsi} by rw [hy_eq]; simp)
    have hyNotC : y ∉ C := fun hyC => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyC
      rcases hchord i hi j hj ((mem_nbrsIn G).mp hy_mem.1).2 with rfl | hij
      · exact hy_mem.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · have hj_eq : j = pi := by
          have hprev := next_index_cases hpi
          have hnext := next_index_cases hj
          omega
        subst hj_eq; exact hy_mem.2 (Finset.mem_insert_self _ _)
    have huniq : ∀ w ∈ nbrsIn G V (C[i]'hi), w ∉ C → w = y := fun w hw hwNC => by
      have hws : w ∈ nbrsIn G V (C[i]'hi) \ {C[pi]'hpi, C[si]'hsi} := Finset.mem_sdiff.mpr ⟨hw, fun hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hwNC (List.getElem_mem hpi)
        · exact hwNC (List.getElem_mem hsi)⟩
      rw [hy_eq, Finset.mem_singleton] at hws; exact hws
    obtain ⟨a, b, _, _, _, hfab, hdup_eq, _⟩ := hdup (C[i]'hi) (hsub _ (List.getElem_mem hi))
    have hnot_out : ∀ w ∈ nbrsIn G V (C[i]'hi), w ≠ C[si]'hsi → w ∈ ({a, b} : Finset (Fin N)) := fun w hw hne => by
      have : w ∈ nbrsIn G V (C[i]'hi) \ outNbrsDf G V f (C[i]'hi) := Finset.mem_sdiff.mpr ⟨hw, fun hwo => by
        have := (hiff _ (hsub _ (List.getElem_mem hi)) w ((mem_nbrsIn G).mp hw).1).mp (Finset.mem_filter.mp hwo).2
        rw [hstep i hi] at this; exact hne this⟩
      rwa [hdup_eq] at this
    have hy_ab := hnot_out y hy_mem.1 (fun h => hyNotC (h ▸ List.getElem_mem hsi))
    have hpi_ab := hnot_out (C[pi]'hpi) ((mem_nbrsIn G).mpr ⟨hsub _ (List.getElem_mem hpi), hpi_adj.symm⟩) hne_ps
    have hfy : f y = f (C[pi]'hpi) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_ab hpi_ab
      rcases hy_ab with h1 | h1 <;> rcases hpi_ab with h2 | h2 <;> rw [h1, h2] <;> simp [hfab]
    exact ⟨y, hy_mem.1, hyNotC, huniq, hfy⟩
  -- Unpack Phase 1 = none and Phase 2 = none from `htc_none`!
  unfold tryThreeCycle at htc_none
  generalize hp1 : (V.sort (· ≤ ·)).findSome? (fun u =>
    let C := traceDfCycle G V f u V.card u []
    let f' := rotateDfCycle G V f C
    if decide (IsEqualOn G V 3 f') then
      trialSwaps G V 3 1 f'
    else none) = p1 at htc_none
  have hp1_none : p1 = none := by cases p1 with | none => rfl | some _ => cases htc_none
  rw [hp1_none] at hp1 htc_none
  dsimp only at htc_none
  -- Helper: rotating ANY cycle `C = cyc u` yields a proper, equal 3-coloring `f'` with `trialSwaps G V 3 1 f' = none`!
  have hrot_ok : ∀ u ∈ V,
      let C := cyc u
      let f' := rotateDfCycle G V f C
      IsEqualOn G V 3 f' ∧ trialSwaps G V 3 1 f' = none := by
    intro u hu
    set C := cyc u; set f' := rotateDfCycle G V f C
    have hsub : ∀ x ∈ C, x ∈ V := (hcyc u hu).2.2.1
    have hon : ∀ x ∈ C, f' x = f (g x) := fun x hx => by
      change (if x ∈ C then f (g x) else f x) = f (g x)
      simp only [hx, ↓reduceIte]
    have hoff : ∀ x, x ∉ C → f' x = f x := fun x hx => by
      simp only [f', rotateDfCycle, hx, ↓reduceIte]
    have hprop' : IsProperOn G V 3 f' := by
      intro x hx y hy hxy
      by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
      · rw [hon x hxC, hon y hyC]
        have hor : y = g x ∨ x = g y := by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxC
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyC
          rcases (hcyc_struct u hu).2.2.2.2 i hi j hj hxy with hij | hji
          · left
            rw [(hcyc u hu).2.2.2.2 i hi]
            exact elemEq hij
          · right
            rw [(hcyc u hu).2.2.2.2 j hj]
            exact elemEq hji
        apply heq.1 _ (hmem x hx) _ (hmem y hy)
        rcases hor with h | h
        · rw [← h]
          exact (hpt y hy).2.2.1
        · rw [← h]
          exact (hpt x hx).2.2.1.symm
      · rw [hon x hxC, hoff y hyC]
        intro h
        have hyx := (hpt x hx).2.2.2 y ((mem_nbrsIn G).mpr ⟨hy, hxy⟩) h.symm
        exact hyC (hyx.symm ▸ hcyc_g_mem u hu x hxC)
      · rw [hoff x hxC, hon y hyC]
        intro h
        have hxy' := (hpt y hy).2.2.2 x ((mem_nbrsIn G).mpr ⟨hx, hxy.symm⟩) h
        exact hxC (hxy'.symm ▸ hcyc_g_mem u hu y hyC)
      · rw [hoff x hxC, hoff y hyC]
        exact heq.1 x hx y hy hxy
    have hcc : ∀ col : Fin 3, (colorClassOn V f' col).card = (colorClassOn V f col).card := by
      intro col
      have hCsub : C.toFinset ⊆ V := fun x hx => hsub x (List.mem_toFinset.mp hx)
      have hsp : ∀ colFn : Fin N → Fin 3, (colorClassOn V colFn col).card =
          (colorClassOn (V \ C.toFinset) colFn col).card + (colorClassOn C.toFinset colFn col).card := fun colFn => classCardSplit hCsub colFn col
      have hout : colorClassOn (V \ C.toFinset) f' col = colorClassOn (V \ C.toFinset) f col := by
        ext x
        simp only [colorClassOn, Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, (hoff x hx.2).symm.trans h⟩,
          fun ⟨hx, h⟩ => ⟨hx, (hoff x hx.2).trans h⟩⟩
      have hin : (colorClassOn C.toFinset f' col).card = (colorClassOn C.toFinset f col).card := by
        refine Finset.card_bij (fun x _ => g x) ?_ ?_ ?_
        · intro x hx
          have ⟨hxC, hfx'⟩ := Finset.mem_filter.mp hx
          have hxCL := List.mem_toFinset.mp hxC
          rw [hon x hxCL] at hfx'
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hcyc_g_mem u hu x hxCL), hfx'⟩
        · intro x1 hx1 x2 hx2 hgx
          exact hinj x1 (hsub x1 (List.mem_toFinset.mp (Finset.mem_filter.mp hx1).1))
            x2 (hsub x2 (List.mem_toFinset.mp (Finset.mem_filter.mp hx2).1)) hgx
        · intro y hy
          have ⟨hyC, hfy⟩ := Finset.mem_filter.mp hy
          have hyCL := List.mem_toFinset.mp hyC
          obtain ⟨x, hxV, hgx⟩ := hsurj y (hsub y hyCL)
          have hxCL : x ∈ C := hcyc_g_inv u hu x hxV (hgx ▸ hyCL)
          exact ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hxCL,
            (hon x hxCL).trans ((congrArg f hgx).trans hfy)⟩, hgx⟩
      rw [hsp f', hsp f, hout, hin]
    have heq' : IsEqualOn G V 3 f' := ⟨hprop', fun i j => by rw [hcc i, hcc j]; exact heq.2 i j⟩
    have hts := List.findSome?_eq_none_iff.mp hp1 u ((Finset.mem_sort (· ≤ ·)).mpr hu)
    change (if decide (IsEqualOn G V 3 f') then trialSwaps G V 3 1 f' else none) = none at hts
    rw [ite_eq_left (decide_eq_true heq')] at hts
    exact ⟨heq', hts⟩
  -- Pick a vertex `u0 ∈ V` whose cycle `C = cyc u0` has MINIMUM length among all `v ∈ V`!
  obtain ⟨u0, hu0V, hminC⟩ := Finset.exists_min_image V (fun u => (cyc u).length) hVne
  set C := cyc u0
  -- Pick the external neighbor `w0` of `u0 = C[0]`, and let `C' = cyc w0`!
  obtain ⟨w0, hw0N, hw0NC, _, _⟩ := hex_ext u0 hu0V 0 (by have := (hcyc_struct u0 hu0V).1; omega)
  have hw0V : w0 ∈ V := ((mem_nbrsIn G).mp hw0N).1
  set C' := cyc w0
  have hC'disjC : ∀ z ∈ C', z ∉ C := fun z hzC' hzC =>
    hw0NC (((hcyc_same_set u0 hu0V z hzC).1 w0).mp
      (((hcyc_same_set w0 hw0V z hzC').1 w0).mpr (hstart_mem w0 hw0V)))
  -- First prove EVERY vertex of `C'` has its external neighbor in `C`!
  have hall_C'_to_C : ∀ j (hj : j < C'.length), ∃ x ∈ C, G.Adj (C'[j]'hj) x := by
    by_contra hnot_all; push Not at hnot_all
    obtain ⟨j_out, hj_out, hno_out⟩ := hnot_all
    -- `C'[0] = w0` DOES see `u0 ∈ C`, while `C'[j_out]` sees NO vertex of `C`!
    -- Walk forward from `j_out` around `C'` until we find `j` where `C'[j]` sees NO vertex of `C` and `C'[(j+1)%k']` DOES see a vertex of `C`!
    have hex_enter : ∃ j : ℕ, ∃ hj : j < C'.length,
        (∀ x ∈ C, ¬ G.Adj (C'[j]'hj) x) ∧
        (∃ x ∈ C, G.Adj (C'[(j + 1) % C'.length]'(Nat.mod_lt _ (by have := (hcyc_struct w0 hw0V).1; omega))) x) := by
      have hex_step : ∃ t : ℕ, ∃ x ∈ C, G.Adj (C'[(j_out + t) % C'.length]'(Nat.mod_lt _ (by have := (hcyc_struct w0 hw0V).1; omega))) x := by
        refine ⟨C'.length - j_out, u0, hstart_mem u0 hu0V, ?_⟩
        have hm : (j_out + (C'.length - j_out)) % C'.length = 0 := by
          rw [show j_out + (C'.length - j_out) = C'.length by omega, Nat.mod_self]
        have hhead := (hcyc w0 hw0V).2.2.2.1 (hcyc w0 hw0V).2.1
        have hw : C'[(j_out + (C'.length - j_out)) % C'.length]'(Nat.mod_lt _ (by omega)) = w0 :=
          (elemEq hm).trans hhead
        rw [hw]
        have hu0_eq := (hcyc u0 hu0V).2.2.2.1 (hcyc u0 hu0V).2.1
        rw [hu0_eq] at hw0N
        exact ((mem_nbrsIn G).mp hw0N).2.symm
      classical
      set t0 := Nat.find hex_step
      have ht0_spec : ∃ x ∈ C, G.Adj (C'[(j_out + t0) % C'.length]'(Nat.mod_lt _ (by omega))) x :=
        Nat.find_spec hex_step
      have ht0_pos : 1 ≤ t0 := by
        by_contra h0; have ht0z : t0 = 0 := by omega
        simp only [ht0z, Nat.add_zero, Nat.mod_eq_of_lt hj_out] at ht0_spec
        obtain ⟨x, hxC, hadj⟩ := ht0_spec; exact hno_out x hxC hadj
      set j := (j_out + (t0 - 1)) % C'.length
      have hj : j < C'.length := Nat.mod_lt _ (by have := (hcyc_struct w0 hw0V).1; omega)
      have hj_no : ∀ x ∈ C, ¬ G.Adj (C'[j]'hj) x := by
        have hmin := Nat.find_min hex_step (show t0 - 1 < t0 by omega)
        push Not at hmin; exact hmin
      have hj1 : (j + 1) % C'.length = (j_out + t0) % C'.length := by
        dsimp only [j]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j_out + (t0 - 1) + 1 = j_out + t0 by omega]
      refine ⟨j, hj, hj_no, ?_⟩
      obtain ⟨x, hxC, hadj⟩ := ht0_spec
      exact ⟨x, hxC, by simpa only [hj1] using hadj⟩
    obtain ⟨j, hj, hju_no, x, hxC, hwx⟩ := hex_enter
    set k' := C'.length
    have hk'6 : 6 ≤ k' := (hcyc_struct w0 hw0V).1
    set u := C'[j]'hj
    set w := C'[(j + 1) % k']'(Nat.mod_lt _ (by omega))
    set w' := C'[(j + 2) % k']'(Nat.mod_lt _ (by omega))
    have huV : u ∈ V := (hcyc w0 hw0V).2.2.1 _ (List.getElem_mem hj)
    have hwV : w ∈ V := (hcyc w0 hw0V).2.2.1 w
      (List.getElem_mem (Nat.mod_lt (j + 1) (show 0 < k' by omega)))
    have hw'V : w' ∈ V := (hcyc w0 hw0V).2.2.1 w'
      (List.getElem_mem (Nat.mod_lt (j + 2) (show 0 < k' by omega)))
    have hxV : x ∈ V := (hcyc u0 hu0V).2.2.1 x hxC
    -- Rotate `C`: `f' := rotateDfCycle G V f C` satisfies `IsEqualOn G V 3 f'` and `trialSwaps G V 3 1 f' = none`!
    obtain ⟨heq', hts'⟩ := hrot_ok u0 hu0V
    set f' := rotateDfCycle G V f C
    -- Prove `IsMutualPair G V f' u w`, contradicting `no_mutual_pair_r3`!
    have hpt_uw : PointsTo G V f u w :=
      (hiff u huV w hwV).mpr ((hcyc w0 hw0V).2.2.2.2 j hj).symm
    have hpt_ww' : PointsTo G V f w w' := by
      have hs := (hcyc w0 hw0V).2.2.2.2 ((j + 1) % k') (Nat.mod_lt _ (by omega))
      have hm : ((j + 1) % k' + 1) % k' = (j + 2) % k' := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hs' : g w = w' := hs.trans (elemEq hm)
      exact (hiff w hwV w' hw'V).mpr hs'.symm
    have hpt'_uw : PointsTo G V f' u w := by
      refine ⟨huV, hwV, hpt_uw.2.2.1, fun z hz hfz => ?_⟩
      have hzNC : z ∉ C := fun hzC => hju_no z hzC ((mem_nbrsIn G).mp hz).2
      have hwNC : w ∉ C := hC'disjC w (List.getElem_mem (Nat.mod_lt _ (by omega)))
      simp only [f', rotateDfCycle, eq_false hzNC, eq_false hwNC, ↓reduceIte] at hfz
      exact hpt_uw.2.2.2 z hz hfz
    have hpt'_wu : PointsTo G V f' w u := by
      -- The external neighbor x of w has the color of u before the rotation.
      obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hxC
      obtain ⟨x1, _, _, huniq_w, hfx1⟩ := hex_ext w0 hw0V ((j + 1) % k') (Nat.mod_lt _ (by omega))
      have hx_not_C' : C[ix]'hix ∉ C' := fun h => hC'disjC _ h (List.getElem_mem hix)
      have hx_eq : C[ix]'hix = x1 := huniq_w _ ((mem_nbrsIn G).mpr ⟨hxV, hwx⟩) hx_not_C'
      have hfx_eq_fu : f (C[ix]'hix) = f u := by
        rw [hx_eq, hfx1]
        have : ((j + 1) % k' + k' - 1) % k' = j := by
          have : (j + 1) % k' + k' - 1 = (j + 1) % k' + (k' - 1) := by omega
          rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + 1 + (k' - 1) = j + k' by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        change f (C'[((j + 1) % k' + k' - 1) % k']'(Nat.mod_lt _ (by omega))) = f (C'[j]'hj)
        exact congrArg f (elemEq this)
      have hfgx_ne_fu : f (g (C[ix]'hix)) ≠ f u := by
        rw [← hfx_eq_fu, (hcyc u0 hu0V).2.2.2.2 ix hix]
        exact ((hcyc_struct u0 hu0V).2.2.1 ix hix).1.symm
      -- Show `f' z = f' u → z = u` for every `z ∈ nbrsIn G V w`:
      -- `z = w'` gives `f' w' = f w' ≠ f u = f' u`; `z = C[ix]` gives `f' (C[ix]) = f (g (C[ix])) ≠ f u = f' u`;
      -- and `z ∉ {u, w', C[ix]}` is impossible since `deg w = 3`!
      refine ⟨hwV, huV, hpt_uw.2.2.1.symm, fun z hz hfz => ?_⟩
      have huNC : u ∉ C := hC'disjC u (List.getElem_mem hj)
      have hfu' : f' u = f u := by simp [f', rotateDfCycle, huNC]
      rw [hfu'] at hfz
      by_cases hzu : z = u
      · exact hzu
      · exfalso
        by_cases hzw' : z = w'
        · subst z
          have hw'NC : w' ∉ C := hC'disjC w' (List.getElem_mem (Nat.mod_lt _ (by omega)))
          simp only [f', rotateDfCycle, eq_false hw'NC, ↓reduceIte] at hfz
          exact ((hcyc_struct w0 hw0V).2.2.1 j hj).2.1 hfz.symm
        · by_cases hzx : z = C[ix]'hix
          · subst hzx
            simp only [f', rotateDfCycle, eq_true (List.getElem_mem hix), ↓reduceIte] at hfz
            exact hfgx_ne_fu hfz
          · -- `z ∉ {u, w', C[ix]}` contradicts `deg w = 3`!
            have hne_uw' : u ≠ w' := fun h => ((hcyc_struct w0 hw0V).2.2.1 j hj).2.1 (congrArg f h)
            have hne_ux : u ≠ C[ix]'hix := fun h => huNC (h ▸ List.getElem_mem hix)
            have hne_w'x : w' ≠ C[ix]'hix := fun h => hC'disjC w' (List.getElem_mem (Nat.mod_lt _ (by omega))) (h ▸ List.getElem_mem hix)
            have hsub4 : ({z, u, w', C[ix]'hix} : Finset (Fin N)) ⊆ nbrsIn G V w := by
              intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl | rfl | rfl
              · exact hz
              · exact (mem_nbrsIn G).mpr ⟨huV, hpt_uw.2.2.1.symm⟩
              · exact (mem_nbrsIn G).mpr ⟨hw'V, hpt_ww'.2.2.1⟩
              · exact (mem_nbrsIn G).mpr ⟨hxV, hwx⟩
            have hle := Finset.card_le_card hsub4
            rw [Finset.card_insert_of_notMem (by simp [hzu, hzw', hzx]),
                Finset.card_insert_of_notMem (by simp [hne_uw', hne_ux]),
                Finset.card_insert_of_notMem (by simp [hne_w'x]), Finset.card_singleton] at hle
            have := hreg w hwV; unfold degIn at this; omega
    exact no_mutual_pair_r3 G hOre heq' hKfree hts' u w ⟨hpt'_uw, hpt'_wu⟩
  -- Therefore EVERY vertex of `C'` has its unique external neighbor in `C`!
  -- By uniqueness of external neighbors on `C`, `C'.length ≤ C.length`; by minimality of `C.length`, `C'.length = C.length`!
  have hle_match : C'.length = C.length ∧ (∀ a ∈ C, ∃ b ∈ C', G.Adj a b) := by
    have hex_m : ∀ y ∈ C'.toFinset, ∃ x ∈ C.toFinset, G.Adj y x := fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
      obtain ⟨x, hxC, hadj⟩ := hall_C'_to_C j hj
      exact ⟨x, List.mem_toFinset.mpr hxC, hadj⟩
    choose mate hmate using hex_m
    let M : Fin N → Fin N := fun y => if hy : y ∈ C'.toFinset then mate y hy else u0
    have hM_sub : C'.toFinset.image M ⊆ C.toFinset := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      unfold M
      rw [dite_eq_left hy]
      exact (hmate y hy).1
    have hM_inj : Set.InjOn M C'.toFinset := fun y1 h1 y2 h2 heq => by
      change y1 ∈ C'.toFinset at h1
      change y2 ∈ C'.toFinset at h2
      unfold M at heq
      rw [dite_eq_left h1, dite_eq_left h2] at heq
      obtain ⟨ix, hix, hxeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hmate y1 h1).1)
      obtain ⟨y0, _, _, huniq, _⟩ := hex_ext u0 hu0V ix hix
      exact (huniq y1 ((mem_nbrsIn G).mpr ⟨(hcyc w0 hw0V).2.2.1 y1 (List.mem_toFinset.mp h1), hxeq ▸ (hmate y1 h1).2.symm⟩) (hC'disjC y1 (List.mem_toFinset.mp h1))).trans
        (huniq y2 ((mem_nbrsIn G).mpr ⟨(hcyc w0 hw0V).2.2.1 y2 (List.mem_toFinset.mp h2), hxeq ▸ heq ▸ (hmate y2 h2).2.symm⟩) (hC'disjC y2 (List.mem_toFinset.mp h2))).symm
    have hle := Finset.card_le_card hM_sub
    rw [Finset.card_image_of_injOn hM_inj, List.toFinset_card_of_nodup (hcyc w0 hw0V).1,
        List.toFinset_card_of_nodup (hcyc u0 hu0V).1] at hle
    have hlen_eq : C'.length = C.length := le_antisymm hle (hminC w0 hw0V)
    refine ⟨hlen_eq, ?_⟩
    have hM_eq : C'.toFinset.image M = C.toFinset := Finset.eq_of_subset_of_card_le hM_sub (by
      rw [Finset.card_image_of_injOn hM_inj, List.toFinset_card_of_nodup (hcyc w0 hw0V).1,
          List.toFinset_card_of_nodup (hcyc u0 hu0V).1, hlen_eq])
    intro a haC
    obtain ⟨b, hb', hMb⟩ := Finset.mem_image.mp (hM_eq.symm ▸ List.mem_toFinset.mpr haC)
    unfold M at hMb
    rw [dite_eq_left hb'] at hMb
    exact ⟨b, List.mem_toFinset.mp hb', (hMb ▸ (hmate b hb').2).symm⟩
  obtain ⟨hlen_eq, hmatch_C_to_C'⟩ := hle_match
  -- **Key Phase 2 Deduction**: For ANY `v0 ∈ V, w0' ∈ V` forming a cross-cycle edge between two cycles `C1 = cyc v0, C2 = cyc w0'`
  -- of equal length `k ≥ 6` (`3 ∣ k`) with a perfect matching between `C1` and `C2`:
  -- `g v0` MUST be adjacent to `g (g w0')` (i.e., `idx = 2`)!!
  have hphase2_idx2 : ∀ (va wb : Fin N), va ∈ V → wb ∈ V → G.Adj va wb → wb ∉ cyc va →
      (cyc wb).length = (cyc va).length →
      (∀ x ∈ cyc va, ∃ y ∈ cyc wb, G.Adj x y) →
      (∀ y ∈ cyc wb, ∃ x ∈ cyc va, G.Adj y x) →
      G.Adj (g va) (g (g wb)) := by
    intro va wb hva hwb hab hwbNot hlen hperf1 hperf2
    let C1 := cyc va
    let C2 := cyc wb
    let k := C1.length
    have hlen12 : C2.length = k := hlen
    obtain ⟨hnd1, _, hsub1, h01, _⟩ := hcyc va hva
    obtain ⟨hnd2, _, hsub2, h02, hstep2⟩ := hcyc wb hwb
    obtain ⟨hsize, hmod, htri1, _, hchord1⟩ := hcyc_struct va hva
    obtain ⟨hsize2, _, htri2, _, hchord2⟩ := hcyc_struct wb hwb
    have hk6 : 6 ≤ k := hsize
    have hdiv3 : k % 3 = 0 := hmod
    have hk2 : 6 ≤ C2.length := hsize2
    have hsize1 : 6 ≤ C1.length := hsize
    have h3dvd : 3 ∣ C2.length := Nat.dvd_of_mod_eq_zero (by rw [hlen12, hdiv3])
    have hC1disjC2 : ∀ z ∈ C2, z ∉ C1 := fun z hz2 hz1 =>
      hwbNot (((hcyc_same_set va hva z hz1).1 wb).mp (((hcyc_same_set wb hwb z hz2).1 wb).mpr
        (hstart_mem wb hwb)))
    have hva0 : C1[0]'(by omega) = va := h01 (by omega)
    have hwb0 : C2[0]'(by omega) = wb := h02 (by omega)
    have hv1_eq : C1[1]'(by omega) = g va := hget va hva 1 (by omega)
    have hw2_eq : C2[2]'(by omega) = g (g wb) := hget wb hwb 2 (by omega)
    -- Find the unique mate `wj = C2[idx]` of `v1 = g va = C1[1]` in `C2`!
    obtain ⟨wj, hwjC2, hv1_wj⟩ := hperf1 (C1[1]'(by omega)) (List.getElem_mem (show 1 < C1.length by omega))
    obtain ⟨idx, hidx_lt, hidx_wj⟩ := List.mem_iff_getElem.mp hwjC2
    rw [← hidx_wj] at hv1_wj
    change idx < C2.length at hidx_lt
    change G.Adj (C1[1]'(by omega)) (C2[idx]'hidx_lt) at hv1_wj
    have hidx_get : ∀ t (ht : t < C2.length), C2.idxOf? (C2[t]'ht) = some t := by
      intro t ht
      rw [List.idxOf?_eq_some_iff]
      refine ⟨ht, rfl, fun j hj he => ?_⟩
      have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd2)
        (a₁ := ⟨j, lt_trans hj ht⟩) (a₂ := ⟨t, ht⟩) he)
      exact (ne_of_lt hj) h
    have hidx_of := hidx_get idx hidx_lt
    -- Compute the exact mod-3 color formulas for `C1` and `C2`:
    -- `c0 := f va`, `c1 := f (C1[1])`, `c2 := f (C1[2])` (all 3 distinct)!
    set c0 := f (C1[0]'(by omega))
    set c1 := f (C1[1]'(by omega))
    set c2 := f (C1[2]'(by omega))
    have hc_dist : c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 := by
      have ht : c0 ≠ f (C1[(0 + 1) % k]'(Nat.mod_lt _ (by omega))) ∧
          c0 ≠ f (C1[(0 + 2) % k]'(Nat.mod_lt _ (by omega))) ∧
          f (C1[(0 + 1) % k]'(Nat.mod_lt _ (by omega))) ≠
            f (C1[(0 + 2) % k]'(Nat.mod_lt _ (by omega))) := htri1 0 (by omega)
      simp only [Nat.mod_eq_of_lt (show 0 + 1 < k by omega),
        Nat.mod_eq_of_lt (show 0 + 2 < k by omega)] at ht
      exact ht
    have hfC1_last : f (C1[k - 1]'(by omega)) = c2 := by
      have ht := htri1 (k - 1) (show k - 1 < k by omega)
      have e0 : C1[(k - 1 + 1) % k]'(Nat.mod_lt _ (by omega)) = C1[0]'(by omega) :=
        elemEq (by rw [show k - 1 + 1 = k by omega, Nat.mod_self])
      have e1 : C1[(k - 1 + 2) % k]'(Nat.mod_lt _ (by omega)) = C1[1]'(by omega) :=
        elemEq (by rw [show k - 1 + 2 = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      exact thirdColor hc_dist.2.1.symm hc_dist.2.2.symm hc_dist.1
        (fun h => ht.1 (h.trans (congrArg f e0).symm))
        (fun h => ht.2.1 (h.trans (congrArg f e1).symm))
    have hadj00 : G.Adj (C1[0]'(by omega)) (C2[0]'(by omega)) := by
      rw [hva0, hwb0]
      exact hab
    have hfC2_0 : f (C2[0]'(by omega)) = c2 := by
      obtain ⟨w1, _, _, huniq, hfw1⟩ := hex_ext va hva 0 (by omega)
      have hw := huniq wb ((mem_nbrsIn G).mpr ⟨hwb, by rw [hva0]; exact hab⟩) hwbNot
      have hw' : C2[0]'(by omega) = w1 := hwb0.trans hw
      have hm : (0 + k - 1) % k = k - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have hpre : f (C2[0]'(by omega)) = f (C1[(0 + k - 1) % k]'(Nat.mod_lt _ (by omega))) :=
        (congrArg f hw').trans hfw1
      simp only [hm] at hpre
      exact hpre.trans hfC1_last
    have hfC2_last : f (C2[k - 1]'(by omega)) = c0 := by
      obtain ⟨v0', _, _, huniq, hfv0'⟩ := hex_ext wb hwb 0 (by omega)
      have hv := huniq va ((mem_nbrsIn G).mpr ⟨hva, by rw [hwb0]; exact hab.symm⟩)
        (fun h => hC1disjC2 va h (hstart_mem va hva))
      have hv' : C1[0]'(by omega) = v0' := hva0.trans hv
      have hm : (0 + C2.length - 1) % C2.length = k - 1 := by
        rw [hlen12, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have hpre : f (C2[(0 + C2.length - 1) % C2.length]'(Nat.mod_lt _ (by omega))) = c0 :=
        hfv0'.symm.trans (congrArg f hv'.symm)
      simpa only [hm] using hpre
    have hfC2_1 : f (C2[1]'(by omega)) = c1 := by
      have hne0 : f (C2[1]'(by omega)) ≠ c2 := by
        have ht := (htri2 0 (by omega)).1
        have e : C2[(0 + 1) % C2.length]'(Nat.mod_lt _ (by omega)) = C2[1]'(by omega) :=
          elemEq (Nat.mod_eq_of_lt (by omega))
        exact fun h => ht (hfC2_0.trans (h.symm.trans (congrArg f e).symm))
      have hne_last : f (C2[1]'(by omega)) ≠ c0 := by
        rw [← hfC2_last]
        have := (htri2 (k - 1) (show k - 1 < C2.length by omega)).2.1.symm
        have hm2 : (k - 1 + 2) % C2.length = 1 := by rw [hlen12, show k - 1 + 2 = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact fun h => this ((congrArg f (elemEq (C := C2) (hi := Nat.mod_lt _ (by omega)) (hj := by omega) hm2)).trans h)
      exact thirdColor hc_dist.1.symm hc_dist.2.2 hc_dist.2.1 hne_last hne0
    have hfC2_2 : f (C2[2]'(by omega)) = c0 := by
      have h1 := htri2 0 (by omega)
      have hm1 : (0 + 1) % C2.length = 1 := by rw [hlen12]; exact Nat.mod_eq_of_lt (by omega)
      have hm2 : (0 + 2) % C2.length = 2 := by rw [hlen12]; exact Nat.mod_eq_of_lt (by omega)
      apply thirdColor hc_dist.1 hc_dist.2.1 hc_dist.2.2
      · intro h
        exact h1.2.2 ((congrArg f (elemEq (C := C2) (hi := Nat.mod_lt _ (by omega)) (hj := by omega) hm1)).trans
          (hfC2_1.trans (h.symm.trans (congrArg f (elemEq (C := C2) (hi := Nat.mod_lt _ (by omega)) (hj := by omega) hm2)).symm)))
      · intro h
        exact h1.2.1 (hfC2_0.trans (h.symm.trans (congrArg f (elemEq (C := C2) (hi := Nat.mod_lt _ (by omega)) (hj := by omega) hm2)).symm))
    have hfC2 : ∀ t (ht : t < C2.length), f (C2[t]'ht) = if t % 3 = 0 then c2 else if t % 3 = 1 then c1 else c0 := by
      intro t; induction t using Nat.strong_induction_on with
      | h t iht =>
        intro ht
        rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | rfl | hge3
        · simpa using hfC2_0
        · simpa using hfC2_1
        · simpa using hfC2_2
        · have hper := (hcyc_struct wb hwb).2.2.2.1 (t - 3) (lt_of_le_of_lt (Nat.sub_le t 3) ht)
          have hm : (t - 3 + 3) % C2.length = t := by
            rw [show t - 3 + 3 = t by omega, Nat.mod_eq_of_lt ht]
          have hper' : f (C2[t]'ht) = f (C2[t - 3]'(by omega)) :=
            (congrArg f (elemEq (C := C2) (hi := ht) (hj := Nat.mod_lt _ (by omega)) hm.symm)).trans hper
          rw [hper', iht (t - 3) (by omega) (by omega)]
          have : (t - 3) % 3 = t % 3 := by omega
          rw [this]
    -- Since `C2[idx]` is the external neighbor of `C1[1]`, `f(C2[idx]) = f(C1[0]) = c0`, so `idx % 3 = 2`!
    have hidx_mod3 : idx % 3 = 2 := by
      obtain ⟨w1, _, _, huniq, hfw1⟩ := hex_ext va hva 1 (by omega)
      have heq1 : C2[idx]'hidx_lt = w1 :=
        huniq _ ((mem_nbrsIn G).mpr ⟨hsub2 _ (List.getElem_mem hidx_lt), hv1_wj⟩) (hC1disjC2 _ (List.getElem_mem hidx_lt))
      have hfc : f (C2[idx]'hidx_lt) = c0 := by
        rw [heq1, hfw1]
        have : (1 + k - 1) % k = 0 := by rw [show 1 + k - 1 = k by omega, Nat.mod_self]
        change f (C1[(1 + k - 1) % k]'(Nat.mod_lt _ (by omega))) = f (C1[0]'(by omega))
        exact congrArg f (elemEq this)
      rw [hfC2 idx hidx_lt] at hfc
      rcases (by omega : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2) with h0 | h1 | h2
      · simp [h0] at hfc; exact absurd hfc.symm hc_dist.2.1
      · simp [h1] at hfc; exact absurd hfc.symm hc_dist.1
      · exact h2
    -- If `idx = 2`, we are DONE (`C2[2] = g (g wb)`, `C1[1] = g va`)!
    by_cases hidx2 : idx = 2
    · subst hidx2; rwa [hv1_eq, hw2_eq] at hv1_wj
    · -- Otherwise `idx ≥ 5` (`idx % 3 = 2` and `idx ≠ 2`)! Show `matchShiftThreeCycle f C1 C2 idx` is proper, equal, AND `tryLocalMoveA` succeeds at `C2[idx - 1]`!
      exfalso
      have hidx5 : 5 ≤ idx := by omega
      have twoHeads : ∀ (l : List (Fin N)) (hl : 2 ≤ l.length),
          ∃ tail, l = l[0]'(by omega) :: l[1]'(by omega) :: tail := by
        intro l hl
        cases l with
        | nil => simp at hl
        | cons x xs =>
          cases xs with
          | nil => simp at hl
          | cons y ys => exact ⟨ys, rfl⟩
      obtain ⟨rest, hC1_eq⟩ := twoHeads C1 (by omega)
      rw [hva0, hv1_eq] at hC1_eq
      obtain ⟨tail, hC2_eq⟩ := twoHeads C2 (by omega)
      rw [hwb0] at hC2_eq
      have hC2_cons : ∃ tl, C2 = wb :: tl := ⟨_, hC2_eq⟩
      obtain ⟨tl2, hC2_cons_eq⟩ := hC2_cons
      set f' := matchShiftThreeCycle f C1 C2 idx
      have hf'_apply : ∀ u, f' u =
          if u = va then f (g va)
          else if u = g va then f va
          else if u = wb then f va
          else match C2.idxOf? u with
            | some t => if ht : idx ≤ t ∧ t < C2.length then
                f (C2[(t + 1) % C2.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le t) ht.2)))
              else f u
            | none => f u := by
        intro u
        unfold f'
        rewrite [hC1_eq, hC2_cons_eq]
        rfl
      have hvg : va ≠ g va := fun h =>
        hc_dist.1 (congrArg f ((hva0.trans h).trans hv1_eq.symm))
      have hvaC1 : va ∈ C1 := hstart_mem va hva
      have hgvC1 : g va ∈ C1 := by rw [← hv1_eq]; exact List.getElem_mem (by omega)
      have hwbC2 : wb ∈ C2 := hstart_mem wb hwb
      have hwb_ne_va : wb ≠ va := fun h => hwbNot (by rw [h]; exact hvaC1)
      have hwb_ne_g : wb ≠ g va := fun h => hwbNot (by rw [h]; exact hgvC1)
      have hf'_v0 : f' (C1[0]'(by omega)) = c1 := by
        rw [hva0, hf'_apply, ite_eq_left (show va = va from rfl)]
        exact congrArg f hv1_eq.symm
      have hf'_v1 : f' (C1[1]'(by omega)) = c0 := by
        rw [hv1_eq, hf'_apply, ite_eq_right hvg.symm, ite_eq_left (show g va = g va from rfl)]
        exact congrArg f hva0.symm
      have hf'_w0 : f' (C2[0]'(by omega)) = c0 := by
        rw [hwb0, hf'_apply, ite_eq_right hwb_ne_va, ite_eq_right hwb_ne_g, ite_eq_left (show wb = wb from rfl)]
        exact congrArg f hva0.symm
      have hf'_C1_other : ∀ i (hi : i < k), 2 ≤ i → f' (C1[i]'hi) = f (C1[i]'hi) := by
        intro i hi hi2
        have hinj1 := List.nodup_iff_injective_getElem.mp hnd1
        have hne0 : C1[i]'hi ≠ va := fun h => by
          have := congrArg Fin.val (hinj1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨0, by omega⟩) (h.trans hva0.symm))
          dsimp only at this; omega
        have hne1 : C1[i]'hi ≠ g va := fun h => by
          have := congrArg Fin.val (hinj1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨1, by omega⟩) (h.trans hv1_eq.symm))
          dsimp only at this; omega
        have hnotC2 : C1[i]'hi ∉ C2 := fun h => hC1disjC2 _ h (List.getElem_mem hi)
        have hnew : C1[i]'hi ≠ wb := fun h => hnotC2 (h ▸ hwbC2)
        simp only [hf'_apply, hne0, hne1, hnew, List.idxOf?_eq_none_iff.mpr hnotC2, ↓reduceIte]
      have hf'_C2_pos : ∀ t (ht : t < C2.length), 1 ≤ t →
          f' (C2[t]'ht) = if idx ≤ t then f (C2[(t + 1) % C2.length]'(Nat.mod_lt _ (by omega))) else f (C2[t]'ht) := by
        intro t ht ht1
        have hne0 : C2[t]'ht ≠ va := fun h => hC1disjC2 _ (List.getElem_mem ht) (h ▸ hvaC1)
        have hne1 : C2[t]'ht ≠ g va := fun h => hC1disjC2 _ (List.getElem_mem ht) (h ▸ hgvC1)
        have hinj2 := List.nodup_iff_injective_getElem.mp hnd2
        have hnew : C2[t]'ht ≠ wb := fun h => by
          have := congrArg Fin.val (hinj2 (a₁ := ⟨t, ht⟩) (a₂ := ⟨0, by omega⟩) (h.trans hwb0.symm))
          dsimp only at this; omega
        have hidx_t := hidx_get t ht
        simp only [hf'_apply, hne0, hne1, hnew, hidx_t, ↓reduceIte]
        have hcond : (idx ≤ t ∧ t < C2.length) ↔ idx ≤ t :=
          ⟨And.left, fun h => ⟨h, ht⟩⟩
        by_cases hge : idx ≤ t
        · rw [dite_eq_left (hcond.mpr hge), ite_eq_left hge]
        · rw [dite_eq_right (mt hcond.mp hge), ite_eq_right hge]
      have hf'_out : ∀ u, u ∉ C1 → u ∉ C2 → f' u = f u := by
        intro u hu1 hu2
        have hne0 : u ≠ va := fun h => hu1 (h ▸ hvaC1)
        have hne1 : u ≠ g va := fun h => hu1 (h ▸ hgvC1)
        have hnew : u ≠ wb := fun h => hu2 (h ▸ hwbC2)
        simp only [hf'_apply, hne0, hne1, hnew, List.idxOf?_eq_none_iff.mpr hu2, ↓reduceIte]
      have hbefore : ∀ t (ht : t < C2.length), 1 ≤ t → t < idx → f' (C2[t]'ht) = f (C2[t]'ht) := by
        intro t ht ht1 hlt
        rw [hf'_C2_pos t ht ht1]
        simp only [Nat.not_le.mpr hlt, ↓reduceIte]
      have hafter : ∀ t (ht : t < C2.length), idx ≤ t →
          f' (C2[t]'ht) = f (C2[(t + 1) % C2.length]'(Nat.mod_lt _ (by omega))) := by
        intro t ht hge
        rw [hf'_C2_pos t ht (by omega)]
        simp only [hge, ↓reduceIte]
      have hf'_idx : f' (C2[idx]'hidx_lt) = c2 := by
        rw [hafter idx hidx_lt le_rfl, hfC2]
        have hm : (idx + 1) % C2.length % 3 = 0 := by rw [Nat.mod_mod_of_dvd _ h3dvd]; omega
        rw [ite_eq_left hm]
      -- Verify `f'` is proper on `V`!
      have hprop' : IsProperOn G V 3 f' := by
        -- Notice `C1 ∪ C2` has NO edges to `V \ (C1 ∪ C2)` (every vertex in `C1` has degree 3: 2 in `C1`, 1 in `C2`, and vice versa)!
        have hno_leave : ∀ x ∈ V, ∀ y ∈ V, G.Adj x y → (x ∈ C1 ∨ x ∈ C2) → (y ∈ C1 ∨ y ∈ C2) := by
          intro x _ y hy hxy hx12
          rcases hx12 with hx1 | hx2
          · by_cases hy1 : y ∈ C1
            · exact Or.inl hy1
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx1
              obtain ⟨y0, _, _, huniq, _⟩ := hex_ext va hva i hi
              obtain ⟨y1, hy1C2, hxy1⟩ := hperf1 (C1[i]'hi) (List.getElem_mem hi)
              have heq1 := huniq y ((mem_nbrsIn G).mpr ⟨hy, hxy⟩) hy1
              have heq2 := huniq y1 ((mem_nbrsIn G).mpr ⟨hsub2 y1 hy1C2, hxy1⟩) (hC1disjC2 y1 hy1C2)
              exact Or.inr ((heq1.trans heq2.symm) ▸ hy1C2)
          · by_cases hy2 : y ∈ C2
            · exact Or.inr hy2
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx2
              obtain ⟨y0, _, _, huniq, _⟩ := hex_ext wb hwb j hj
              obtain ⟨y1, hy1C1, hxy1⟩ := hperf2 (C2[j]'hj) (List.getElem_mem hj)
              have hy1NC2 : y1 ∉ C2 := fun h => hC1disjC2 y1 h hy1C1
              have heq1 := huniq y ((mem_nbrsIn G).mpr ⟨hy, hxy⟩) hy2
              have heq2 := huniq y1 ((mem_nbrsIn G).mpr ⟨hsub1 y1 hy1C1, hxy1⟩) hy1NC2
              exact Or.inl ((heq1.trans heq2.symm) ▸ hy1C1)
        have hcase_C1_C1 : ∀ i (hi : i < k) j (hj : j < k), G.Adj (C1[i]'hi) (C1[j]'hj) → f' (C1[i]'hi) ≠ f' (C1[j]'hj) := by
          have hstep_ne : ∀ i (hi : i < k), f' (C1[i]'hi) ≠ f' (C1[(i + 1) % k]'(Nat.mod_lt _ (by omega))) := fun i hi => by
            rcases (by omega : i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i + 1 < k) ∨ i = k - 1) with rfl | rfl | ⟨hi2, hilt⟩ | rfl
            · rw [hf'_v0]; simp only [Nat.mod_eq_of_lt (by omega : 0 + 1 < k)]; rw [hf'_v1]; exact hc_dist.1.symm
            · rw [hf'_v1]; simp only [Nat.mod_eq_of_lt (by omega : 1 + 1 < k)]
              rw [hf'_C1_other 2 (by omega) (by omega)]; exact hc_dist.2.1
            · rw [hf'_C1_other i hi hi2]; simp only [Nat.mod_eq_of_lt hilt]
              rw [hf'_C1_other (i + 1) hilt (by omega)]
              exact fun h => (htri1 i hi).1 (h.trans (congrArg f (elemEq (Nat.mod_eq_of_lt hilt).symm)))
            · rw [hf'_C1_other (k - 1) (by omega) (by omega), hfC1_last]
              have hm : (k - 1 + 1) % k = 0 := by rw [show k - 1 + 1 = k by omega, Nat.mod_self]
              have : f' (C1[(k - 1 + 1) % k]'(Nat.mod_lt _ (by omega))) = c1 := by simpa only [hm] using hf'_v0
              rw [this]; exact hc_dist.2.2.symm
          intro i hi j hj hadj
          rcases hchord1 i hi j hj hadj with rfl | rfl
          · exact hstep_ne i hi
          · exact (hstep_ne j hj).symm
        have hcase_C2_C2 : ∀ i (hi : i < C2.length) j (hj : j < C2.length), G.Adj (C2[i]'hi) (C2[j]'hj) → f' (C2[i]'hi) ≠ f' (C2[j]'hj) := by
          have hstep_ne : ∀ t (ht : t < C2.length), f' (C2[t]'ht) ≠ f' (C2[(t + 1) % C2.length]'(Nat.mod_lt _ (by omega))) := fun t ht => by
            rcases (by omega : t = 0 ∨ (1 ≤ t ∧ t + 1 < idx) ∨ t + 1 = idx ∨ (idx ≤ t ∧ t + 1 < C2.length) ∨ t = C2.length - 1) with
              rfl | ⟨ht1, htlt⟩ | hteq | ⟨htge, htlt⟩ | rfl
            · rw [hf'_w0]
              have hm : (0 + 1) % C2.length = 1 := Nat.mod_eq_of_lt (by omega)
              have h1 : f' (C2[(0 + 1) % C2.length]'(Nat.mod_lt _ (by omega))) = c1 := by
                simp only [hm]
                rw [hbefore 1 (by omega) (by omega) (by omega), hfC2_1]
              rw [h1]; exact hc_dist.1
            · rw [hbefore t ht ht1 (by omega)]
              have hm : (t + 1) % C2.length = t + 1 := Nat.mod_eq_of_lt (by omega)
              have h1 : f' (C2[(t + 1) % C2.length]'(Nat.mod_lt _ (by omega))) = f (C2[(t + 1) % C2.length]'(Nat.mod_lt _ (by omega))) := by
                simp only [hm]
                rw [hbefore (t + 1) (by omega) (by omega) (by omega)]
              rw [h1]; exact (htri2 t ht).1
            · rw [hbefore t ht (by omega) (by omega), hfC2 t ht]
              have ht3 : t % 3 = 1 := by omega
              rw [ite_eq_right (show t % 3 ≠ 0 by omega), ite_eq_left ht3]
              have hm : (t + 1) % C2.length = idx := by rw [hteq, Nat.mod_eq_of_lt hidx_lt]
              have h1 : f' (C2[(t + 1) % C2.length]'(Nat.mod_lt _ (by omega))) = c2 := by
                simpa only [hm] using hf'_idx
              rw [h1]; exact hc_dist.2.2
            · rw [hafter t ht htge]
              have hm : (t + 1) % C2.length = t + 1 := Nat.mod_eq_of_lt htlt
              have h1 : f' (C2[(t + 1) % C2.length]'(Nat.mod_lt _ (by omega))) = f (C2[(t + 2) % C2.length]'(Nat.mod_lt _ (by omega))) := by
                have h2 := hafter (t + 1) htlt (by omega)
                simpa only [hm] using h2
              rw [h1]; exact (htri2 t ht).2.2
            · rw [hafter (C2.length - 1) (by omega) (by omega)]
              have hm : (C2.length - 1 + 1) % C2.length = 0 := by rw [show C2.length - 1 + 1 = C2.length by omega, Nat.mod_self]
              have h1 : f (C2[(C2.length - 1 + 1) % C2.length]'(Nat.mod_lt _ (by omega))) = c2 := by simpa only [hm] using hfC2_0
              have h2 : f' (C2[(C2.length - 1 + 1) % C2.length]'(Nat.mod_lt _ (by omega))) = c0 := by simpa only [hm] using hf'_w0
              rw [h1, h2]; exact hc_dist.2.1.symm
          intro i hi j hj hadj
          rcases hchord2 i hi j hj hadj with rfl | rfl
          · exact hstep_ne i hi
          · exact (hstep_ne j hj).symm
        have hcase_C1_C2 : ∀ i (hi : i < k) j (hj : j < C2.length), G.Adj (C1[i]'hi) (C2[j]'hj) → f' (C1[i]'hi) ≠ f' (C2[j]'hj) := by
          intro i hi j hj hadj
          rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
          · -- `C1[0] = va`'s unique external neighbor in `C2` is `C2[0] = wb`!
            obtain ⟨y0, _, _, huniq, _⟩ := hex_ext va hva 0 (by omega)
            have heq1 := huniq (C2[j]'hj) ((mem_nbrsIn G).mpr ⟨hsub2 _ (List.getElem_mem hj), hadj⟩) (hC1disjC2 _ (List.getElem_mem hj))
            have heq2 := huniq (C2[0]'(by omega)) ((mem_nbrsIn G).mpr
              ⟨hsub2 _ (List.getElem_mem (by omega)), hadj00⟩) (hC1disjC2 _ (List.getElem_mem (by omega)))
            rw [heq1.trans heq2.symm, hf'_v0, hf'_w0]; exact hc_dist.1.symm
          · -- `C1[1] = g va`'s unique external neighbor in `C2` is `C2[idx]`!
            obtain ⟨y0, _, _, huniq, _⟩ := hex_ext va hva 1 (by omega)
            have heq1 := huniq (C2[j]'hj) ((mem_nbrsIn G).mpr ⟨hsub2 _ (List.getElem_mem hj), hadj⟩) (hC1disjC2 _ (List.getElem_mem hj))
            have heq2 := huniq (C2[idx]'hidx_lt) ((mem_nbrsIn G).mpr ⟨hsub2 _ (List.getElem_mem hidx_lt), hv1_wj⟩) (hC1disjC2 _ (List.getElem_mem hidx_lt))
            rw [heq1.trans heq2.symm, hf'_v1, hf'_idx]
            exact hc_dist.2.1
          · -- `i ≥ 2`: `f' (C1[i]) = f (C1[i])`; `j ≠ 0` (since `C2[0]`'s mate is `C1[0]`), so `j ≥ 1`:
            have hj_pos : 1 ≤ j := by
              by_contra h0
              have hj0 : j = 0 := by omega
              subst hj0
              obtain ⟨x0, _, _, huniq, _⟩ := hex_ext wb hwb 0 (by omega)
              have h1 := huniq (C1[i]'hi) ((mem_nbrsIn G).mpr ⟨hsub1 _ (List.getElem_mem hi), hadj.symm⟩) (fun h => hC1disjC2 _ h (List.getElem_mem hi))
              have h2 := huniq (C1[0]'(by omega)) ((mem_nbrsIn G).mpr
                ⟨hsub1 _ (List.getElem_mem (by omega)), hadj00.symm⟩)
                (fun h => hC1disjC2 _ h (List.getElem_mem (by omega)))
              have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd1) (a₁ := ⟨i, hi⟩) (a₂ := ⟨0, by omega⟩) (h1.trans h2.symm))
              dsimp only at this; omega
            rw [hf'_C1_other i hi hi2, hf'_C2_pos j hj hj_pos]
            split_ifs
            · -- `f (C1[i]) ≠ f (C2[(j+1)%k])` because `C2[j] → C2[(j+1)%k]` and `C1[i] ≠ C2[(j+1)%k]`!
              intro hbad
              have hptj : PointsTo G V f (C2[j]'hj) (C2[(j + 1) % C2.length]'(Nat.mod_lt _ (by omega))) :=
                (hiff _ (hsub2 _ (List.getElem_mem hj)) _ (hsub2 _ (List.getElem_mem (Nat.mod_lt (j + 1) (show 0 < C2.length by omega))))).mpr (hstep2 j hj).symm
              have heq := hptj.2.2.2 (C1[i]'hi) ((mem_nbrsIn G).mpr ⟨hsub1 _ (List.getElem_mem hi), hadj.symm⟩) hbad
              exact hC1disjC2 _ (List.getElem_mem (Nat.mod_lt (j + 1) (show 0 < C2.length by omega)))
                (heq ▸ List.getElem_mem hi)
            · exact heq.1 _ (hsub1 _ (List.getElem_mem hi)) _ (hsub2 _ (List.getElem_mem hj)) hadj
        intro x hx y hy hxy
        by_cases hx1 : x ∈ C1
        · rcases hno_leave x hx y hy hxy (Or.inl hx1) with hy1 | hy2
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx1
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy1
            exact hcase_C1_C1 i hi j hj hxy
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx1
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy2
            exact hcase_C1_C2 i hi j hj hxy
        · by_cases hx2 : x ∈ C2
          · rcases hno_leave x hx y hy hxy (Or.inr hx2) with hy1 | hy2
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx2
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy1
              exact (hcase_C1_C2 i hi j hj hxy.symm).symm
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx2
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy2
              exact hcase_C2_C2 i hi j hj hxy
          · have hy1 : y ∉ C1 := fun h => by rcases hno_leave y hy x hx hxy.symm (Or.inl h) with h' | h'; exact hx1 h'; exact hx2 h'
            have hy2 : y ∉ C2 := fun h => by rcases hno_leave y hy x hx hxy.symm (Or.inr h) with h' | h'; exact hx1 h'; exact hx2 h'
            rw [hf'_out x hx1 hx2, hf'_out y hy1 hy2]; exact heq.1 x hx y hy hxy
      -- Verify `f'` preserves color-class counts on `V`!
      have hcc' : ∀ col : Fin 3, (colorClassOn V f' col).card = (colorClassOn V f col).card := by
        -- Swap the two heads on C1 and cycle through 0, idx, ..., k - 1 on C2.
        let pi : Fin N → Fin N := fun u =>
          if u = va then g va
          else if u = g va then va
          else if u = wb then C2[idx]'hidx_lt
          else match C2.idxOf? u with
          | some t => if ht : idx ≤ t ∧ t < C2.length then C2[(t + 1) % C2.length]'(Nat.mod_lt _ (by omega)) else u
          | none => u
        have hwidx : f va = f (C2[idx]'hidx_lt) := by
          rw [hfC2 idx hidx_lt]
          rw [ite_eq_right (show idx % 3 ≠ 0 by omega), ite_eq_right (show idx % 3 ≠ 1 by omega)]
          exact congrArg f hva0.symm
        have hpi_eq : ∀ u ∈ V, f' u = f (pi u) := by
          intro u _
          rw [hf'_apply]
          unfold pi
          by_cases h0 : u = va
          · simp only [eq_true h0, ↓reduceIte]
          by_cases h1 : u = g va
          · simp only [eq_false h0, eq_true h1, ↓reduceIte]
          by_cases h2 : u = wb
          · simp only [eq_false h0, eq_false h1, eq_true h2, ↓reduceIte]
            exact hwidx
          simp only [h0, h1, h2, ↓reduceIte]
          cases C2.idxOf? u with
          | none => rfl
          | some t =>
            by_cases ht : idx ≤ t ∧ t < C2.length
            · simp only [dite_eq_left ht]
            · simp only [dite_eq_right ht]
        have hpiva : pi va = g va := by unfold pi; rw [ite_eq_left (show va = va from rfl)]
        have hpig : pi (g va) = va := by
          unfold pi
          rw [ite_eq_right hvg.symm, ite_eq_left (show g va = g va from rfl)]
        have hpiwb : pi wb = C2[idx]'hidx_lt := by
          unfold pi
          rw [ite_eq_right hwb_ne_va, ite_eq_right hwb_ne_g, ite_eq_left (show wb = wb from rfl)]
        have hpi2 : ∀ t (ht : t < C2.length), 1 ≤ t →
            pi (C2[t]'ht) = if idx ≤ t then C2[(t + 1) % C2.length]'(Nat.mod_lt _ (by omega))
              else C2[t]'ht := by
          intro t ht hpos
          have h0 : C2[t]'ht ≠ va := fun h => hC1disjC2 _ (List.getElem_mem ht) (h ▸ hvaC1)
          have h1 : C2[t]'ht ≠ g va := fun h => hC1disjC2 _ (List.getElem_mem ht) (h ▸ hgvC1)
          have h2 : C2[t]'ht ≠ wb := by
            intro h
            have ht0 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd2)
              (a₁ := ⟨t, ht⟩) (a₂ := ⟨0, by omega⟩) (h.trans hwb0.symm))
            exact (ne_of_gt (show 0 < t from hpos)) ht0
          simp only [pi, h0, h1, h2, ↓reduceIte, hidx_get t ht]
          by_cases hge : idx ≤ t
          · rw [dite_eq_left (And.intro hge ht), ite_eq_left hge]
          · have hn : ¬(idx ≤ t ∧ t < C2.length) := fun h => hge h.1
            rw [dite_eq_right hn, ite_eq_right hge]
        have hpi_after : ∀ t (ht : t < C2.length), idx ≤ t →
            pi (C2[t]'ht) = C2[(t + 1) % C2.length]'(Nat.mod_lt _ (by omega)) := by
          intro t ht hge
          rw [hpi2 t ht (by omega)]
          simp only [hge, ↓reduceIte]
        have hpi_out : ∀ u, u ≠ va → u ≠ g va → u ∉ C2 → pi u = u := by
          intro u h0 h1 hu
          have h2 : u ≠ wb := fun h => hu (h ▸ hwbC2)
          simp only [pi, h0, h1, h2, ↓reduceIte, List.idxOf?_eq_none_iff.mpr hu]
        have hpi_surj : ∀ v ∈ V, ∃ u ∈ V, pi u = v := by
          intro v hv
          by_cases h0 : v = va
          · exact ⟨g va, hmem va hva, hpig.trans h0.symm⟩
          by_cases h1 : v = g va
          · exact ⟨va, hva, hpiva.trans h1.symm⟩
          by_cases hv2 : v ∈ C2
          · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv2
            rcases (by omega : t = 0 ∨ (1 ≤ t ∧ t < idx) ∨ t = idx ∨ idx < t) with
              ht0 | ⟨ht1, hlt⟩ | hti | hgt
            · subst t
              have hlast : C2.length - 1 < C2.length := by omega
              refine ⟨C2[C2.length - 1]'hlast, hsub2 _ (List.getElem_mem hlast), ?_⟩
              rw [hpi_after (C2.length - 1) (by omega) (by omega)]
              exact elemEq (by rw [show C2.length - 1 + 1 = C2.length by omega, Nat.mod_self])
            · refine ⟨_, hv, ?_⟩
              rw [hpi2 t ht ht1]
              simp only [Nat.not_le.mpr hlt, ↓reduceIte]
            · exact ⟨wb, hwb, hpiwb.trans (elemEq hti.symm)⟩
            · have hprev : t - 1 < C2.length := lt_of_le_of_lt (Nat.sub_le t 1) ht
              refine ⟨C2[t - 1]'hprev, hsub2 _ (List.getElem_mem hprev), ?_⟩
              rw [hpi_after (t - 1) (by omega) (by omega)]
              exact elemEq (by rw [show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt ht])
          · exact ⟨v, hv, hpi_out v h0 h1 hv2⟩
        have hsub : V ⊆ V.image pi := fun v hv => Finset.mem_image.mpr (hpi_surj v hv)
        have himg : V = V.image pi := Finset.eq_of_subset_of_card_le hsub Finset.card_image_le
        have hpi_mem : ∀ u ∈ V, pi u ∈ V := fun u hu =>
          by
            have hm := Finset.mem_image_of_mem pi hu
            rw [← himg] at hm
            exact hm
        have hpi_inj : ∀ u ∈ V, ∀ v ∈ V, pi u = pi v → u = v := by
          have hi := Finset.card_image_iff.mp (congrArg Finset.card himg.symm)
          exact fun _ hu _ hv h => hi hu hv h
        intro col
        refine Finset.card_bij (fun u _ => pi u) ?_ ?_ ?_
        · intro u hu; have ⟨huV, hfu⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨hpi_mem u huV, (hpi_eq u huV).symm.trans hfu⟩
        · intro u1 h1 u2 h2 heq; exact hpi_inj u1 (Finset.mem_filter.mp h1).1 u2 (Finset.mem_filter.mp h2).1 heq
        · intro v hv; have ⟨hvV, hfv⟩ := Finset.mem_filter.mp hv
          obtain ⟨u, huV, hpu⟩ := hpi_surj v hvV
          exact ⟨u, Finset.mem_filter.mpr ⟨huV, (hpi_eq u huV).trans (hpu.symm ▸ hfv)⟩, hpu⟩
      have heq' : IsEqualOn G V 3 f' := ⟨hprop', fun i j => by rw [hcc' i, hcc' j]; exact heq.2 i j⟩
      -- Extract `tryLocalMoveA G V 3 f' = none` from `htc_none`!
      have hlma_none : tryLocalMoveA G V 3 f' = none := by
        have h1 := List.findSome?_eq_none_iff.mp htc_none va ((Finset.mem_sort (· ≤ ·)).mpr hva)
        have htrace1 : traceDfCycle G V f va V.card va [] = va :: g va :: rest := hC1_eq
        simp only [htrace1] at h1
        have h2 := List.findSome?_eq_none_iff.mp h1 wb ((Finset.mem_sort (· ≤ ·)).mpr ((mem_nbrsIn G).mpr ⟨hwb, hab⟩))
        have hwb' : wb ∉ va :: g va :: rest := by rw [← hC1_eq]; exact hwbNot
        have hlen' : (traceDfCycle G V f wb V.card wb []).length = (va :: g va :: rest).length := by
          rw [← hC1_eq]; exact hlen12
        simp only [eq_true hwb', eq_true hlen', ↓reduceIte] at h2
        have h3 := List.findSome?_eq_none_iff.mp h2 (C2[idx]'hidx_lt)
          ((Finset.mem_sort (· ≤ ·)).mpr ((mem_nbrsIn G).mpr ⟨hsub2 _ (List.getElem_mem hidx_lt), hv1_eq ▸ hv1_wj⟩))
        have hidx' : (traceDfCycle G V f wb V.card wb []).idxOf? (C2[idx]'hidx_lt) = some idx := hidx_of
        have hshift : matchShiftThreeCycle f (va :: g va :: rest) (traceDfCycle G V f wb V.card wb []) idx = f' := by
          rewrite [← hC1_eq]
          rfl
        simp only [hidx', hshift, decide_eq_true heq', ↓reduceIte] at h3
        exact h3
      -- Show `C2[idx - 1]` misses color `c0` under `f'` (`f'(C2[idx - 1]) = c1 ≠ c0`, and ALL 3 neighbors have color `c2`)!
      have hprev_lt : idx - 1 < C2.length := lt_of_le_of_lt (Nat.sub_le idx 1) hidx_lt
      set wprev := C2[idx - 1]'hprev_lt
      have hwprevV : wprev ∈ V := hsub2 _ (List.getElem_mem hprev_lt)
      have hfwprev' : f' wprev = c1 := by
        unfold wprev
        rw [hbefore (idx - 1) (by omega) (by omega) (by omega), hfC2 (idx - 1) (by omega)]
        have : (idx - 1) % 3 = 1 := by omega
        simp [this]
      have hmiss_c0 : ∀ z ∈ nbrsIn G V wprev, f' z ≠ c0 := by
        intro z hz
        -- `z` is one of `C2[idx - 2]` (`pred`), `C2[idx]` (`succ`), or `mate(wprev) ∈ C1`!
        by_cases hzC2 : z ∈ C2
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hzC2
          rcases hchord2 (idx - 1) hprev_lt j hj ((mem_nbrsIn G).mp hz).2 with rfl | hprev
          · have hm : (idx - 1 + 1) % C2.length = idx := by rw [show idx - 1 + 1 = idx by omega, Nat.mod_eq_of_lt hidx_lt]
            have h1 : f' (C2[(idx - 1 + 1) % C2.length]'(Nat.mod_lt _ (by omega))) = c2 := by
              simpa only [hm] using hf'_idx
            rw [h1]; exact hc_dist.2.1.symm
          · change idx - 1 = (j + 1) % C2.length at hprev
            have hj_eq : j = idx - 2 := by
              by_cases hlt : j + 1 < C2.length
              · rw [Nat.mod_eq_of_lt hlt] at hprev; omega
              · rw [show j + 1 = C2.length by omega, Nat.mod_self] at hprev; omega
            subst hj_eq
            rw [hbefore (idx - 2) (by omega) (by omega) (by omega), hfC2 (idx - 2) (by omega)]
            have : (idx - 2) % 3 = 0 := by omega
            simp [this, hc_dist.2.1.symm]
        · -- `z ∉ C2` ⇒ `z` is the external neighbor of `wprev` in `C1`, with `f z = f(C2[idx - 2]) = c2`!
          obtain ⟨z0, _, _, huniq, hfz0⟩ := hex_ext wb hwb (idx - 1) hprev_lt
          have hzeq : z = z0 := huniq z hz hzC2
          obtain ⟨z1, hz1C1, hwz1⟩ := hperf2 wprev (List.getElem_mem hprev_lt)
          have hzeq1 : z = z1 := hzeq.trans (huniq z1 ((mem_nbrsIn G).mpr ⟨hsub1 z1 hz1C1, hwz1⟩) (fun h => hC1disjC2 z1 h hz1C1)).symm
          have hfz_c2 : f z = c2 := by
            rw [hzeq, hfz0]
            change f (C2[(idx - 1 + C2.length - 1) % C2.length]'(Nat.mod_lt _ (by omega))) = c2
            rw [hfC2 _ (Nat.mod_lt _ (by omega))]
            have hm : (idx - 1 + C2.length - 1) % C2.length = idx - 2 := by
              rw [show idx - 1 + C2.length - 1 = (idx - 2) + C2.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h3 : (idx - 2) % 3 = 0 := by omega
            simp [hm, h3]
          obtain ⟨iz, hiz, rfl⟩ := List.mem_iff_getElem.mp (show z ∈ C1 from hzeq1.symm ▸ hz1C1)
          have hiz2 : 2 ≤ iz := by
            by_contra hlt
            rcases (by omega : iz = 0 ∨ iz = 1) with rfl | rfl
            · exact hc_dist.2.1 hfz_c2
            · exact hc_dist.2.2 hfz_c2
          rw [hf'_C1_other iz hiz hiz2, hfz_c2]; exact hc_dist.2.1.symm
      -- Now `tryLocalMoveA G V 3 f' = none` contradicts `(wprev, c0)`!
      unfold tryLocalMoveA at hlma_none
      have h1 := List.findSome?_eq_none_iff.mp hlma_none wprev ((Finset.mem_sort (· ≤ ·)).mpr hwprevV)
      cases hfc : (List.finRange 3).find? (fun c =>
          decide (c ≠ f' wprev ∧ ∀ y ∈ nbrsIn G V wprev, f' y ≠ c)) with
      | some _ => rw [hfc] at h1; simp at h1
      | none =>
        have hne : c0 ≠ f' wprev := by rw [hfwprev']; exact hc_dist.1
        exact List.find?_eq_none.mp hfc c0 (List.mem_finRange c0) (decide_eq_true ⟨hne, hmiss_c0⟩)
  -- Finally apply `hphase2_idx2` THREE times to derive `C'[4 % k] = C'[1]`, impossible for `k ≥ 6`!
  have hsize0 : 6 ≤ (cyc u0).length := (hcyc_struct u0 hu0V).1
  have hsize' : 6 ≤ (cyc w0).length := (hcyc_struct w0 hw0V).1
  have hk'6 : 6 ≤ C'.length := hsize'
  have hk6 : 6 ≤ C.length := hsize0
  have hu0_eq : C[0]'(by omega) = u0 := (hcyc u0 hu0V).2.2.2.1 (by omega)
  have hu0w0 : G.Adj u0 w0 := hu0_eq ▸ ((mem_nbrsIn G).mp hw0N).2
  have h1 : G.Adj (g u0) (g (g w0)) :=
    hphase2_idx2 u0 w0 hu0V hw0V hu0w0 hw0NC hlen_eq hmatch_C_to_C' (fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy; exact hall_C'_to_C j hj)
  have hgu0V : g u0 ∈ V := hmem u0 hu0V
  have hggw0V : g (g w0) ∈ V := hmem _ (hmem w0 hw0V)
  have hgu0_in_C : g u0 ∈ C := hcyc_g_mem u0 hu0V u0 (hstart_mem u0 hu0V)
  have hggw0_in_C' : g (g w0) ∈ C' := hcyc_g_mem w0 hw0V _ (hcyc_g_mem w0 hw0V w0 (hstart_mem w0 hw0V))
  have h2 : G.Adj (g (g u0)) (g (g (g (g w0)))) := by
    refine hphase2_idx2 (g u0) (g (g w0)) hgu0V hggw0V h1
      (fun h => hC'disjC _ hggw0_in_C' (((hcyc_same_set u0 hu0V _ hgu0_in_C).1 _).mp h))
      (by rw [(hcyc_same_set w0 hw0V _ hggw0_in_C').2, (hcyc_same_set u0 hu0V _ hgu0_in_C).2]; exact hlen_eq)
      (fun x hx => by
        obtain ⟨y, hy, hxy⟩ := hmatch_C_to_C' x (((hcyc_same_set u0 hu0V _ hgu0_in_C).1 x).mp hx)
        exact ⟨y, ((hcyc_same_set w0 hw0V _ hggw0_in_C').1 y).mpr hy, hxy⟩)
      (fun y hy => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (((hcyc_same_set w0 hw0V _ hggw0_in_C').1 y).mp hy)
        obtain ⟨x, hx, hyx⟩ := hall_C'_to_C j hj
        exact ⟨x, ((hcyc_same_set u0 hu0V _ hgu0_in_C).1 x).mpr hx, hyx⟩)
  have h3 : G.Adj (g w0) (g (g u0)) :=
    hphase2_idx2 w0 u0 hw0V hu0V hu0w0.symm (fun h => hC'disjC u0 h (hstart_mem u0 hu0V))
      hlen_eq.symm
      (fun y hy => by obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy; exact hall_C'_to_C j hj)
      hmatch_C_to_C'
  -- Express `g (g u0) = C[2]`, `g w0 = C'[1]`, `g^4 w0 = C'[4]`!
  have hC2_eq : g (g u0) = C[2]'(by omega) := (hget u0 hu0V 2 (by omega)).symm
  have hC'1_eq : g w0 = C'[1]'(by omega) := (hget w0 hw0V 1 (by omega)).symm
  have hC'4_eq : g (g (g (g w0))) = C'[4]'(by omega) := (hget w0 hw0V 4 (by omega)).symm
  -- By uniqueness of the external neighbor of `C[2]`, `C'[4] = C'[1]`, contradicting `C'.Nodup`!
  obtain ⟨y0, _, _, huniq, _⟩ := hex_ext u0 hu0V 2 (by omega)
  rw [hC2_eq, hC'4_eq] at h2
  rw [hC2_eq, hC'1_eq] at h3
  have hm4 := List.getElem_mem (show 4 < C'.length by omega)
  have hm1 := List.getElem_mem (show 1 < C'.length by omega)
  have heq4 := huniq _ ((mem_nbrsIn G).mpr ⟨(hcyc w0 hw0V).2.2.1 _ hm4, h2⟩) (hC'disjC _ hm4)
  have heq1 := huniq _ ((mem_nbrsIn G).mpr ⟨(hcyc w0 hw0V).2.2.1 _ hm1, h3.symm⟩) (hC'disjC _ hm1)
  have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (hcyc w0 hw0V).1)
    (a₁ := ⟨4, by omega⟩) (a₂ := ⟨1, by omega⟩) (heq4.trans heq1.symm))
  dsimp only at this; omega

/-! ### 4. Cliques of Order `r - 1`: Lemma 9.7 (`lem:overlap`) -/

/-- The `(r - 1)`-clique `Q_v = insert v (inNbrsDf G V f v)` associated to vertex `v`. -/
def cliqueOf (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (f : Fin N → Fin r) (v : Fin N) : Finset (Fin N) :=
  insert v (inNbrsDf G V f v)

/-- **Lemma 9.7 (`lem:overlap`, Part A)**: For any `(r - 1)`-clique `Q ⊆ V` and `x ∈ V \ Q`,
`x` has at most `1` out-neighbor in `Q` and at most `2` neighbors in `Q`! -/
lemma overlap_outside_bounds (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V Q : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r}
    (hr : 4 ≤ r) (hOre : HasOreOn G V (2 * r)) (hprop : IsProperOn G V r f)
    (hKfree : ∀ K ⊆ V, K.card = r → ¬ IsCliqueIn G K)
    (hloc : tryLocalMoves G V r f = none)
    (hQV : Q ⊆ V) (hQc : Q.card = r - 1) (hQcl : IsCliqueIn G Q)
    {x : Fin N} (hxV : x ∈ V) (hxNQ : x ∉ Q) :
    (outNbrsDf G V f x ∩ Q).card ≤ 1 ∧ (nbrsIn G V x ∩ Q).card ≤ 2 := by
  obtain ⟨_, _, hcl_in, hdup⟩ := regular_of_Kfree_no_local G (by omega) hOre hprop hKfree hloc
  have hout1 : (outNbrsDf G V f x ∩ Q).card ≤ 1 := by
    by_contra hgt
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (outNbrsDf G V f x ∩ Q).card)
    have ⟨hy1O, hy1Q⟩ := Finset.mem_inter.mp hy1
    have ⟨hy2O, hy2Q⟩ := Finset.mem_inter.mp hy2
    have hpt1 : PointsTo G V f x y1 := (Finset.mem_filter.mp hy1O).2
    have hpt2 : PointsTo G V f x y2 := (Finset.mem_filter.mp hy2O).2
    have hx_in1 : x ∈ insert y1 (inNbrsDf G V f y1) :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hxV, hpt1.2.2.1.symm⟩, hpt1⟩)
    have hx_in2 : x ∈ insert y2 (inNbrsDf G V f y2) :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hxV, hpt2.2.2.1.symm⟩, hpt2⟩)
    -- Show EVERY `z ∈ Q` is adjacent to `x`!
    have hall_adj : ∀ z ∈ Q, G.Adj x z := by
      intro z hzQ
      by_cases hz1 : z = y1
      · exact hz1 ▸ hpt1.2.2.1
      · by_cases hz2 : z = y2
        · exact hz2 ▸ hpt2.2.2.1
        · -- `z` sees both `y1` and `y2`, whose colors differ (since `G.Adj y1 y2`!).
          -- Since the two non-out-neighbors of `z` share ONE color, `z` MUST point to `y1` OR `y2`!
          have hzV : z ∈ V := hQV hzQ
          have hy1z : G.Adj z y1 := hQcl z hzQ y1 hy1Q hz1
          have hy2z : G.Adj z y2 := hQcl z hzQ y2 hy2Q hz2
          have hfy12 : f y1 ≠ f y2 := hprop y1 (hQV hy1Q) y2 (hQV hy2Q) (hQcl y1 hy1Q y2 hy2Q hy12)
          obtain ⟨a, b, _, _, _, hfab, hdiff, _⟩ := hdup z hzV
          have hpt_or : PointsTo G V f z y1 ∨ PointsTo G V f z y2 := by
            by_contra hneither; push Not at hneither
            have h1 : y1 ∈ ({a, b} : Finset (Fin N)) := hdiff ▸ Finset.mem_sdiff.mpr
              ⟨(mem_nbrsIn G).mpr ⟨hQV hy1Q, hy1z⟩, fun h => hneither.1 (Finset.mem_filter.mp h).2⟩
            have h2 : y2 ∈ ({a, b} : Finset (Fin N)) := hdiff ▸ Finset.mem_sdiff.mpr
              ⟨(mem_nbrsIn G).mpr ⟨hQV hy2Q, hy2z⟩, fun h => hneither.2 (Finset.mem_filter.mp h).2⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hy12 rfl
            · exact hfy12 hfab
            · exact hfy12 hfab.symm
            · exact hy12 rfl
          have hxz : x ≠ z := fun h => hxNQ (h ▸ hzQ)
          rcases hpt_or with hz1p | hz2p
          · exact (hcl_in y1 (hQV hy1Q)).1 x hx_in1 z
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hzV, hy1z.symm⟩, hz1p⟩)) hxz
          · exact (hcl_in y2 (hQV hy2Q)).1 x hx_in2 z
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hzV, hy2z.symm⟩, hz2p⟩)) hxz
    -- Therefore `insert x Q` is a `K_r`, contradicting `hKfree`!
    refine hKfree (insert x Q) (Finset.insert_subset hxV hQV)
      (by rw [Finset.card_insert_of_notMem hxNQ, hQc]; omega) ?_
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | huQ <;> rcases Finset.mem_insert.mp hv with rfl | hvQ
    · exact absurd rfl huv
    · exact hall_adj v hvQ
    · exact (hall_adj u huQ).symm
    · exact hQcl u huQ v hvQ huv
  refine ⟨hout1, ?_⟩
  obtain ⟨a, b, _, _, _, hfab, hdiff, _⟩ := hdup x hxV
  have hnonout1 : ((nbrsIn G V x \ outNbrsDf G V f x) ∩ Q).card ≤ 1 := by
    by_contra hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < ((nbrsIn G V x \ outNbrsDf G V f x) ∩ Q).card)
    have ⟨huD, huQ⟩ := Finset.mem_inter.mp hu; have ⟨hvD, hvQ⟩ := Finset.mem_inter.mp hv
    rw [hdiff] at huD hvD; simp only [Finset.mem_insert, Finset.mem_singleton] at huD hvD
    have hfuv : f u = f v := by rcases huD with rfl | rfl <;> rcases hvD with rfl | rfl <;> simp [hfab]
    exact hprop u (hQV huQ) v (hQV hvQ) (hQcl u huQ v hvQ huv) hfuv
  have hsub : nbrsIn G V x ∩ Q ⊆ (outNbrsDf G V f x ∩ Q) ∪ ((nbrsIn G V x \ outNbrsDf G V f x) ∩ Q) := by
    intro w hw; have ⟨hwN, hwQ⟩ := Finset.mem_inter.mp hw
    by_cases hwo : w ∈ outNbrsDf G V f x
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwo, hwQ⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwN, hwo⟩, hwQ⟩)
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))

/-- **Lemma 9.7 (`lem:overlap`, Part B)**: Two distinct intersecting `(r - 1)`-cliques `Q_1, Q_2` satisfy
`r - 3 ≤ (Q_1 ∩ Q_2).card ≤ 2`! -/
lemma overlap_intersecting_bounds (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V Q1 Q2 : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r}
    (hr : 4 ≤ r) (hOre : HasOreOn G V (2 * r)) (hprop : IsProperOn G V r f)
    (hKfree : ∀ K ⊆ V, K.card = r → ¬ IsCliqueIn G K)
    (hloc : tryLocalMoves G V r f = none)
    (hQ1V : Q1 ⊆ V) (hQ1c : Q1.card = r - 1) (hQ1cl : IsCliqueIn G Q1)
    (hQ2V : Q2 ⊆ V) (hQ2c : Q2.card = r - 1) (hQ2cl : IsCliqueIn G Q2)
    (hne : Q1 ≠ Q2) (hinter : (Q1 ∩ Q2).Nonempty) :
    r - 3 ≤ (Q1 ∩ Q2).card ∧ (Q1 ∩ Q2).card ≤ 2 := by
  obtain ⟨hreg, _, _, _⟩ := regular_of_Kfree_no_local G (by omega) hOre hprop hKfree hloc
  constructor
  · obtain ⟨w, hw⟩ := hinter
    have ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    have hsub : (Q1 ∪ Q2).erase w ⊆ nbrsIn G V w := fun u hu => by
      have ⟨huw, hu12⟩ := Finset.mem_erase.mp hu
      rcases Finset.mem_union.mp hu12 with hu1 | hu2
      · exact (mem_nbrsIn G).mpr ⟨hQ1V hu1, hQ1cl w hw1 u hu1 huw.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hQ2V hu2, hQ2cl w hw2 u hu2 huw.symm⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hw1)] at hle
    have hu_card := Finset.card_union_add_card_inter Q1 Q2
    have hdw := hreg w (hQ1V hw1); unfold degIn at hdw
    omega
  · have hdiff_ne : (Q1 \ Q2).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hne (Finset.eq_of_subset_of_card_le hemp (by omega))
    obtain ⟨x, hx⟩ := hdiff_ne
    have ⟨hx1, hxN2⟩ := Finset.mem_sdiff.mp hx
    have hsub : Q1 ∩ Q2 ⊆ nbrsIn G V x ∩ Q2 := fun u hu => by
      have ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_inter.mpr ⟨(mem_nbrsIn G).mpr ⟨hQ2V hu2, hQ1cl x hx1 u hu1 (fun h => hxN2 (h ▸ hu2))⟩, hu2⟩
    exact le_trans (Finset.card_le_card hsub)
      (overlap_outside_bounds G hr hOre hprop hKfree hloc hQ2V hQ2c hQ2cl (hQ1V hx1) hxN2).2

/-- **Lemma 9.7 (`lem:overlap`, Part C)**: In ANY nonempty adjacency-closed subset `C ⊆ V` (e.g. a component
or all of `V`), `trialSwaps G V r 1 f = none` forces two DISTINCT intersecting `cliqueOf`s inside `C`! -/
lemma overlap_exists_intersecting (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V C : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r}
    (hr : 4 ≤ r) (hOre : HasOreOn G V (2 * r)) (heq : IsEqualOn G V r f)
    (hKfree : ∀ K ⊆ V, K.card = r → ¬ IsCliqueIn G K)
    (hnone : trialSwaps G V r 1 f = none)
    (hCV : C ⊆ V) (hCne : C.Nonempty) (hCclosed : ∀ x ∈ C, ∀ y ∈ V, G.Adj x y → y ∈ C) :
    ∃ u ∈ C, ∃ v ∈ C, cliqueOf G V f u ≠ cliqueOf G V f v ∧
      (cliqueOf G V f u ∩ cliqueOf G V f v).Nonempty := by
  by_contra hdisj_all; push Not at hdisj_all
  have hloc := trialSwaps_none_local G hnone
  obtain ⟨_, hdeg, hcl_in, hdup⟩ := regular_of_Kfree_no_local G (by omega) hOre heq.1 hKfree hloc
  have hQsubC : ∀ u ∈ C, cliqueOf G V f u ⊆ C := fun u hu w hw => by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hu
    · exact hCclosed u hu w ((mem_nbrsIn G).mp (Finset.mem_filter.mp hw').1).1
        ((mem_nbrsIn G).mp (Finset.mem_filter.mp hw').1).2
  have hQdisj : ∀ u ∈ C, ∀ v ∈ C, cliqueOf G V f u = cliqueOf G V f v ∨ Disjoint (cliqueOf G V f u) (cliqueOf G V f v) := by
    intro u hu v hv
    by_cases heqv : cliqueOf G V f u = cliqueOf G V f v
    · exact Or.inl heqv
    · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr (hdisj_all u hu v hv heqv))
  -- For EVERY `u ∈ C`, `outNbrsDf G V f u = (cliqueOf G V f u).erase u` (and every pair in `cliqueOf G V f u` is mutual)!
  have hout_eq_Q : ∀ u ∈ C, outNbrsDf G V f u = (cliqueOf G V f u).erase u := fun u hu => by
    have hsub : outNbrsDf G V f u ⊆ (cliqueOf G V f u).erase u := fun w hw => by
      have hp := (Finset.mem_filter.mp hw).2
      have hwC : w ∈ C := hCclosed u hu w hp.2.1 hp.2.2.1
      have hu_in_Qw : u ∈ cliqueOf G V f w :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hCV hu, hp.2.2.1.symm⟩, hp⟩)
      have hQeq : cliqueOf G V f u = cliqueOf G V f w := (hQdisj u hu w hwC).resolve_right (fun hd =>
        Finset.disjoint_left.mp hd (Finset.mem_insert_self u _) hu_in_Qw)
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hp.2.2.1).symm, hQeq ▸ Finset.mem_insert_self w _⟩
    exact Finset.eq_of_subset_of_card_le hsub (by
      unfold cliqueOf
      rewrite [Finset.card_erase_of_mem (Finset.mem_insert_self u _), (hcl_in u (hCV hu)).2,
        (hdeg u (hCV hu)).1]
      omega)
  -- Pick `v ∈ C`, let `{x, y}` be its two duplicated-color neighbors outside `cliqueOf G V f v`!
  obtain ⟨v, hvC⟩ := hCne
  obtain ⟨x, y, hxy, hxN, hyN, hfxy, hvdiff, _⟩ := hdup v (hCV hvC)
  have hxV : x ∈ V := ((mem_nbrsIn G).mp hxN).1; have hvx : G.Adj v x := ((mem_nbrsIn G).mp hxN).2
  have hyV : y ∈ V := ((mem_nbrsIn G).mp hyN).1; have hvy : G.Adj v y := ((mem_nbrsIn G).mp hyN).2
  have hxC : x ∈ C := hCclosed v hvC x hxV hvx
  have hyC : y ∈ C := hCclosed v hvC y hyV hvy
  have hxNotQv : x ∉ cliqueOf G V f v := fun hm => by
    have hxo : x ∈ outNbrsDf G V f v := hout_eq_Q v hvC ▸ Finset.mem_erase.mpr ⟨(G.ne_of_adj hvx).symm, hm⟩
    exact (Finset.mem_sdiff.mp (hvdiff ▸ Finset.mem_insert_self x {y})).2 hxo
  have hyNotQv : y ∉ cliqueOf G V f v := fun hm => by
    have hyo : y ∈ outNbrsDf G V f v := hout_eq_Q v hvC ▸ Finset.mem_erase.mpr ⟨(G.ne_of_adj hvy).symm, hm⟩
    exact (Finset.mem_sdiff.mp (hvdiff ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2 hyo
  have hQx_disj_Qv : Disjoint (cliqueOf G V f x) (cliqueOf G V f v) :=
    (hQdisj x hxC v hvC).resolve_left (fun h => hxNotQv (h ▸ Finset.mem_insert_self x _))
  have hQy_disj_Qv : Disjoint (cliqueOf G V f y) (cliqueOf G V f v) :=
    (hQdisj y hyC v hvC).resolve_left (fun h => hyNotQv (h ▸ Finset.mem_insert_self y _))
  -- Inside `cliqueOf G V f x` (card `r - 1 ≥ 3`, all distinct colors), pick `x' ≠ x` with `f x' ≠ f v`!
  have hex_x' : ∃ x' ∈ cliqueOf G V f x, x' ≠ x ∧ f x' ≠ f v := by
    by_contra hno
    push Not at hno
    have hle : ((cliqueOf G V f x).erase x).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ⟨hax, haQ⟩ := Finset.mem_erase.mp ha
      have ⟨hbx, hbQ⟩ := Finset.mem_erase.mp hb
      by_contra hab
      exact heq.1 a (hCV (hQsubC x hxC haQ)) b (hCV (hQsubC x hxC hbQ))
        ((hcl_in x hxV).1 a haQ b hbQ hab)
        ((hno a haQ hax).trans (hno b hbQ hbx).symm)
    rw [← hout_eq_Q x hxC, (hdeg x hxV).1] at hle
    omega
  obtain ⟨x', hx'Qx, hx'x, _⟩ := hex_x'
  have hx'C : x' ∈ C := hQsubC x hxC hx'Qx
  have hx'V : x' ∈ V := hCV hx'C
  -- `x, x'` is a mutual pair (`x' ∈ outNbrsDf x` and `x ∈ outNbrsDf x'`)!
  have hmut : IsMutualPair G V f x x' := by
    have h1 : x' ∈ outNbrsDf G V f x := hout_eq_Q x hxC ▸ Finset.mem_erase.mpr ⟨hx'x, hx'Qx⟩
    have hQeq : cliqueOf G V f x' = cliqueOf G V f x := (hQdisj x' hx'C x hxC).resolve_right (fun hd =>
      Finset.disjoint_left.mp hd (Finset.mem_insert_self x' _) hx'Qx)
    have h2 : x ∈ outNbrsDf G V f x' := hout_eq_Q x' hx'C ▸ Finset.mem_erase.mpr ⟨hx'x.symm, hQeq ▸ Finset.mem_insert_self x _⟩
    exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  -- `x'` is NOT adjacent to `v` (since `nbrsIn v = outNbrsDf v ∪ {x, y}`, `x' ∉ cliqueOf v`, `x' ≠ x`, and `x' ≠ y` by color `f x' ≠ f x = f y`)!
  have hna_vx' : ¬ G.Adj v x' := fun hadj => by
    have hx'N : x' ∈ nbrsIn G V v := (mem_nbrsIn G).mpr ⟨hx'V, hadj⟩
    have hx'NO : x' ∉ outNbrsDf G V f v := fun ho =>
      Finset.disjoint_left.mp hQx_disj_Qv hx'Qx (Finset.mem_of_mem_erase (hout_eq_Q v hvC ▸ ho))
    have hx'xy : x' ∈ ({x, y} : Finset (Fin N)) := hvdiff ▸ Finset.mem_sdiff.mpr ⟨hx'N, hx'NO⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'xy
    have h := hx'xy.resolve_left hx'x
    exact heq.1 x hxV x' hx'V hmut.1.2.2.1 (hfxy.trans (congrArg f h.symm))
  -- Switch `x, x'` (`f1 := swapColors f x x'`)!
  set f1 := swapColors f x x'
  have hloc1 : tryLocalMoves G V r f1 = none := trialSwaps_none_local G (trialSwaps_none_step G hnone hmut)
  have heq1 := (swapColors_mutual_equal G heq hmut).1
  obtain ⟨_, _, hcl_in1, _⟩ := regular_of_Kfree_no_local G (by omega) hOre heq1.1 hKfree hloc1
  -- Under `f1`, `v →_{f1} y`!
  have hf1_v_y : PointsTo G V f1 v y := by
    have hyx' : y ≠ x' := fun h => heq.1 x hxV x' hx'V hmut.1.2.2.1 (hfxy.trans (h ▸ rfl))
    have hf1_y : f1 y = f y := by unfold f1 swapColors; rw [Function.update_of_ne hyx', Function.update_of_ne hxy.symm]
    refine ⟨hCV hvC, hyV, hvy, fun w hw hfw => ?_⟩
    by_cases hwx : w = x
    · subst w
      have hf1_x : f1 x = f x' := by unfold f1 swapColors; rw [Function.update_of_ne hx'x.symm, Function.update_self]
      rw [hf1_x, hf1_y, ← hfxy] at hfw
      exact absurd hfw.symm (heq.1 x hxV x' hx'V hmut.1.2.2.1)
    · have hwx' : w ≠ x' := fun h => hna_vx' (h ▸ ((mem_nbrsIn G).mp hw).2)
      have hf1_w : f1 w = f w := by unfold f1 swapColors; rw [Function.update_of_ne hwx', Function.update_of_ne hwx]
      rw [hf1_w, hf1_y] at hfw
      by_cases hwo : w ∈ outNbrsDf G V f v
      · exfalso
        have hwy : w = y := ((Finset.mem_filter.mp hwo).2.2.2.2 y hyN hfw.symm).symm
        exact hyNotQv (hwy ▸ Finset.mem_of_mem_erase (hout_eq_Q v hvC ▸ hwo))
      · have hwxy : w ∈ ({x, y} : Finset (Fin N)) := hvdiff ▸ Finset.mem_sdiff.mpr ⟨hw, hwo⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwxy
        exact hwxy.resolve_left hwx
  -- Therefore `cliqueOf G V f1 y` is an `(r - 1)`-clique (card `≥ 3`) containing BOTH `v` and `y`!
  -- Pick a 3rd vertex `z ∈ cliqueOf G V f1 y \ {v, y}`: `z` sees both `v` and `y`, so `z ∈ cliqueOf G V f v`!
  -- Then `v, z ∈ nbrsIn G V y \ outNbrsDf G V f y`, forcing `f v = f z`, contradicting `G.Adj v z`!
  have hv_in_Qy1 : v ∈ cliqueOf G V f1 y :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hCV hvC, hvy.symm⟩, hf1_v_y⟩)
  have hvy_ne : v ≠ y := G.ne_of_adj hvy
  have hex_z : ((cliqueOf G V f1 y).erase y |>.erase v).Nonempty := Finset.card_pos.mp (by
    have hcard : (cliqueOf G V f1 y).card = r - 1 := (hcl_in1 y hyV).2
    have hy : y ∈ cliqueOf G V f1 y := Finset.mem_insert_self y _
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvy_ne, hv_in_Qy1⟩),
        Finset.card_erase_of_mem hy, hcard]
    omega)
  obtain ⟨z, hz⟩ := hex_z
  have ⟨hzv, hze⟩ := Finset.mem_erase.mp hz
  have ⟨hzy, hzQy1⟩ := Finset.mem_erase.mp hze
  have hvz : G.Adj v z := (hcl_in1 y hyV).1 v hv_in_Qy1 z hzQy1 hzv.symm
  have hyz : G.Adj y z := (hcl_in1 y hyV).1 y (Finset.mem_insert_self y _) z hzQy1 hzy.symm
  have hzV : z ∈ V := by
    rcases Finset.mem_insert.mp hzQy1 with rfl | hz'
    · exact hyV
    · exact ((mem_nbrsIn G).mp (Finset.mem_filter.mp hz').1).1
  have hz_in_Qv : z ∈ cliqueOf G V f v := by
    by_contra hzNQ
    have hzNO : z ∉ outNbrsDf G V f v := fun h => hzNQ (Finset.mem_of_mem_erase (hout_eq_Q v hvC ▸ h))
    have hzxy : z ∈ ({x, y} : Finset (Fin N)) := hvdiff ▸ Finset.mem_sdiff.mpr ⟨(mem_nbrsIn G).mpr ⟨hzV, hvz⟩, hzNO⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzxy
    have hzx := hzxy.resolve_right hzy
    exact heq.1 z hzV y hyV hyz.symm ((congrArg f hzx).trans hfxy)
  obtain ⟨a, b, _, _, _, hfab, hydiff, _⟩ := hdup y hyV
  have hv_no_y : v ∈ ({a, b} : Finset (Fin N)) := hydiff ▸ Finset.mem_sdiff.mpr
    ⟨(mem_nbrsIn G).mpr ⟨hCV hvC, hvy.symm⟩, fun ho =>
      Finset.disjoint_left.mp hQy_disj_Qv (Finset.mem_of_mem_erase (hout_eq_Q y hyC ▸ ho)) (Finset.mem_insert_self v _)⟩
  have hz_no_y : z ∈ ({a, b} : Finset (Fin N)) := hydiff ▸ Finset.mem_sdiff.mpr
    ⟨(mem_nbrsIn G).mpr ⟨hzV, hyz⟩, fun ho =>
      Finset.disjoint_left.mp hQy_disj_Qv (Finset.mem_of_mem_erase (hout_eq_Q y hyC ▸ ho)) hz_in_Qv⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv_no_y hz_no_y
  have hfvz : f v = f z := by rcases hv_no_y with rfl | rfl <;> rcases hz_no_y with rfl | rfl <;> simp [hfab]
  exact heq.1 v (hCV hvC) z hzV hvz hfvz

/-- **Corollary of Lemma 9.7 (`r ≥ 6`)**: For `r ≥ 6` and nonempty `V`, `trialSwaps G V r 1 f = none` is impossible! -/
lemma no_regular_Kfree_r_ge_6 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r}
    (hr : 6 ≤ r) (hOre : HasOreOn G V (2 * r)) (heq : IsEqualOn G V r f)
    (hKfree : ∀ K ⊆ V, K.card = r → ¬ IsCliqueIn G K)
    (hVne : V.Nonempty) (hnone : trialSwaps G V r 1 f = none) : False := by
  have hloc := trialSwaps_none_local G hnone
  obtain ⟨_, _, hcl_in, _⟩ := regular_of_Kfree_no_local G (by omega) hOre heq.1 hKfree hloc
  obtain ⟨u, hu, v, hv, hne, hinter⟩ :=
    overlap_exists_intersecting G (by omega) hOre heq hKfree hnone (show V ⊆ V from fun _ h => h) hVne (fun _ _ y hy _ => hy)
  have hQsub : ∀ w ∈ V, cliqueOf G V f w ⊆ V := fun w hw z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hw
    · exact ((mem_nbrsIn G).mp (Finset.mem_filter.mp hz').1).1
  have hbounds := overlap_intersecting_bounds G (by omega) hOre heq.1 hKfree hloc
    (hQsub u hu) (hcl_in u hu).2 (hcl_in u hu).1
    (hQsub v hv) (hcl_in v hv).2 (hcl_in v hv).1 hne hinter
  omega

/-! ### 5. Five Colors: Lemma 9.8 (`lem:five`) -/

lemma trialSwaps_none_mono (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r d1 d2 : ℕ} {f : Fin N → Fin r}
    (hle : d1 ≤ d2) (hnone : trialSwaps G V r d2 f = none) :
    trialSwaps G V r d1 f = none := by
  induction d1 generalizing d2 f with
  | zero => exact trialSwaps_none_local G hnone
  | succ d1 ih =>
    cases d2 with
    | zero => omega
    | succ d2 =>
      have hloc := trialSwaps_none_local G hnone
      unfold trialSwaps
      rw [hloc]
      rw [List.findSome?_eq_none_iff]
      intro x hx
      rw [List.findSome?_eq_none_iff]
      intro y hy
      by_cases hc : x < y ∧ IsMutualPair G V f x y
      · simp only [eq_true hc, ↓reduceIte]
        exact ih (by omega) (trialSwaps_none_step G hnone hc.2)
      · simp only [eq_false hc, ↓reduceIte]

lemma isMutualPair_swapColors (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r} {x y : Fin N}
    (hprop : IsProperOn G V r f) (hmut : IsMutualPair G V f x y) :
    IsMutualPair G V (swapColors f x y) x y := by
  have hxV : x ∈ V := hmut.1.1; have hyV : y ∈ V := hmut.1.2.1; have hxy : G.Adj x y := hmut.1.2.2.1
  have hne : x ≠ y := G.ne_of_adj hxy
  have hfx : swapColors f x y x = f y := by unfold swapColors; rw [Function.update_of_ne hne, Function.update_self]
  have hfy : swapColors f x y y = f x := by unfold swapColors; rw [Function.update_self]
  constructor
  · refine ⟨hxV, hyV, hxy, fun u hu hfu => ?_⟩
    by_contra huy
    have hux : u ≠ x := (G.ne_of_adj ((mem_nbrsIn G).mp hu).2).symm
    have hfu' : swapColors f x y u = f u := by unfold swapColors; rw [Function.update_of_ne huy, Function.update_of_ne hux]
    rw [hfu', hfy] at hfu
    exact hprop x hxV u ((mem_nbrsIn G).mp hu).1 ((mem_nbrsIn G).mp hu).2 hfu.symm
  · refine ⟨hyV, hxV, hxy.symm, fun u hu hfu => ?_⟩
    by_contra hux
    have huy : u ≠ y := (G.ne_of_adj ((mem_nbrsIn G).mp hu).2).symm
    have hfu' : swapColors f x y u = f u := by unfold swapColors; rw [Function.update_of_ne huy, Function.update_of_ne hux]
    rw [hfu', hfx] at hfu
    exact hprop y hyV u ((mem_nbrsIn G).mp hu).1 ((mem_nbrsIn G).mp hu).2 hfu.symm

set_option maxHeartbeats 6000000 in
/-- **Lemma 9.8 (`lem:five`)**: In the 5-color regular `K_5`-free case, if `trialSwaps G V 5 2 f = none`,
then every connected component of `G[V]` is an induced copy of `F_1`, hence `HasBasicDecomp G V 5`! -/
theorem regular_Kfree_r5_hasBasicDecomp (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {f : Fin N → Fin 5}
    (hOre : HasOreOn G V 10) (heq : IsEqualOn G V 5 f)
    (hKfree : ∀ K ⊆ V, K.card = 5 → ¬ IsCliqueIn G K)
    (hnone : trialSwaps G V 5 2 f = none) :
    HasBasicDecomp G V 5 := by
  have hnone1 : trialSwaps G V 5 1 f = none := trialSwaps_none_mono G (by omega) hnone
  have hloc : tryLocalMoves G V 5 f = none := trialSwaps_none_local G hnone
  obtain ⟨hreg, hdeg, hcl_in, hdup⟩ := regular_of_Kfree_no_local G (by omega) hOre heq.1 hKfree hloc
  -- Prove each connected component `C ∈ componentsOf G V` is an induced copy of `tmplF1`!
  have hcomp_F1 : ∀ C : Finset (Fin N), C ⊆ V → C.Nonempty →
      (∀ x ∈ C, ∀ y ∈ V, G.Adj x y → y ∈ C) →
      (∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y) →
      IsInducedCopy G tmplF1 C := by
    intro C hCV hCne hCclosed hCconn
    -- Middle-pair structure inside `C`: `IsMidTriple L P R` means `L, P, R` are pairwise disjoint 2-sets in `C`
    -- with `L ∪ P` and `P ∪ R` both 4-cliques!
    let IsMidTriple (L P R : Finset (Fin N)) : Prop :=
      L ⊆ C ∧ P ⊆ C ∧ R ⊆ C ∧ L.card = 2 ∧ P.card = 2 ∧ R.card = 2 ∧
      Disjoint L P ∧ Disjoint P R ∧ Disjoint L R ∧
      IsCliqueIn G (L ∪ P) ∧ IsCliqueIn G (P ∪ R)
    -- Step 1: Properties of any middle triple `(L, P, R)`:
    -- (a) For `b ∈ P`, `nbrsIn G V b = (P.erase b) ∪ L ∪ R`,
    -- (b) No edges between `L` and `R` (by `overlap_outside_bounds` on `P ∪ R`!),
    -- (c) Closed neighborhood of every `b ∈ P` is `P ∪ L ∪ R`, and `twinClass b = P`!
    have hmid_props : ∀ L P R, IsMidTriple L P R →
        (∀ b ∈ P, nbrsIn G V b = (P.erase b) ∪ L ∪ R) ∧
        (∀ a ∈ L, ∀ c ∈ R, ¬ G.Adj a c) ∧
        (∀ b ∈ P, insert b (nbrsIn G V b) = P ∪ L ∪ R) := by
      intro L P R ⟨hLC, hPC, hRC, hLc, hPc, hRc, hLP, hPR, hLR, hLPcl, hPRcl⟩
      have hnbr : ∀ b ∈ P, nbrsIn G V b = (P.erase b) ∪ L ∪ R := fun b hb => by
        have hsub : (P.erase b) ∪ L ∪ R ⊆ nbrsIn G V b := fun x hx => by
          rcases Finset.mem_union.mp hx with hx1 | hxR
          · rcases Finset.mem_union.mp hx1 with hxe | hxL
            · exact (mem_nbrsIn G).mpr ⟨hCV (hPC (Finset.mem_of_mem_erase hxe)),
                hLPcl b (Finset.mem_union_right _ hb) x (Finset.mem_union_right _ (Finset.mem_of_mem_erase hxe)) (Finset.mem_erase.mp hxe).1.symm⟩
            · exact (mem_nbrsIn G).mpr ⟨hCV (hLC hxL),
                hLPcl b (Finset.mem_union_right _ hb) x (Finset.mem_union_left _ hxL) (fun h => Finset.disjoint_left.mp hLP (h ▸ hxL) hb)⟩
          · exact (mem_nbrsIn G).mpr ⟨hCV (hRC hxR),
              hPRcl b (Finset.mem_union_left _ hb) x (Finset.mem_union_right _ hxR) (fun h => Finset.disjoint_left.mp hPR hb (h ▸ hxR))⟩
        have hdisj1 : Disjoint (P.erase b) L := Disjoint.mono_left (Finset.erase_subset _ _) hLP.symm
        have hdisj2 : Disjoint ((P.erase b) ∪ L) R := Finset.disjoint_union_left.mpr ⟨Disjoint.mono_left (Finset.erase_subset _ _) hPR, hLR⟩
        have hcard5 : ((P.erase b) ∪ L ∪ R).card = 5 := by
          rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, Finset.card_erase_of_mem hb]; omega
        have hdegb := hreg b (hCV (hPC hb)); unfold degIn at hdegb
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hnoLR : ∀ a ∈ L, ∀ c ∈ R, ¬ G.Adj a c := fun a ha c hc hac => by
        have hPRV : P ∪ R ⊆ V := Finset.union_subset (Finset.Subset.trans hPC hCV) (Finset.Subset.trans hRC hCV)
        have hPRc : (P ∪ R).card = 4 := by rw [Finset.card_union_of_disjoint hPR]; omega
        have haN : a ∉ P ∪ R := fun hm => by
          rcases Finset.mem_union.mp hm with h | h
          · exact Finset.disjoint_left.mp hLP ha h
          · exact Finset.disjoint_left.mp hLR ha h
        have hle2 := (overlap_outside_bounds G (by omega) hOre heq.1 hKfree hloc hPRV hPRc hPRcl (hCV (hLC ha)) haN).2
        have hsub3 : insert c P ⊆ nbrsIn G V a ∩ (P ∪ R) := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxP
          · exact Finset.mem_inter.mpr ⟨(mem_nbrsIn G).mpr ⟨hCV (hRC hc), hac⟩, Finset.mem_union_right _ hc⟩
          · exact Finset.mem_inter.mpr ⟨(mem_nbrsIn G).mpr ⟨hCV (hPC hxP),
              hLPcl a (Finset.mem_union_left _ ha) x (Finset.mem_union_right _ hxP) (fun h => Finset.disjoint_left.mp hLP ha (h ▸ hxP))⟩,
              Finset.mem_union_left _ hxP⟩
        have hcNP : c ∉ P := fun h => Finset.disjoint_left.mp hPR h hc
        have hge3 := Finset.card_le_card hsub3
        rw [Finset.card_insert_of_notMem hcNP] at hge3; omega
      have hclosed : ∀ b ∈ P, insert b (nbrsIn G V b) = P ∪ L ∪ R := fun b hb => by
        rw [hnbr b hb]; ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (rfl | ((⟨_, h⟩ | h) | h))
          · exact Or.inl (Or.inl hb)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · rintro ((h | h) | h)
          · by_cases hxb : x = b; exact Or.inl hxb; exact Or.inr (Or.inl (Or.inl ⟨hxb, h⟩))
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr h)
      exact ⟨hnbr, hnoLR, hclosed⟩
    -- Step 2: Propagation! If `IsMidTriple L P R`, then `∃ R', IsMidTriple P R R'` (and symmetrically `∃ L', IsMidTriple L' L P`)!
    have hprop_right : ∀ L P R, IsMidTriple L P R → ∃ R', IsMidTriple P R R' := by
      intro L P R htri
      obtain ⟨hnbr, _, _⟩ := hmid_props L P R htri
      obtain ⟨_, hPC, hRC, _, hPc, hRc, _, hPR, _, hLPcl, hPRcl⟩ := htri
      obtain ⟨b, hbP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      obtain ⟨d1, d2, hd12, hd1N, hd2N, hfd12, _, _⟩ := hdup b (hCV (hPC hbP))
      -- `d1, d2` have the SAME color `f d1 = f d2`, so `¬ G.Adj d1 d2`; since `L ∪ P` and `P ∪ R` are cliques,
      -- one of `{d1, d2}` lies in `L` and the other lies in `R`!
      have hna_d12 : ¬ G.Adj d1 d2 := fun hadj => heq.1 d1 ((mem_nbrsIn G).mp hd1N).1 d2 ((mem_nbrsIn G).mp hd2N).1 hadj hfd12
      have hd1_in : d1 ∈ (P.erase b) ∪ L ∪ R := hnbr b hbP ▸ hd1N
      have hd2_in : d2 ∈ (P.erase b) ∪ L ∪ R := hnbr b hbP ▸ hd2N
      have hex_cR : ∃ c ∈ R, ∀ x ∈ P, ¬ PointsTo G V f x c := by
        -- Show `{d1, d2}` intersects `R` at some `c` (and `L` at some `a` with `f a = f c`), so BOTH vertices of `P` see `a, c` of color `f c`!
        have hnot_LP : ¬ (d1 ∈ (P.erase b) ∪ L ∧ d2 ∈ (P.erase b) ∪ L) := fun ⟨h1, h2⟩ =>
          hna_d12 (hLPcl d1 (by rcases Finset.mem_union.mp h1 with h | h; exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h); exact Finset.mem_union_left _ h)
            d2 (by rcases Finset.mem_union.mp h2 with h | h; exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h); exact Finset.mem_union_left _ h) hd12)
        have hnot_PR : ¬ (d1 ∈ (P.erase b) ∪ R ∧ d2 ∈ (P.erase b) ∪ R) := fun ⟨h1, h2⟩ =>
          hna_d12 (hPRcl d1 (by rcases Finset.mem_union.mp h1 with h | h; exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h); exact Finset.mem_union_right _ h)
            d2 (by rcases Finset.mem_union.mp h2 with h | h; exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h); exact Finset.mem_union_right _ h) hd12)
        have hpair_LR : (d1 ∈ L ∧ d2 ∈ R) ∨ (d1 ∈ R ∧ d2 ∈ L) := by
          rcases Finset.mem_union.mp hd1_in with h1 | h1R <;> rcases Finset.mem_union.mp hd2_in with h2 | h2R
          · exact absurd ⟨h1, h2⟩ hnot_LP
          · rcases Finset.mem_union.mp h1 with h1P | h1L
            · exact absurd ⟨Finset.mem_union_left _ h1P, Finset.mem_union_right _ h2R⟩ hnot_PR
            · exact Or.inl ⟨h1L, h2R⟩
          · rcases Finset.mem_union.mp h2 with h2P | h2L
            · exact absurd ⟨Finset.mem_union_right _ h1R, Finset.mem_union_left _ h2P⟩ hnot_PR
            · exact Or.inr ⟨h1R, h2L⟩
          · exact absurd ⟨Finset.mem_union_right _ h1R, Finset.mem_union_right _ h2R⟩ hnot_PR
        rcases hpair_LR with ⟨hd1L, hd2R⟩ | ⟨hd1R, hd2L⟩
        · refine ⟨d2, hd2R, fun x hxP hpt => hd12 ?_⟩
          have hd1x : d1 ∈ nbrsIn G V x := hnbr x hxP ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hd1L)
          exact hpt.2.2.2 d1 hd1x hfd12
        · refine ⟨d1, hd1R, fun x hxP hpt => hd12.symm ?_⟩
          have hd2x : d2 ∈ nbrsIn G V x := hnbr x hxP ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hd2L)
          exact hpt.2.2.2 d2 hd2x hfd12.symm
      obtain ⟨c, hcR, hc_noP⟩ := hex_cR
      -- `inNbrsDf G V f c` (card `3`) is disjoint from `P` (card `2`, `P ⊆ nbrsIn G V c`), while `deg(c) = 5`!
      -- Therefore `inNbrsDf G V f c = nbrsIn G V c \ P`, so `R' := (nbrsIn G V c \ P) \ R` has card `2` and `R ∪ R' = insert c (inNbrsDf G V f c)` is a 4-clique!
      have hPsubNc : P ⊆ nbrsIn G V c := fun x hxP =>
        (mem_nbrsIn G).mpr ⟨hCV (hPC hxP), hPRcl c (Finset.mem_union_right _ hcR) x (Finset.mem_union_left _ hxP)
          (fun h => Finset.disjoint_left.mp hPR hxP (h ▸ hcR))⟩
      have hin_sub : inNbrsDf G V f c ⊆ nbrsIn G V c \ P := fun x hx =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1, fun hxP => hc_noP x hxP (Finset.mem_filter.mp hx).2⟩
      have hin_eq : inNbrsDf G V f c = nbrsIn G V c \ P := Finset.eq_of_subset_of_card_le hin_sub (by
        rw [Finset.card_sdiff_of_subset hPsubNc, (hdeg c (hCV (hRC hcR))).2]
        have := hreg c (hCV (hRC hcR)); unfold degIn at this; omega)
      set R' := (nbrsIn G V c \ P) \ R
      have hRer_sub : R.erase c ⊆ nbrsIn G V c \ P := fun x hx =>
        Finset.mem_sdiff.mpr ⟨(mem_nbrsIn G).mpr ⟨hCV (hRC (Finset.mem_of_mem_erase hx)),
          hPRcl c (Finset.mem_union_right _ hcR) x (Finset.mem_union_right _ (Finset.mem_of_mem_erase hx)) (Finset.mem_erase.mp hx).1.symm⟩,
          fun hxP => Finset.disjoint_left.mp hPR hxP (Finset.mem_of_mem_erase hx)⟩
      have hR'eq_er : R' = (nbrsIn G V c \ P) \ (R.erase c) := by
        ext x; simp only [R', Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨hx, hxNR⟩; exact ⟨hx, fun ⟨_, h⟩ => hxNR h⟩
        · rintro ⟨hx, hne⟩; refine ⟨hx, fun hxR => hne ⟨fun hxc => ?_, hxR⟩⟩
          exact G.loopless.irrefl c (hxc ▸ ((mem_nbrsIn G).mp hx.1).2)
      have hR'c : R'.card = 2 := by
        rw [hR'eq_er, Finset.card_sdiff_of_subset hRer_sub, Finset.card_sdiff_of_subset hPsubNc, Finset.card_erase_of_mem hcR]
        have := hreg c (hCV (hRC hcR)); unfold degIn at this; omega
      have hRR'_eq : R ∪ R' = insert c (inNbrsDf G V f c) := by
        rw [hin_eq]; ext x; simp only [R', Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro (hxR | ⟨hx, _⟩)
          · by_cases hxc : x = c; exact Or.inl hxc; exact Or.inr (Finset.mem_sdiff.mp (hRer_sub (Finset.mem_erase.mpr ⟨hxc, hxR⟩)))
          · exact Or.inr hx
        · rintro (rfl | hx)
          · exact Or.inl hcR
          · by_cases hxR : x ∈ R; exact Or.inl hxR; exact Or.inr ⟨hx, hxR⟩
      refine ⟨R', hPC, hRC, fun x hx => hCclosed c (hRC hcR) x ((mem_nbrsIn G).mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1).1
        ((mem_nbrsIn G).mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1).2,
        hPc, hRc, hR'c, hPR, Finset.disjoint_sdiff,
        Finset.disjoint_right.mpr (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2),
        hPRcl, hRR'_eq ▸ (hcl_in c (hCV (hRC hcR))).1⟩
    -- Step 3: Twin-class characterization & uniqueness of `nextPair`!
    let twinClass (x : Fin N) : Finset (Fin N) :=
      C.filter (fun y => insert y (nbrsIn G V y) = insert x (nbrsIn G V x))
    have htwin_eq : ∀ L P R, IsMidTriple L P R → ∀ b ∈ P, twinClass b = P := by
      intro L P R htri b hbP
      obtain ⟨_, hnoLR, hclosed⟩ := hmid_props L P R htri
      obtain ⟨hLC, hPC, hRC, hLc, hPc, hRc, hLP, hPR, hLR, _, _⟩ := htri
      ext y; simp only [twinClass, Finset.mem_filter]; constructor
      · rintro ⟨_, hycl⟩
        have hyin : y ∈ P ∪ L ∪ R := by
          rw [← hclosed b hbP, ← hycl]; exact Finset.mem_insert_self y _
        rcases Finset.mem_union.mp hyin with hyPL | hyR
        · rcases Finset.mem_union.mp hyPL with hyP | hyL
          · exact hyP
          · exfalso
            obtain ⟨c, hcR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
            have hc_in : c ∈ insert y (nbrsIn G V y) := by rw [hycl, hclosed b hbP]; exact Finset.mem_union_right _ hcR
            rcases Finset.mem_insert.mp hc_in with rfl | hcN
            · exact Finset.disjoint_left.mp hLR hyL hcR
            · exact hnoLR y hyL c hcR ((mem_nbrsIn G).mp hcN).2
        · exfalso
          obtain ⟨a, haL⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
          have ha_in : a ∈ insert y (nbrsIn G V y) := by rw [hycl, hclosed b hbP]; exact Finset.mem_union_left _ (Finset.mem_union_right _ haL)
          rcases Finset.mem_insert.mp ha_in with rfl | haN
          · exact Finset.disjoint_left.mp hLR haL hyR
          · exact hnoLR a haL y hyR ((mem_nbrsIn G).mp haN).2.symm
      · intro hyP; exact ⟨hPC hyP, (hclosed y hyP).trans (hclosed b hbP).symm⟩
    -- Define deterministic `nextPair prev cur`: for `b ∈ cur`, `(nbrsIn G V b \ cur) \ prev`!
    let nextPair (prev cur : Finset (Fin N)) : Finset (Fin N) :=
      match cur.sort (· ≤ ·) with
      | [] => ∅
      | b :: _ => (nbrsIn G V b \ cur) \ prev
    have hnext_eq : ∀ L P R, IsMidTriple L P R → nextPair L P = R ∧ nextPair R P = L := by
      intro L P R htri
      obtain ⟨hnbr, _, _⟩ := hmid_props L P R htri
      obtain ⟨_, _, _, _, hPc, _, hLP, hPR, hLR, _, _⟩ := htri
      cases hs : P.sort (· ≤ ·) with
      | nil => have := Finset.length_sort (s := P) (r := (· ≤ ·)); rw [hs] at this; simp at this; omega
      | cons b tl =>
        have hbP : b ∈ P := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ List.mem_cons_self)
        have hnb := hnbr b hbP
        have hdiffP : nbrsIn G V b \ P = L ∪ R := by
          rw [hnb]; ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro ⟨((⟨_, hP⟩ | hL) | hR), hNP⟩
            · exact absurd hP hNP
            · exact Or.inl hL
            · exact Or.inr hR
          · rintro (hL | hR)
            · exact ⟨Or.inl (Or.inr hL), fun hP => Finset.disjoint_left.mp hLP hL hP⟩
            · exact ⟨Or.inr hR, fun hP => Finset.disjoint_left.mp hPR hP hR⟩
        constructor
        · simp only [nextPair, hs, hdiffP]
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hNL⟩ => h.resolve_left hNL, fun hR => ⟨Or.inr hR, fun hL => Finset.disjoint_left.mp hLR hL hR⟩⟩
        · simp only [nextPair, hs, hdiffP]
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hNR⟩ => h.resolve_right hNR, fun hL => ⟨Or.inl hL, fun hR => Finset.disjoint_left.mp hLR hL hR⟩⟩
    -- Step 4: Find an initial middle triple `(A, B, C0)` in `C` via `overlap_exists_intersecting`!
    have hex_init : ∃ A B C0, IsMidTriple A B C0 := by
      obtain ⟨u, huC, v, hvC, hne, hinter⟩ := overlap_exists_intersecting G (by omega) hOre heq hKfree hnone1 hCV hCne hCclosed
      set Q1 := cliqueOf G V f u; set Q2 := cliqueOf G V f v
      have hQ1subC : Q1 ⊆ C := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact huC
        · exact hCclosed u huC x ((mem_nbrsIn G).mp (Finset.mem_filter.mp hx').1).1 ((mem_nbrsIn G).mp (Finset.mem_filter.mp hx').1).2
      have hQ2subC : Q2 ⊆ C := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hvC
        · exact hCclosed v hvC x ((mem_nbrsIn G).mp (Finset.mem_filter.mp hx').1).1 ((mem_nbrsIn G).mp (Finset.mem_filter.mp hx').1).2
      have hbnd := overlap_intersecting_bounds G (by omega) hOre heq.1 hKfree hloc
        (Finset.Subset.trans hQ1subC hCV) (hcl_in u (hCV huC)).2 (hcl_in u (hCV huC)).1
        (Finset.Subset.trans hQ2subC hCV) (hcl_in v (hCV hvC)).2 (hcl_in v (hCV hvC)).1 hne hinter
      have hBc : (Q1 ∩ Q2).card = 2 := by omega
      set B := Q1 ∩ Q2; set A := Q1 \ B; set C0 := Q2 \ B
      have hQ1c : Q1.card = 4 := (hcl_in u (hCV huC)).2
      have hQ2c : Q2.card = 4 := (hcl_in v (hCV hvC)).2
      have hB1 : B ⊆ Q1 := Finset.inter_subset_left
      have hB2 : B ⊆ Q2 := Finset.inter_subset_right
      have hBcard : B.card = 2 := hBc
      have hAc : A.card = 2 := by
        unfold A
        rw [Finset.card_sdiff_of_subset hB1, hQ1c, hBcard]
      have hC0c : C0.card = 2 := by
        unfold C0
        rw [Finset.card_sdiff_of_subset hB2, hQ2c, hBcard]
      have hAB : A ∪ B = Q1 := Finset.sdiff_union_of_subset Finset.inter_subset_left
      have hBC : B ∪ C0 = Q2 := by rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset Finset.inter_subset_right
      refine ⟨A, B, C0, Finset.Subset.trans Finset.sdiff_subset hQ1subC, Finset.Subset.trans Finset.inter_subset_left hQ1subC,
        Finset.Subset.trans Finset.sdiff_subset hQ2subC, hAc, hBc, hC0c, Finset.sdiff_disjoint, Finset.disjoint_sdiff,
        Finset.disjoint_left.mpr (fun x hxA hxC0 => (Finset.mem_sdiff.mp hxA).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxA).1, (Finset.mem_sdiff.mp hxC0).1⟩)),
        hAB ▸ (hcl_in u (hCV huC)).1, hBC ▸ (hcl_in v (hCV hvC)).1⟩
    obtain ⟨P0, P1, P2, hinit⟩ := hex_init
    -- Build the infinite sequence `seq : ℕ → Finset (Fin N)` starting `(P0, P1)`!
    let step (p : Finset (Fin N) × Finset (Fin N)) := (p.2, nextPair p.1 p.2)
    let seq (t : ℕ) := (step^[t] (P0, P1)).1
    have hpair (t : ℕ) : step^[t] (P0, P1) = (seq t, seq (t + 1)) := by
      unfold seq
      rewrite [Function.iterate_succ_apply']
      rfl
    have hseq_step (j : ℕ) : seq (j + 2) = nextPair (seq j) (seq (j + 1)) := by
      change (step^[j + 2] (P0, P1)).1 = _
      rewrite [Function.iterate_succ_apply', Function.iterate_succ_apply', hpair j]
      rfl
    have hseq_tri : ∀ t : ℕ, IsMidTriple (seq t) (seq (t + 1)) (seq (t + 2)) := by
      intro t; induction t with
      | zero =>
        change IsMidTriple P0 P1 (nextPair P0 P1)
        rw [(hnext_eq P0 P1 P2 hinit).1]; exact hinit
      | succ t ih =>
        obtain ⟨R', hR'⟩ := hprop_right (seq t) (seq (t + 1)) (seq (t + 2)) ih
        have hstep : seq (t + 3) = R' := (hseq_step (t + 1)).trans (hnext_eq (seq (t + 1)) (seq (t + 2)) R' hR').1
        change IsMidTriple (seq (t + 1)) (seq (t + 2)) (seq (t + 3))
        rw [hstep]; exact hR'
    have hseq_prev : ∀ t : ℕ, nextPair (seq (t + 2)) (seq (t + 1)) = seq t := fun t =>
      (hnext_eq (seq t) (seq (t + 1)) (seq (t + 2)) (hseq_tri t)).2
    have hshift : ∀ t d : ℕ, seq t = seq (t + d) ∧ seq (t + 1) = seq (t + d + 1) →
        seq 0 = seq d ∧ seq 1 = seq (d + 1) := by
      intro t d
      induction t with
      | zero => simp
      | succ t ih =>
        rintro ⟨ha, hb⟩
        have h1 : seq (t + 1) = seq (t + d + 1) := by
          rw [show t + d + 1 = t.succ + d by omega]
          exact ha
        have h2 : seq (t + 2) = seq (t + d + 2) := by
          rw [show t + d + 2 = t.succ + d + 1 by omega]
          exact hb
        apply ih
        refine ⟨?_, h1⟩
        rw [← hseq_prev t, ← hseq_prev (t + d), h2, h1]
    -- Since `(seq t, seq (t+1))` lies in the finite type `Finset (Fin N) × Finset (Fin N)` and stepping is injective,
    -- there exists a LEAST `m ≥ 1` with `seq m = P0 ∧ seq (m + 1) = P1`!
    have hex_per : ∃ m : ℕ, 1 ≤ m ∧ seq m = seq 0 ∧ seq (m + 1) = seq 1 := by
      let M := Fintype.card (Finset (Fin N) × Finset (Fin N))
      have hcoll : ∃ a b : ℕ, a < b ∧ seq a = seq b ∧ seq (a + 1) = seq (b + 1) := by
        by_contra hno; push Not at hno
        have hinjOn : Set.InjOn (fun t => (seq t, seq (t + 1))) (Finset.range (M + 1) : Set ℕ) := by
          intro a _ b _ heq
          simp only [Prod.mk.injEq] at heq
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact absurd heq.2 (hno a b hlt heq.1)
          · rfl
          · exact absurd heq.2.symm (hno b a hgt heq.1.symm)
        have hle := Finset.card_le_univ ((Finset.range (M + 1)).image (fun t => (seq t, seq (t + 1))))
        rw [Finset.card_image_of_injOn hinjOn, Finset.card_range] at hle
        change M + 1 ≤ M at hle
        omega
      obtain ⟨a, b, hab, h1, h2⟩ := hcoll
      have hfin := hshift a (b - a) (by rw [show a + (b - a) = b by omega]; exact ⟨h1, h2⟩)
      exact ⟨b - a, by omega, hfin.1.symm, hfin.2.symm⟩
    have hex_nat : ∃ k : ℕ, seq (k + 1) = seq 0 ∧ seq (k + 2) = seq 1 := by
      obtain ⟨m, hm1, h1, h2⟩ := hex_per; exact ⟨m - 1, by rwa [show m - 1 + 1 = m by omega], by rwa [show m - 1 + 2 = m + 1 by omega]⟩
    set m0 := Nat.find hex_nat
    set m := m0 + 1
    have hm_pos : 0 < m := Nat.succ_pos m0
    have hm_per0 : seq m = seq 0 := (Nat.find_spec hex_nat).1
    have hm_per1 : seq (m + 1) = seq 1 := (Nat.find_spec hex_nat).2
    have hm_min : ∀ d : ℕ, 1 ≤ d → d < m → ¬ (seq d = seq 0 ∧ seq (d + 1) = seq 1) := fun d hd1 hdm => by
      have hspec := Nat.find_min hex_nat (show d - 1 < m0 by omega)
      rwa [show d - 1 + 1 = d by omega, show d - 1 + 2 = d + 1 by omega] at hspec
    have hseq_mod : ∀ t : ℕ, seq (t + m) = seq t := by
      have hp : ∀ j : ℕ, seq (j + m) = seq j ∧ seq (j + 1 + m) = seq (j + 1) := by
        intro j
        induction j with
        | zero =>
          change seq (0 + m) = seq 0 ∧ seq (1 + m) = seq 1
          rw [Nat.zero_add, Nat.add_comm 1 m]
          exact ⟨hm_per0, hm_per1⟩
        | succ j ih =>
          refine ⟨ih.2, ?_⟩
          change seq (j + 2 + m) = seq (j + 2)
          rw [show j + 2 + m = j + m + 2 by omega, hseq_step, hseq_step j,
            show j + m + 1 = j + 1 + m by omega, ih.1, ih.2]
      exact fun t => (hp t).1
    have hseq_mod_eq : ∀ t : ℕ, seq (t % m) = seq t := by
      intro t; induction t using Nat.strong_induction_on with
      | h t iht =>
        by_cases hlt : t < m
        · rw [Nat.mod_eq_of_lt hlt]
        · rw [Nat.mod_eq_sub_mod (by omega), iht (t - m) (Nat.sub_lt (by omega) hm_pos), ← hseq_mod (t - m), show t - m + m = t by omega]
    -- Prove `seq 0, ..., seq (m - 1)` are PAIRWISE DISJOINT!
    have hseq_mid : ∀ t : ℕ, IsMidTriple (seq ((t + m - 1) % m)) (seq (t % m)) (seq ((t + 1) % m)) := fun t => by
      have h1 := hseq_tri ((t + m - 1) % m)
      have hm1 : ((t + m - 1) % m + 1) % m = t % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t + m - 1 + 1 = t + m by omega, Nat.add_mod_right]
      have hm2 : ((t + m - 1) % m + 2) % m = (t + 1) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t + m - 1 + 2 = (t + 1) + m by omega, Nat.add_mod_right]
      rw [← hseq_mod_eq ((t + m - 1) % m + 1), hm1, ← hseq_mod_eq ((t + m - 1) % m + 2), hm2] at h1
      exact h1
    have hseq_distinct : ∀ i j : ℕ, i < j → j < m → seq i ≠ seq j := by
      intro i j hij hjm heq
      -- The two neighboring pairs of a repeated pair determine the direction of traversal.
      have hti := hseq_mid i
      rw [Nat.mod_eq_of_lt (by omega : i < m)] at hti
      have htj := hseq_tri (j - 1)
      rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at htj
      -- Look at `seq (j - 1)`: since `seq (j - 1) ∪ seq j` is a clique, every `x ∈ seq (j - 1)` lies in `seq ((i+m-1)%m) ∪ seq ((i+1)%m)`,
      -- and since `seq (j - 1)` is a 2-clique with NO edge between `seq ((i+m-1)%m)` and `seq ((i+1)%m)`, `seq (j - 1)` is one of those two!
      obtain ⟨hnbr_i, hno_i, _⟩ := hmid_props _ _ _ hti
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by have := hti.2.2.2.2.1; omega : 0 < (seq i).card)
      have hsub_jm1 : seq (j - 1) ⊆ seq ((i + m - 1) % m) ∪ seq ((i + 1) % m) := fun x hx => by
        have hxb : G.Adj b x := htj.2.2.2.2.2.2.2.2.2.1 b (Finset.mem_union_right _ (heq ▸ hb)) x (Finset.mem_union_left _ hx)
          (fun h => Finset.disjoint_left.mp htj.2.2.2.2.2.2.1 hx (h ▸ heq ▸ hb))
        have hxN : x ∈ nbrsIn G V b := (mem_nbrsIn G).mpr ⟨hCV (htj.1 hx), hxb⟩
        rw [hnbr_i b hb] at hxN
        rcases Finset.mem_union.mp hxN with h1 | hR
        · rcases Finset.mem_union.mp h1 with hP | hL
          · exact absurd (Finset.mem_of_mem_erase hP) (fun h => Finset.disjoint_left.mp htj.2.2.2.2.2.2.1 hx (heq ▸ h))
          · exact Finset.mem_union_left _ hL
        · exact Finset.mem_union_right _ hR
      have hor_jm1 : seq (j - 1) = seq ((i + m - 1) % m) ∨ seq (j - 1) = seq ((i + 1) % m) := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := htj.2.2.2.1; omega : 0 < (seq (j - 1)).card)
        rcases Finset.mem_union.mp (hsub_jm1 hx) with hxL | hxR
        · left; refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [htj.2.2.2.1, hti.2.2.2.1])
          rcases Finset.mem_union.mp (hsub_jm1 hy) with hyL | hyR
          · exact hyL
          · exfalso; have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hti.2.2.2.2.2.2.2.2.1 hxL (h ▸ hyR)
            exact hno_i x hxL y hyR (htj.2.2.2.2.2.2.2.2.2.1 x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) hxy)
        · right; refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [htj.2.2.2.1, hti.2.2.2.2.2.1])
          rcases Finset.mem_union.mp (hsub_jm1 hy) with hyL | hyR
          · exfalso; have hxy : y ≠ x := fun h => Finset.disjoint_left.mp hti.2.2.2.2.2.2.2.2.1 hyL (h ▸ hxR)
            exact hno_i y hyL x hxR (htj.2.2.2.2.2.2.2.2.2.1 y (Finset.mem_union_left _ hy) x (Finset.mem_union_left _ hx) hxy)
          · exact hyR
      rcases hor_jm1 with hfwd | hrev
      · -- Forward match: `seq (j + 1) = nextPair (seq (j - 1)) (seq j) = nextPair (seq ((i+m-1)%m)) (seq i) = seq ((i+1)%m) = seq (i+1)`!
        have hj1_eq : seq (j + 1) = seq (i + 1) := by
          have h1 := (hnext_eq _ _ _ htj).1
          have h2 := (hnext_eq _ _ _ hti).1
          rw [hfwd, ← heq] at h1
          rw [← h1, h2, hseq_mod_eq]
        -- Shift back by `i`: `seq (j - i) = seq 0 ∧ seq (j - i + 1) = seq 1`, contradicting `hm_min`!
        have h0 := hshift i (j - i) (by rw [show i + (j - i) = j by omega]; exact ⟨heq, hj1_eq.symm⟩)
        exact hm_min (j - i) (by omega) (by omega) ⟨h0.1.symm, h0.2.symm⟩
      · -- Reverse match: `seq (j - 1) = seq (i + 1)` and `seq j = seq i` ⇒ by induction `seq (j - d) = seq (i + d)`!
        rw [hseq_mod_eq] at hrev
        have hpal : ∀ d : ℕ, d ≤ j - i → seq (j - d) = seq (i + d) := by
          intro d; induction d using Nat.strong_induction_on with
          | h d ihd =>
            intro hd
            rcases (by omega : d = 0 ∨ d = 1 ∨ 2 ≤ d) with rfl | rfl | hd2
            · simpa using heq.symm
            · exact hrev
            · have h1 := ihd (d - 2) (by omega) (by omega)
              have h2 := ihd (d - 1) (by omega) (by omega)
              have hl : seq (j - d) = nextPair (seq (j - (d - 2))) (seq (j - (d - 1))) := by
                have := hseq_prev (j - d)
                rw [show j - d + 2 = j - (d - 2) by omega, show j - d + 1 = j - (d - 1) by omega] at this
                exact this.symm
              have hr : seq (i + d) = nextPair (seq (i + (d - 2))) (seq (i + (d - 1))) := by
                rw [show i + d = (i + (d - 2)) + 2 by omega, hseq_step,
                    show i + (d - 1) = (i + (d - 2)) + 1 by omega]
              rw [hl, hr, h1, h2]
        by_cases hev : (j - i) % 2 = 0
        · set d := (j - i) / 2
          have h1 := hpal (d - 1) (by omega)
          -- `j - (d - 1) = i + d + 1`, `j - (d + 1) = i + d - 1`, so `seq (i + d + 1) = seq (i + d - 1)`, contradicting `Disjoint L R`!
          have heq2 : seq (i + d - 1) = seq (i + d + 1) := by
            have ha : j - (d - 1) = i + d + 1 := by omega
            have hb : i + (d - 1) = i + d - 1 := by omega
            rw [ha, hb] at h1; exact h1.symm
          have htr := hseq_tri (i + d - 1)
          rw [show i + d - 1 + 2 = i + d + 1 by omega] at htr
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := htr.2.2.2.1; omega : 0 < (seq (i + d - 1)).card)
          exact Finset.disjoint_left.mp htr.2.2.2.2.2.2.2.2.1 hx (heq2 ▸ hx)
        · set d := (j - i) / 2
          have h1 := hpal d (by omega)
          have ha : j - d = i + d + 1 := by omega
          rw [ha] at h1
          have htr := hseq_tri (i + d)
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := htr.2.2.2.1; omega : 0 < (seq (i + d)).card)
          exact Finset.disjoint_left.mp htr.2.2.2.2.2.2.1 hx (h1 ▸ hx)
    have hseq_disj : ∀ i j : ℕ, i < m → j < m → i ≠ j → Disjoint (seq i) (seq j) := by
      intro i j hi hj hij
      refine Finset.disjoint_left.mpr (fun x hxi hxj => ?_)
      have hti := hseq_mid i; rw [Nat.mod_eq_of_lt hi] at hti
      have htj := hseq_mid j; rw [Nat.mod_eq_of_lt hj] at htj
      have heq := (htwin_eq _ _ _ hti x hxi).symm.trans (htwin_eq _ _ _ htj x hxj)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hseq_distinct i j hlt hj heq
      · exact hseq_distinct j i hgt hi heq.symm
    -- Step 5: `⋃_{i < m} seq i = C`!
    let U : Finset (Fin N) := (Finset.range m).biUnion seq
    have hUC : U = C := by
      have hsub : U ⊆ C := fun x hx => by
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        have hti := hseq_mid i; rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)] at hti
        exact hti.2.1 hxi
      have hUcl : ∀ x ∈ U, ∀ y ∈ C, G.Adj x y → y ∈ U := fun x hx y hy hxy => by
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        have him := Finset.mem_range.mp hi
        have hti := hseq_mid i; rw [Nat.mod_eq_of_lt him] at hti
        obtain ⟨hnbr, _, _⟩ := hmid_props _ _ _ hti
        have hyN : y ∈ nbrsIn G V x := (mem_nbrsIn G).mpr ⟨hCV hy, hxy⟩
        rw [hnbr x hxi] at hyN
        rcases Finset.mem_union.mp hyN with h1 | hR
        · rcases Finset.mem_union.mp h1 with hP | hL
          · exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_of_mem_erase hP⟩
          · exact Finset.mem_biUnion.mpr ⟨(i + m - 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hL⟩
        · exact Finset.mem_biUnion.mpr ⟨(i + 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hR⟩
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [(hseq_tri 0).2.2.2.1]; omega : 0 < (seq 0).card)
      have hx0U : x0 ∈ U := Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), hx0⟩
      refine Finset.eq_of_subset_of_card_le hsub (Finset.card_le_card (fun y hyC => ?_))
      have hreach : ∀ x y, ReachIn G C x y → x ∈ U → y ∈ U := by
        intro x y hr
        induction hr with
        | refl _ => exact fun hx => hx
        | step _ hb hba ih => exact fun hx => hUcl _ (ih hx) _ hb hba
      exact hreach x0 y (hCconn x0 (hsub hx0U) y hyC) hx0U
    -- Exact adjacency formula on `C` between `x ∈ seq i` and `y ∈ seq j` (`i, j < m`)!
    have hm_ge3 : 3 ≤ m := by
      have ht := hseq_tri 0
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [ht.2.2.2.1]; omega : 0 < (seq 0).card)
      by_contra hlt
      rcases (by omega : m = 1 ∨ m = 2) with h | h
      · have he : seq 1 = seq 0 := h ▸ hm_per0
        exact Finset.disjoint_left.mp ht.2.2.2.2.2.2.1 hx (he.symm ▸ hx)
      · have he : seq 2 = seq 0 := h ▸ hm_per0
        exact Finset.disjoint_left.mp ht.2.2.2.2.2.2.2.2.1 hx (he.symm ▸ hx)
    have hm_ne3 : m ≠ 3 := by
      intro hm3
      have ht := hseq_tri 0
      have ht' := hseq_tri 1
      have he : seq (1 + 2) = seq 0 := by rw [show 1 + 2 = m by omega, hm_per0]
      rw [he] at ht'
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [ht.2.2.2.1]; omega : 0 < (seq 0).card)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [ht.2.2.2.2.2.1]; omega : 0 < (seq (0 + 2)).card)
      exact (hmid_props _ _ _ ht).2.1 x hx z hz
        (ht'.2.2.2.2.2.2.2.2.2.2 x (Finset.mem_union_right _ hx) z
          (Finset.mem_union_left _ hz) (fun h => Finset.disjoint_left.mp ht.2.2.2.2.2.2.2.2.1 hx (h ▸ hz)))
    have hm_ge4 : 4 ≤ m := by omega
    have hadj_iff : ∀ i j : ℕ, i < m → j < m → ∀ x ∈ seq i, ∀ y ∈ seq j,
        G.Adj x y ↔ (i = j ∧ x ≠ y) ∨ (i + 1) % m = j ∨ (j + 1) % m = i := by
      intro i j hi hj x hx y hy
      have hti := hseq_mid i; rw [Nat.mod_eq_of_lt hi] at hti
      obtain ⟨hnbr, _, _⟩ := hmid_props _ _ _ hti
      constructor
      · intro hxy
        have hyN : y ∈ nbrsIn G V x := (mem_nbrsIn G).mpr ⟨hCV (hUC ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hy⟩), hxy⟩
        rw [hnbr x hx] at hyN
        rcases Finset.mem_union.mp hyN with h1 | hR
        · rcases Finset.mem_union.mp h1 with hP | hL
          · have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (hseq_disj i j hi hj hne) (Finset.mem_of_mem_erase hP) hy
            exact Or.inl ⟨hij, (Finset.mem_erase.mp hP).1.symm⟩
          · have hjeq : j = (i + m - 1) % m := by
              by_contra hne; exact Finset.disjoint_left.mp (hseq_disj _ j (Nat.mod_lt _ (by omega)) hj (Ne.symm hne)) hL hy
            right; right; rw [hjeq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + m - 1 + 1 = i + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have hjeq : j = (i + 1) % m := by
            by_contra hne; exact Finset.disjoint_left.mp (hseq_disj _ j (Nat.mod_lt _ (by omega)) hj (Ne.symm hne)) hR hy
          exact Or.inr (Or.inl hjeq.symm)
      · rintro (⟨rfl, hne⟩ | h1 | h2)
        · exact hti.2.2.2.2.2.2.2.2.2.1 x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) hne
        · subst h1
          exact hti.2.2.2.2.2.2.2.2.2.2 x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy)
            (fun h => Finset.disjoint_left.mp hti.2.2.2.2.2.2.2.1 hx (h ▸ hy))
        · have hjeq : j = (i + m - 1) % m := by
            have h1 : (j + 1) % m = i := h2
            rcases (by omega : j + 1 < m ∨ j + 1 = m) with hlt | heq
            · rw [Nat.mod_eq_of_lt hlt] at h1; rw [← h1, show j + 1 + m - 1 = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            · rw [heq, Nat.mod_self] at h1; rw [← h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          subst hjeq
          exact hti.2.2.2.2.2.2.2.2.2.1 x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ hy)
            (fun h => Finset.disjoint_left.mp hti.2.2.2.2.2.2.1 (h ▸ hy) hx)
    -- Step 6: Color structure `f (seq i) = {c ((i + m - 2) % m), c i}` and `5 ∣ m`!
    -- For each `i < m`, the duplicated color at `b ∈ seq ((i+1)%m)` is the UNIQUE color common to `seq i` and `seq ((i+2)%m)`!
    have hex_col : ∀ i : ℕ, ∃ col : Fin 5, ((seq (i % m)).image f ∩ (seq ((i + 2) % m)).image f) = {col} := by
      intro i
      have hti := hseq_mid (i + 1)
      have hm_l : ((i + 1) + m - 1) % m = i % m := by rw [show i + 1 + m - 1 = i + m by omega, Nat.add_mod_right]
      rw [hm_l] at hti
      obtain ⟨hnbr, _, _⟩ := hmid_props _ _ _ hti
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by have := hti.2.2.2.2.1; omega : 0 < (seq ((i + 1) % m)).card)
      obtain ⟨d1, d2, hd12, hd1N, hd2N, hfd12, hbdiff, _⟩ := hdup b (hCV (hti.2.1 hb))
      -- `d1, d2` lie one in `seq (i%m)` and one in `seq ((i+2)%m)`!
      have hna : ¬ G.Adj d1 d2 := fun h => heq.1 d1 ((mem_nbrsIn G).mp hd1N).1 d2 ((mem_nbrsIn G).mp hd2N).1 h hfd12
      have h1in : d1 ∈ (seq ((i + 1) % m)).erase b ∪ seq (i % m) ∪ seq ((i + 2) % m) := hnbr b hb ▸ hd1N
      have h2in : d2 ∈ (seq ((i + 1) % m)).erase b ∪ seq (i % m) ∪ seq ((i + 2) % m) := hnbr b hb ▸ hd2N
      have hcol_in : f d1 ∈ (seq (i % m)).image f ∩ (seq ((i + 2) % m)).image f := by
        have hnot1 : ¬ (d1 ∈ (seq ((i + 1) % m)).erase b ∪ seq (i % m) ∧ d2 ∈ (seq ((i + 1) % m)).erase b ∪ seq (i % m)) :=
          fun ⟨h1, h2⟩ => hna (hti.2.2.2.2.2.2.2.2.2.1 d1 (by rcases Finset.mem_union.mp h1 with h | h; exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h); exact Finset.mem_union_left _ h)
            d2 (by rcases Finset.mem_union.mp h2 with h | h; exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h); exact Finset.mem_union_left _ h) hd12)
        have hnot2 : ¬ (d1 ∈ (seq ((i + 1) % m)).erase b ∪ seq ((i + 2) % m) ∧ d2 ∈ (seq ((i + 1) % m)).erase b ∪ seq ((i + 2) % m)) :=
          fun ⟨h1, h2⟩ => hna (hti.2.2.2.2.2.2.2.2.2.2 d1 (by rcases Finset.mem_union.mp h1 with h | h; exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h); exact Finset.mem_union_right _ h)
            d2 (by rcases Finset.mem_union.mp h2 with h | h; exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h); exact Finset.mem_union_right _ h) hd12)
        rcases Finset.mem_union.mp h1in with h1 | h1R <;> rcases Finset.mem_union.mp h2in with h2 | h2R
        · exact absurd ⟨h1, h2⟩ hnot1
        · rcases Finset.mem_union.mp h1 with h1P | h1L
          · exact absurd ⟨Finset.mem_union_left _ h1P, Finset.mem_union_right _ h2R⟩ hnot2
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f h1L, Finset.mem_image.mpr ⟨d2, h2R, hfd12.symm⟩⟩
        · rcases Finset.mem_union.mp h2 with h2P | h2L
          · exact absurd ⟨Finset.mem_union_right _ h1R, Finset.mem_union_left _ h2P⟩ hnot2
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨d2, h2L, hfd12.symm⟩, Finset.mem_image_of_mem f h1R⟩
        · exact absurd ⟨Finset.mem_union_right _ h1R, Finset.mem_union_right _ h2R⟩ hnot2
      refine ⟨f d1, Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hcol_in)⟩
      intro col hcol
      apply Finset.mem_singleton.mpr
      obtain ⟨x, hxL, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hcol).1
      obtain ⟨y, hyR, hfy⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hcol).2
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hti.2.2.2.2.2.2.2.2.1 hxL (h ▸ hyR)
      have hxNb : x ∈ nbrsIn G V b := hnbr b hb ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hxL)
      have hyNb : y ∈ nbrsIn G V b := hnbr b hb ▸ Finset.mem_union_right _ hyR
      have hxNotO : x ∉ outNbrsDf G V f b := fun hxo => hxy ((Finset.mem_filter.mp hxo).2.2.2.2 y hyNb hfy).symm
      have hx_in : x ∈ ({d1, d2} : Finset (Fin N)) := hbdiff ▸ Finset.mem_sdiff.mpr ⟨hxNb, hxNotO⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
      rcases hx_in with rfl | rfl; rfl; exact hfd12.symm
    choose col hcol using hex_col
    have hcol_in_seq : ∀ t : ℕ, col t ∈ (seq (t % m)).image f ∧
        col t ∈ (seq ((t + 2) % m)).image f := by
      intro t
      apply Finset.mem_inter.mp
      rw [hcol t]
      exact Finset.mem_singleton_self _
    have hcol_mod : ∀ i : ℕ, col (i % m) = col i := fun i => by
      have h1 := hcol (i % m); have h2 := hcol i
      rw [Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1
      have := h1.symm.trans h2; simpa using this
    -- Prove `col i ≠ col ((i + m - 2) % m)` so `(seq (i % m)).image f = {col ((i + m - 2) % m), col i}`!
    have hpair_cols : ∀ i : ℕ, col ((i + m - 2) % m) ≠ col i ∧
        (seq (i % m)).image f = {col ((i + m - 2) % m), col i} := by
      intro i
      have hmem1 : col i ∈ (seq (i % m)).image f := (hcol_in_seq i).1
      have hmem2 : col ((i + m - 2) % m) ∈ (seq (i % m)).image f := by
        have h := (hcol_in_seq ((i + m - 2) % m)).2
        have hm2 : ((i + m - 2) % m + 2) % m = i % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + m - 2 + 2 = i + m by omega, Nat.add_mod_right]
        rwa [hm2] at h
      have hne : col ((i + m - 2) % m) ≠ col i := by
        intro heqc
        obtain ⟨u, hu, hfu⟩ := Finset.mem_image.mp hmem1
        have huV : u ∈ V := hCV ((hseq_mid i).2.1 hu)
        -- Under `heqc`, BOTH `seq ((i+m-1)%m)` AND `seq ((i+1)%m)` see `col i` twice, so NO vertex of either points to `u`!
        obtain ⟨v2, hv2, hfv2⟩ := Finset.mem_image.mp (hcol_in_seq i).2
        obtain ⟨v1, hv1, hfv1⟩ := Finset.mem_image.mp (hcol_in_seq ((i + m - 2) % m)).1
        have hno_in_R : ∀ w ∈ seq ((i + 1) % m), w ∉ inNbrsDf G V f u := fun w hw hwin => by
          have hp := (Finset.mem_filter.mp hwin).2
          have hti1 := hseq_mid (i + 1)
          have hml : (i + 1 + m - 1) % m = i % m := by rw [show i + 1 + m - 1 = i + m by omega, Nat.add_mod_right]
          rw [hml] at hti1
          have hwv2 : v2 ∈ nbrsIn G V w := (hmid_props _ _ _ hti1).1 w hw ▸ Finset.mem_union_right _ hv2
          have huv2 : v2 = u := hp.2.2.2 v2 hwv2 (hfv2.trans hfu.symm)
          exact Finset.disjoint_left.mp hti1.2.2.2.2.2.2.2.2.1 hu (huv2 ▸ hv2)
        have hno_in_L : ∀ w ∈ seq ((i + m - 1) % m), w ∉ inNbrsDf G V f u := fun w hw hwin => by
          have hp := (Finset.mem_filter.mp hwin).2
          have htiL := hseq_mid ((i + m - 1) % m)
          have hmL1 : (((i + m - 1) % m) + m - 1) % m = (i + m - 2) % m := by
            have : (i + m - 1) % m + m - 1 = (i + m - 1) % m + (m - 1) := by omega
            rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + m - 1 + (m - 1) = (i + m - 2) + m by omega, Nat.add_mod_right]
          have hmL2 : (((i + m - 1) % m) + 1) % m = i % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + m - 1 + 1 = i + m by omega, Nat.add_mod_right]
          rw [hmL1, hmL2, Nat.mod_mod] at htiL
          rw [Nat.mod_mod] at hv1
          have hwv1 : v1 ∈ nbrsIn G V w := (hmid_props _ _ _ htiL).1 w hw ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hv1)
          have huv1 : v1 = u := hp.2.2.2 v1 hwv1 (hfv1.trans (heqc.trans hfu.symm))
          exact Finset.disjoint_left.mp htiL.2.2.2.2.2.2.2.2.1 (huv1 ▸ hv1) hu
        -- Thus `inNbrsDf G V f u ⊆ (seq (i % m)).erase u` (card 1), contradicting `inDeg u = 3`!
        have hsub1 : inNbrsDf G V f u ⊆ (seq (i % m)).erase u := fun w hw => by
          have hwN : w ∈ nbrsIn G V u := (Finset.mem_filter.mp hw).1
          rw [(hmid_props _ _ _ (hseq_mid i)).1 u hu] at hwN
          rcases Finset.mem_union.mp hwN with h1 | hR
          · rcases Finset.mem_union.mp h1 with hP | hL
            · exact hP
            · exact absurd hw (hno_in_L w hL)
          · exact absurd hw (hno_in_R w hR)
        have hle1 := Finset.card_le_card hsub1
        rw [Finset.card_erase_of_mem hu, (hseq_mid i).2.2.2.2.1, (hdeg u huV).2] at hle1; omega
      have hcard2 : ((seq (i % m)).image f).card = 2 := by
        have hcl := (hseq_mid i).2.2.2.2.2.2.2.2.2.1
        have hinj : Set.InjOn f (seq (i % m) : Set (Fin N)) := fun a ha b hb hab => by
          by_contra hneab
          exact heq.1 a (hCV ((hseq_mid i).2.1 ha)) b (hCV ((hseq_mid i).2.1 hb))
            (hcl a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb) hneab) hab
        rw [Finset.card_image_of_injOn hinj]
        exact (hseq_mid i).2.2.2.2.1
      refine ⟨hne, (Finset.eq_of_subset_of_card_le (Finset.insert_subset hmem2 (Finset.singleton_subset_iff.mpr hmem1))
        (by rw [Finset.card_pair hne, hcard2])).symm⟩
    -- Prove `col i, col (i+1), col (i+2), col (i+3), col (i+4)` are ALL 5 distinct colors of `Fin 5`!
    -- Consequently `col (i + 5) = col i` and `5 ∣ m`!
    have h5_dist : ∀ i : ℕ,
        col i ≠ col (i + 1) ∧ col i ≠ col (i + 2) ∧ col i ≠ col (i + 3) ∧ col i ≠ col (i + 4) := by
      -- For any `t`, `seq (t % m) ∪ seq ((t + 1) % m)` is a 4-clique, so `image f` of `seq (t%m)` and `seq ((t+1)%m)` are DISJOINT!
      have hadj_disj : ∀ t : ℕ, Disjoint ((seq (t % m)).image f) ((seq ((t + 1) % m)).image f) := fun t => by
        refine Finset.disjoint_left.mpr (fun c hc1 hc2 => ?_)
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc1
        obtain ⟨b, hb, hfb⟩ := Finset.mem_image.mp hc2
        have ht := hseq_mid t
        exact heq.1 a (hCV (ht.2.1 ha)) b (hCV (ht.2.2.1 hb))
          (ht.2.2.2.2.2.2.2.2.2.2 a (Finset.mem_union_left _ ha) b (Finset.mem_union_right _ hb)
            (fun h => Finset.disjoint_left.mp ht.2.2.2.2.2.2.2.1 ha (h ▸ hb))) hfb.symm
      intro i
      -- `seq (i%m)` has `{col (i-2), col i}`, `seq ((i+1)%m)` has `{col (i-1), col (i+1)}`,
      -- `seq ((i+2)%m)` has `{col i, col (i+2)}`, `seq ((i+3)%m)` has `{col (i+1), col (i+3)}`,
      -- `seq ((i+4)%m)` has `{col (i+2), col (i+4)}`!
      have h01 : col i ≠ col (i + 1) := fun h =>
        Finset.disjoint_left.mp (hadj_disj i) (hcol_in_seq i).1 (h ▸ (hcol_in_seq (i + 1)).1)
      have h02 : col i ≠ col (i + 2) := by
        have := (hpair_cols (i + 2)).1
        have hm : (i + 2 + m - 2) % m = i % m := by rw [show i + 2 + m - 2 = i + m by omega, Nat.add_mod_right]
        rw [hm, hcol_mod] at this; exact this
      have h03 : col i ≠ col (i + 3) := fun h =>
        Finset.disjoint_left.mp (hadj_disj (i + 2)) (hcol_in_seq i).2 (h ▸ (hcol_in_seq (i + 3)).1)
      have h04 : col i ≠ col (i + 4) := fun h => by
        -- `col i ∈ seq ((i+2)%m)` and `col (i+4) ∈ seq ((i+4)%m)`, so `col i ∈ seq ((i+2)%m) ∩ seq ((i+4)%m) = {col (i+2)}`, contradicting `h02`!
        have hm : col i ∈ (seq ((i + 2) % m)).image f ∩ (seq (((i + 2) + 2) % m)).image f :=
          Finset.mem_inter.mpr ⟨(hcol_in_seq i).2, h ▸ (hcol_in_seq (i + 4)).1⟩
        rw [hcol (i + 2), Finset.mem_singleton] at hm
        exact h02 hm
      exact ⟨h01, h02, h03, h04⟩
    have hcol_per5 : ∀ i : ℕ, col (i + 5) = col i := fun i => by
      have d0 := h5_dist i; have d1 := h5_dist (i + 1); have d2 := h5_dist (i + 2); have d3 := h5_dist (i + 3)
      have hfin5 : ∀ a b c d e x : Fin 5,
          a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
          x ≠ b → x ≠ c → x ≠ d → x ≠ e → x = a := by
          intro a b c d e x hab hac had hae hbc hbd hbe hcd hce hde hxb hxc hxd hxe
          by_contra hxa
          have hle := Finset.card_le_univ ({x, a, b, c, d, e} : Finset (Fin 5))
          rw [Finset.card_insert_of_notMem (by simp [hxa, hxb, hxc, hxd, hxe]),
              Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
              Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
              Finset.card_insert_of_notMem (by simp [hcd, hce]),
              Finset.card_pair hde, Fintype.card_fin] at hle
          omega
      exact hfin5 (col i) (col (i + 1)) (col (i + 2)) (col (i + 3)) (col (i + 4)) (col (i + 5))
        d0.1 d0.2.1 d0.2.2.1 d0.2.2.2 d1.1 d1.2.1 d1.2.2.1 d2.1 d2.2.1 d3.1
        d1.2.2.2.symm d2.2.2.1.symm d3.2.1.symm (h5_dist (i + 4)).1.symm
    have hdiv5 : m % 5 = 0 := by
      have hper_mul : ∀ t : ℕ, col (t % 5) = col t := fun t => by
        induction t using Nat.strong_induction_on with
        | h t iht =>
          by_cases hlt : t < 5
          · rw [Nat.mod_eq_of_lt hlt]
          · rw [Nat.mod_eq_sub_mod (by omega), iht (t - 5) (by omega), ← hcol_per5 (t - 5), show t - 5 + 5 = t by omega]
      have hcm : col (m % 5) = col 0 := by rw [hper_mul m, ← hcol_mod m, Nat.mod_self]
      have d0 := h5_dist 0
      rcases (by omega : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4) with h0 | h1 | h2 | h3 | h4
      · exact h0
      · rw [h1] at hcm; exact absurd hcm.symm d0.1
      · rw [h2] at hcm; exact absurd hcm.symm d0.2.1
      · rw [h3] at hcm; exact absurd hcm.symm d0.2.2.1
      · rw [h4] at hcm; exact absurd hcm.symm d0.2.2.2
    -- Step 7: Rule out `m ≥ 10` via the 2 explicit mutual switches at indices `(3, 2)` and `(5, 6)`!
    have hm_eq5 : m = 5 := by
      by_contra hne5
      have hm10 : 10 ≤ m := by omega
      have hcol5 : ∀ t : ℕ, col t = col (t % 5) := fun t => by
        induction t using Nat.strong_induction_on with
        | h t iht =>
          by_cases hlt : t < 5
          · rw [Nat.mod_eq_of_lt hlt]
          · rw [Nat.mod_eq_sub_mod (by omega), ← iht (t - 5) (by omega), ← hcol_per5 (t - 5), show t - 5 + 5 = t by omega]
      -- Pick `x1 ∈ seq 3` (color `col 3`), `y1 ∈ seq 2` (color `col 0`), `x2 ∈ seq 5` (color `col 3`), `y2 ∈ seq 6` (color `col 1`)!
      have hex_in_seq : ∀ (i : ℕ) (c : Fin 5), i < m → c = col ((i + m - 2) % m) ∨ c = col i → ∃ u ∈ seq i, f u = c := by
        intro i c hi hc
        have hpe := (hpair_cols i).2; rw [Nat.mod_eq_of_lt hi] at hpe
        have hcm : c ∈ (seq i).image f := by rw [hpe]; rcases hc with rfl | rfl <;> simp
        exact Finset.mem_image.mp hcm
      have hsub_mod : ∀ i : ℕ, 2 ≤ i → i < m → (i + m - 2) % m = i - 2 := fun i hi2 him => by
        rw [show i + m - 2 = (i - 2) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨x1, hx1, hfx1⟩ := hex_in_seq 3 (col 3) (by omega) (Or.inr rfl)
      obtain ⟨y1, hy1, hfy1⟩ := hex_in_seq 2 (col 0) (by omega) (Or.inl (by rw [hsub_mod 2 (by omega) (by omega)]))
      obtain ⟨x2, hx2, hfx2⟩ := hex_in_seq 5 (col 3) (by omega) (Or.inl (by rw [hsub_mod 5 (by omega) (by omega)]))
      obtain ⟨y2, hy2, hfy2⟩ := hex_in_seq 6 (col 1) (by omega) (Or.inr (by rw [hcol5 6]))
      have hseq_V : ∀ i < m, ∀ u ∈ seq i, u ∈ V := fun i hi u hu => hCV (hUC ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hu⟩)
      -- Helper: colors of every vertex in `seq i` (`2 ≤ i < m`) are `col (i - 2)` or `col i`!
      have hf_in_pair : ∀ i, 2 ≤ i → i < m → ∀ u, u ∈ seq i → f u = col ((i - 2) % 5) ∨ f u = col (i % 5) := by
        intro i hi2 him u hu
        have hpe := (hpair_cols i).2; rw [Nat.mod_eq_of_lt him, hsub_mod i hi2 him] at hpe
        have hmem : f u ∈ ({col (i - 2), col i} : Finset (Fin 5)) := hpe ▸ Finset.mem_image_of_mem f hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact Or.inl (h.trans (hcol5 _))
        · exact Or.inr (h.trans (hcol5 _))
      have hcdist : ∀ a b : ℕ, a < 5 → b < 5 → a ≠ b → col a ≠ col b := by
        have hforward : ∀ i j : ℕ, i < j → j < 5 → col i ≠ col j := by
          intro i j hij hj
          obtain ⟨d1, d2, d3, d4⟩ := h5_dist i
          rcases (by omega : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4) with
            rfl | rfl | rfl | rfl
          · exact d1
          · exact d2
          · exact d3
          · exact d4
        intro a b ha hb hab
        rcases lt_or_gt_of_ne hab with h | h
        · exact hforward a b h hb
        · exact (hforward b a h ha).symm
      -- Helper: any neighbor of `u ∈ seq i` (`1 ≤ i, i + 1 < m`) lies in `seq (i-1) ∪ (seq i).erase u ∪ seq (i+1)`!
      have hnbr_seq : ∀ i, 1 ≤ i → i + 1 < m → ∀ u, u ∈ seq i →
          ∀ w ∈ nbrsIn G V u, w ∈ seq (i - 1) ∨ (w ∈ seq i ∧ w ≠ u) ∨ w ∈ seq (i + 1) := by
        intro i hi1 hi2 u hu w hw
        have hti := hseq_mid i
        rw [Nat.mod_eq_of_lt (by omega : i < m),
            show (i + m - 1) % m = i - 1 by rw [show i + m - 1 = (i - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
            Nat.mod_eq_of_lt hi2] at hti
        rw [(hmid_props _ _ _ hti).1 u hu] at hw
        rcases Finset.mem_union.mp hw with h1 | hR
        · rcases Finset.mem_union.mp h1 with hP | hL
          · exact Or.inr (Or.inl ⟨Finset.mem_of_mem_erase hP, (Finset.mem_erase.mp hP).1⟩)
          · exact Or.inl hL
        · exact Or.inr (Or.inr hR)
      -- Verify `IsMutualPair G V f x1 y1`!
      have hx1y1 : G.Adj x1 y1 := (hadj_iff 3 2 (by omega) (by omega) x1 hx1 y1 hy1).mpr
        (Or.inr (Or.inr (Nat.mod_eq_of_lt (by omega))))
      have hmut1 : IsMutualPair G V f x1 y1 := by
        constructor
        · refine ⟨hseq_V 3 (by omega) x1 hx1, hseq_V 2 (by omega) y1 hy1, hx1y1, fun w hw hfw => ?_⟩
          rw [hfy1] at hfw
          rcases hnbr_seq 3 (by omega) (by omega) x1 hx1 w hw with hw2 | ⟨hw3, _⟩ | hw4
          · by_contra hne
            exact heq.1 w (hseq_V 2 (by omega) w hw2) y1 (hseq_V 2 (by omega) y1 hy1)
              ((hadj_iff 2 2 (by omega) (by omega) w hw2 y1 hy1).mpr (Or.inl ⟨rfl, hne⟩)) (hfw.trans hfy1.symm)
          · exfalso; rcases hf_in_pair 3 (by omega) (by omega) w hw3 with h | h <;>
              exact hcdist 0 _ (by omega) (by omega) (by omega) (hfw.symm.trans h)
          · exfalso; rcases hf_in_pair 4 (by omega) (by omega) w hw4 with h | h <;>
              exact hcdist 0 _ (by omega) (by omega) (by omega) (hfw.symm.trans h)
        · refine ⟨hseq_V 2 (by omega) y1 hy1, hseq_V 3 (by omega) x1 hx1, hx1y1.symm, fun w hw hfw => ?_⟩
          rw [hfx1] at hfw
          rcases hnbr_seq 2 (by omega) (by omega) y1 hy1 w hw with hw1 | ⟨hw2, _⟩ | hw3
          · exfalso
            have hpe1 := (hpair_cols 1).2; rw [Nat.mod_eq_of_lt (by omega)] at hpe1
            have hm1 : (1 + m - 2) % m = m - 1 := by rw [show 1 + m - 2 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            rw [hm1] at hpe1
            have hmem1 : f w ∈ ({col (m - 1), col 1} : Finset (Fin 5)) := hpe1 ▸ Finset.mem_image_of_mem f hw1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
            rcases hmem1 with h | h
            · rw [hcol5 (m - 1), show (m - 1) % 5 = 4 by omega] at h; exact hcdist 3 4 (by omega) (by omega) (by omega) (hfw.symm.trans h)
            · exact hcdist 3 1 (by omega) (by omega) (by omega) (hfw.symm.trans h)
          · exfalso; rcases hf_in_pair 2 (by omega) (by omega) w hw2 with h | h <;>
              exact hcdist 3 _ (by omega) (by omega) (by omega) (hfw.symm.trans h)
          · by_contra hne
            exact heq.1 w (hseq_V 3 (by omega) w hw3) x1 (hseq_V 3 (by omega) x1 hx1)
              ((hadj_iff 3 3 (by omega) (by omega) w hw3 x1 hx1).mpr (Or.inl ⟨rfl, hne⟩)) (hfw.trans hfx1.symm)
      -- Apply Switch 1: `f1 := swapColors f x1 y1`, and verify `IsMutualPair G V f1 x2 y2`!
      set f1 := swapColors f x1 y1
      have hnone_f1 : trialSwaps G V 5 1 f1 = none := trialSwaps_none_step G hnone hmut1
      have hnot_x1y1 : ∀ i < m, i ≠ 2 → i ≠ 3 → ∀ w ∈ seq i, f1 w = f w := fun i hi hi2 hi3 w hw => by
        have hwx1 : w ≠ x1 := fun h => Finset.disjoint_left.mp (hseq_disj i 3 hi (by omega) hi3) hw (h ▸ hx1)
        have hwy1 : w ≠ y1 := fun h => Finset.disjoint_left.mp (hseq_disj i 2 hi (by omega) hi2) hw (h ▸ hy1)
        unfold f1 swapColors; rw [Function.update_of_ne hwy1, Function.update_of_ne hwx1]
      have hx2y2 : G.Adj x2 y2 := (hadj_iff 5 6 (by omega) (by omega) x2 hx2 y2 hy2).mpr
        (Or.inr (Or.inl (Nat.mod_eq_of_lt (by omega))))
      have hmut2 : IsMutualPair G V f1 x2 y2 := by
        constructor
        · refine ⟨hseq_V 5 (by omega) x2 hx2, hseq_V 6 (by omega) y2 hy2, hx2y2, fun w hw hfw => ?_⟩
          rw [hnot_x1y1 6 (by omega) (by omega) (by omega) y2 hy2, hfy2] at hfw
          rcases hnbr_seq 5 (by omega) (by omega) x2 hx2 w hw with hw4 | ⟨hw5, _⟩ | hw6
          · exfalso; rw [hnot_x1y1 4 (by omega) (by omega) (by omega) w hw4] at hfw
            rcases hf_in_pair 4 (by omega) (by omega) w hw4 with h | h <;>
              exact hcdist 1 _ (by omega) (by omega) (by omega) (hfw.symm.trans h)
          · exfalso; rw [hnot_x1y1 5 (by omega) (by omega) (by omega) w hw5] at hfw
            rcases hf_in_pair 5 (by omega) (by omega) w hw5 with h | h <;>
              exact hcdist 1 _ (by omega) (by omega) (by omega) (hfw.symm.trans h)
          · rw [hnot_x1y1 6 (by omega) (by omega) (by omega) w hw6] at hfw
            by_contra hne
            exact heq.1 w (hseq_V 6 (by omega) w hw6) y2 (hseq_V 6 (by omega) y2 hy2)
              ((hadj_iff 6 6 (by omega) (by omega) w hw6 y2 hy2).mpr (Or.inl ⟨rfl, hne⟩)) (hfw.trans hfy2.symm)
        · refine ⟨hseq_V 6 (by omega) y2 hy2, hseq_V 5 (by omega) x2 hx2, hx2y2.symm, fun w hw hfw => ?_⟩
          rw [hnot_x1y1 5 (by omega) (by omega) (by omega) x2 hx2, hfx2] at hfw
          rcases hnbr_seq 6 (by omega) (by omega) y2 hy2 w hw with hw5 | ⟨hw6, _⟩ | hw7
          · rw [hnot_x1y1 5 (by omega) (by omega) (by omega) w hw5] at hfw
            by_contra hne
            exact heq.1 w (hseq_V 5 (by omega) w hw5) x2 (hseq_V 5 (by omega) x2 hx2)
              ((hadj_iff 5 5 (by omega) (by omega) w hw5 x2 hx2).mpr (Or.inl ⟨rfl, hne⟩)) (hfw.trans hfx2.symm)
          · exfalso; rw [hnot_x1y1 6 (by omega) (by omega) (by omega) w hw6] at hfw
            rcases hf_in_pair 6 (by omega) (by omega) w hw6 with h | h <;>
              exact hcdist 3 _ (by omega) (by omega) (by omega) (hfw.symm.trans h)
          · exfalso; rw [hnot_x1y1 7 (by omega) (by omega) (by omega) w hw7] at hfw
            rcases hf_in_pair 7 (by omega) (by omega) w hw7 with h | h <;>
              exact hcdist 3 _ (by omega) (by omega) (by omega) (hfw.symm.trans h)
      -- Apply Switch 2: `f2 := swapColors f1 x2 y2`, and show ANY `u ∈ seq 4` misses color `col 3` under `f2`!
      set f2 := swapColors f1 x2 y2
      have hloc2 : tryLocalMoves G V 5 f2 = none := trialSwaps_none_local G (trialSwaps_none_step G hnone_f1 hmut2)
      obtain ⟨u, hu4⟩ := Finset.card_pos.mp (by have := (hseq_mid 4).2.2.2.2.1; rw [Nat.mod_eq_of_lt (by omega)] at this; omega : 0 < (seq 4).card)
      have huV : u ∈ V := hseq_V 4 (by omega) u hu4
      have hf2_u : f2 u = f u := by
        have h1 : u ≠ x2 := fun h => Finset.disjoint_left.mp (hseq_disj 4 5 (by omega) (by omega) (by omega)) hu4 (h ▸ hx2)
        have h2 : u ≠ y2 := fun h => Finset.disjoint_left.mp (hseq_disj 4 6 (by omega) (by omega) (by omega)) hu4 (h ▸ hy2)
        unfold f2 swapColors; rw [Function.update_of_ne h2, Function.update_of_ne h1]
        exact hnot_x1y1 4 (by omega) (by omega) (by omega) u hu4
      have hfu_ne3 : f2 u ≠ col 3 := by
        rw [hf2_u]; rcases hf_in_pair 4 (by omega) (by omega) u hu4 with h | h <;>
          exact fun he => hcdist _ 3 (by omega) (by omega) (by omega) (h.symm.trans he)
      have hmiss3 : ∀ w ∈ nbrsIn G V u, f2 w ≠ col 3 := by
        intro w hw
        rcases hnbr_seq 4 (by omega) (by omega) u hu4 w hw with hw3 | ⟨hw4, _⟩ | hw5
        · have hwx2 : w ≠ x2 := fun h => Finset.disjoint_left.mp (hseq_disj 3 5 (by omega) (by omega) (by omega)) hw3 (h ▸ hx2)
          have hwy2 : w ≠ y2 := fun h => Finset.disjoint_left.mp (hseq_disj 3 6 (by omega) (by omega) (by omega)) hw3 (h ▸ hy2)
          have hf2w : f2 w = f1 w := by unfold f2 swapColors; rw [Function.update_of_ne hwy2, Function.update_of_ne hwx2]
          rw [hf2w]
          by_cases hwx1 : w = x1
          · subst w
            have hne : x1 ≠ y1 := G.ne_of_adj hx1y1
            unfold f1 swapColors; rw [Function.update_of_ne hne, Function.update_self, hfy1]
            exact hcdist 0 3 (by omega) (by omega) (by omega)
          · have hwy1 : w ≠ y1 := fun h => Finset.disjoint_left.mp (hseq_disj 3 2 (by omega) (by omega) (by omega)) hw3 (h ▸ hy1)
            unfold f1 swapColors; rw [Function.update_of_ne hwy1, Function.update_of_ne hwx1]
            intro hbad
            exact heq.1 w (hseq_V 3 (by omega) w hw3) x1 (hseq_V 3 (by omega) x1 hx1)
              ((hadj_iff 3 3 (by omega) (by omega) w hw3 x1 hx1).mpr (Or.inl ⟨rfl, hwx1⟩)) (hbad.trans hfx1.symm)
        · have hwx2 : w ≠ x2 := fun h => Finset.disjoint_left.mp (hseq_disj 4 5 (by omega) (by omega) (by omega)) hw4 (h ▸ hx2)
          have hwy2 : w ≠ y2 := fun h => Finset.disjoint_left.mp (hseq_disj 4 6 (by omega) (by omega) (by omega)) hw4 (h ▸ hy2)
          have hf2w : f2 w = f w := by
            unfold f2 swapColors; rw [Function.update_of_ne hwy2, Function.update_of_ne hwx2]
            exact hnot_x1y1 4 (by omega) (by omega) (by omega) w hw4
          rw [hf2w]; rcases hf_in_pair 4 (by omega) (by omega) w hw4 with h | h <;>
            exact fun he => hcdist _ 3 (by omega) (by omega) (by omega) (h.symm.trans he)
        · by_cases hwx2 : w = x2
          · subst w
            have hne : x2 ≠ y2 := G.ne_of_adj hx2y2
            unfold f2 swapColors; rw [Function.update_of_ne hne, Function.update_self,
              hnot_x1y1 6 (by omega) (by omega) (by omega) y2 hy2, hfy2]
            exact hcdist 1 3 (by omega) (by omega) (by omega)
          · have hwy2 : w ≠ y2 := fun h => Finset.disjoint_left.mp (hseq_disj 5 6 (by omega) (by omega) (by omega)) hw5 (h ▸ hy2)
            have hf2w : f2 w = f w := by
              unfold f2 swapColors; rw [Function.update_of_ne hwy2, Function.update_of_ne hwx2]
              exact hnot_x1y1 5 (by omega) (by omega) (by omega) w hw5
            rw [hf2w]; intro hbad
            exact heq.1 w (hseq_V 5 (by omega) w hw5) x2 (hseq_V 5 (by omega) x2 hx2)
              ((hadj_iff 5 5 (by omega) (by omega) w hw5 x2 hx2).mpr (Or.inl ⟨rfl, hwx2⟩)) (hbad.trans hfx2.symm)
      have heq2 := (swapColors_mutual_equal G (swapColors_mutual_equal G heq hmut1).1 hmut2).1
      obtain ⟨y, hyN, hfy⟩ := (tryLocalMoves_none_spec G (by omega) hOre heq2.1 hloc2).1 u huV (col 3) hfu_ne3.symm
      exact hmiss3 y hyN hfy
    -- Step 8: `m = 5` ⇒ explicit isomorphism `Fin 10 → C` showing `IsInducedCopy G tmplF1 C`!
    have hex_pair : ∀ i : Fin 5, ∃ a b : Fin N, a ≠ b ∧ seq i.val = {a, b} := fun i => by
      have hc : (seq i.val).card = 2 := by have := (hseq_mid i.val).2.2.2.2.1; rwa [Nat.mod_eq_of_lt (by omega)] at this
      exact Finset.card_eq_two.mp hc
    choose pa pb hpairSpec using hex_pair
    let phi : Fin 10 → Fin N := fun k =>
      if k.val % 2 = 0 then pa ⟨k.val / 2, by omega⟩ else pb ⟨k.val / 2, by omega⟩
    have hphi_mem : ∀ k : Fin 10, phi k ∈ seq (k.val / 2) := fun k => by
      have hp : seq (k.val / 2) = {pa ⟨k.val / 2, by omega⟩, pb ⟨k.val / 2, by omega⟩} :=
        (hpairSpec ⟨k.val / 2, by omega⟩).2
      rw [hp]
      unfold phi
      split <;> simp
    have hphi_inj : Function.Injective phi := by
      intro k1 k2 heq_p
      by_cases hdiv : k1.val / 2 = k2.val / 2
      · dsimp only [phi] at heq_p
        have hfin : (⟨k1.val / 2, by omega⟩ : Fin 5) = ⟨k2.val / 2, by omega⟩ := Fin.ext hdiv
        rw [hfin] at heq_p
        by_cases e1 : k1.val % 2 = 0 <;> by_cases e2 : k2.val % 2 = 0 <;> simp [e1, e2] at heq_p
        · exact Fin.ext (by omega)
        · exact absurd heq_p (hpairSpec ⟨k2.val / 2, by omega⟩).1
        · exact absurd heq_p.symm (hpairSpec ⟨k2.val / 2, by omega⟩).1
        · exact Fin.ext (by omega)
      · exfalso
        exact Finset.disjoint_left.mp (hseq_disj (k1.val / 2) (k2.val / 2) (by omega) (by omega) hdiv)
          (hphi_mem k1) (heq_p ▸ hphi_mem k2)
    have hphi_img : Finset.univ.image phi = C := by
      rw [← hUC]; ext x; simp only [U, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k.val / 2, by omega, hphi_mem k⟩
      · rintro ⟨i, hi, hxi⟩
        have hp : seq i = {pa ⟨i, by omega⟩, pb ⟨i, by omega⟩} := (hpairSpec ⟨i, by omega⟩).2
        rw [hp, Finset.mem_insert, Finset.mem_singleton] at hxi
        rcases hxi with rfl | rfl
        · refine ⟨⟨2 * i, by omega⟩, ?_⟩
          dsimp only [phi]
          rw [ite_eq_left (show 2 * i % 2 = 0 by omega)]
          exact congrArg pa (Fin.ext (show 2 * i / 2 = i by omega))
        · refine ⟨⟨2 * i + 1, by omega⟩, ?_⟩
          dsimp only [phi]
          rw [ite_eq_right (show (2 * i + 1) % 2 ≠ 0 by omega)]
          exact congrArg pb (Fin.ext (show (2 * i + 1) / 2 = i by omega))
    refine ⟨phi, hphi_inj, hphi_img, ?_⟩
    change ∀ i j : Fin 10, G.Adj (phi i) (phi j) ↔ tmplF1.adj i j = true
    intro i j
    rw [hadj_iff (i.val / 2) (j.val / 2) (by omega) (by omega) (phi i) (hphi_mem i) (phi j) (hphi_mem j)]
    have hne_iff : phi i ≠ phi j ↔ i ≠ j := ⟨fun h hij => h (congrArg phi hij), fun hij h => hij (hphi_inj h)⟩
    rw [hne_iff, hm_eq5]
    fin_cases i <;> fin_cases j <;> decide
  -- Collect all connected components of `G[V]` via `componentsOf G V`: each is `tmplF1`, giving `HasBasicDecomp G V 5`!
  have hcs := componentsLoop_spec G V.card V (le_refl _)
  refine ⟨componentsOf G V, hcs.2.1, hcs.2.2, fun C hC => ?_⟩
  obtain ⟨hCV, hCne, hCcl, hCconn⟩ := hcs.1 C hC
  exact Or.inr ⟨tmplF1, by simp [templatesFor], hcomp_F1 C hCV hCne hCcl hCconn⟩

/-! ### 6. Four Colors: Lemmas 9.9 (`lem:bow`) and 9.10 (`lem:square`) -/

/-- A path square `L = [w_0, ..., w_{t-1}]` in `G[V]`: distinct vertices in `V` with all edges
at distances `1` and `2` along `L`. -/
def IsPathSquare (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (L : List (Fin N)) : Prop :=
  L.Nodup ∧ (∀ v ∈ L, v ∈ V) ∧
  (∀ i (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) (L[i + 1]'hi)) ∧
  (∀ i (hi : i + 2 < L.length), G.Adj (L[i]'(by omega)) (L[i + 2]'hi))

/-- An induced bow tie: two triangles `{a, b, c}` and `{c, d, e}` sharing only center `c`,
with no cross-edges between `{a, b}` and `{d, e}`. -/
def IsInducedBowTie (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (a b c d e : Fin N) : Prop :=
  [a, b, c, d, e].Nodup ∧ a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ d ∈ V ∧ e ∈ V ∧
  G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
  G.Adj c d ∧ G.Adj c e ∧ G.Adj d e ∧
  ¬ G.Adj a d ∧ ¬ G.Adj a e ∧ ¬ G.Adj b d ∧ ¬ G.Adj b e

private lemma reversePair {α : Type} [DecidableEq α] (x y : α) :
    ({x, y} : Finset α) = {y, x} := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact or_comm

private lemma fourthColor {a b c d x : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hxa : x ≠ a) (hxc : x ≠ c) (hxd : x ≠ d) : x = b := by
  by_contra hxb
  have hle := Finset.card_le_univ ({x, a, b, c, d} : Finset (Fin 4))
  rw [Finset.card_insert_of_notMem (by simp [hxa, hxb, hxc, hxd]),
      Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd,
      Fintype.card_fin] at hle
  omega

set_option maxHeartbeats 2400000 in
/-- **Lemma 9.9 (`lem:bow`, Part 1)**: In the 4-color regular `K_4`-free case with `trialSwaps G V 4 3 f = none`,
no induced bow tie exists in `G[V]`! -/
lemma no_induced_bow_tie_r4 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {f : Fin N → Fin 4}
    (hOre : HasOreOn G V 8) (heq : IsEqualOn G V 4 f)
    (hKfree : ∀ K ⊆ V, K.card = 4 → ¬ IsCliqueIn G K)
    (hnone : trialSwaps G V 4 3 f = none) :
    ∀ v1 v2 v3 v4 v5 : Fin N, ¬ IsInducedBowTie G V v1 v2 v3 v4 v5 := by
  -- Core depth-2 contradiction: `v1..v5` induced bow tie, `v6` outside seeing `v4, v5`, `IsMutualPair g v2 v3`,
  -- and colors `g v1 = g v5 = c1`, `g v2 = c2`, `g v3 = g v6 = c3`, `g v4 = c4` (4 distinct colors)!
  have hbow_c3 : ∀ (g : Fin N → Fin 4) (v1 v2 v3 v4 v5 v6 : Fin N),
      IsEqualOn G V 4 g → trialSwaps G V 4 2 g = none →
      IsInducedBowTie G V v1 v2 v3 v4 v5 →
      v6 ∈ V → v6 ∉ ({v1, v2, v3, v4, v5} : Finset (Fin N)) →
      G.Adj v4 v6 → G.Adj v5 v6 →
      IsMutualPair G V g v2 v3 →
      g v1 = g v5 → g v3 = g v6 →
      g v2 ≠ g v1 → g v2 ≠ g v3 → g v2 ≠ g v4 →
      g v1 ≠ g v3 → g v1 ≠ g v4 → g v3 ≠ g v4 → False := by
    intro g v1 v2 v3 v4 v5 v6 hgeq hgnone hbow hv6V hv6Not hv46 hv56 hmut23 hg15 hg36 h21 h23 h24 h13 _ h34
    have hgloc := trialSwaps_none_local G hgnone
    obtain ⟨hreg, hdeg, hcl_in, _⟩ := regular_of_Kfree_no_local G (by omega) hOre hgeq.1 hKfree hgloc
    obtain ⟨hnd, hv1V, hv2V, hv3V, hv4V, hv5V, _, h13a, h23a, h34a, h35a, h45a, _, _, hna24, hna25⟩ := hbow
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨hn12, _, hn14, hn15⟩, ⟨_, hn24, hn25⟩, ⟨hn34, hn35⟩, hn45, _⟩ := hnd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv6Not
    obtain ⟨_, hn62, hn63, hn64, hn65⟩ := hv6Not
    -- `nbrsIn v3 = {v1, v2, v4, v5}`!
    have hNv3 : nbrsIn G V v3 = {v1, v2, v4, v5} := by
      have hsub : ({v1, v2, v4, v5} : Finset (Fin N)) ⊆ nbrsIn G V v3 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (mem_nbrsIn G).mpr ⟨hv1V, h13a.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨hv2V, h23a.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨hv4V, h34a⟩
        · exact (mem_nbrsIn G).mpr ⟨hv5V, h35a⟩
      have hc4 : ({v1, v2, v4, v5} : Finset (Fin N)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hn12, hn14, hn15]),
            Finset.card_insert_of_notMem (by simp [hn24, hn25]),
            Finset.card_insert_of_notMem (by simp [hn45]), Finset.card_singleton]
      have hd := hreg v3 hv3V; unfold degIn at hd
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    -- Both `v4` and `v5` see `{v3, v6}` of color `g v3`, so their 4th neighbors `u4, u5` have color `g v2`,
    -- and `v4 → u4`, `v5 → u5`, while NEITHER `v4` nor `v5` points to `v6`!
    have hnbr_45 : ∀ (w w' : Fin N), (w = v4 ∧ w' = v5) ∨ (w = v5 ∧ w' = v4) →
        ∃ uw ∈ nbrsIn G V w, uw ∉ ({v3, w', v6} : Finset (Fin N)) ∧
          nbrsIn G V w = {v3, w', v6, uw} ∧ g uw = g v2 ∧ PointsTo G V g w uw ∧ ¬ PointsTo G V g w v6 := by
      intro w w' hww'
      have hwV : w ∈ V := by rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hsub3 : ({v3, w', v6} : Finset (Fin N)) ⊆ nbrsIn G V w := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx with rfl | rfl | rfl
        · exact (mem_nbrsIn G).mpr ⟨hv3V, h34a.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨hv5V, h45a⟩
        · exact (mem_nbrsIn G).mpr ⟨hv6V, hv46⟩
        · exact (mem_nbrsIn G).mpr ⟨hv3V, h35a.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨hv4V, h45a.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨hv6V, hv56⟩
      have hc3 : ({v3, w', v6} : Finset (Fin N)).card = 3 := by
        rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Finset.card_insert_of_notMem (by simp [hn35, Ne.symm hn63]), Finset.card_insert_of_notMem (by simp [Ne.symm hn65]), Finset.card_singleton]
        · rw [Finset.card_insert_of_notMem (by simp [hn34, Ne.symm hn63]), Finset.card_insert_of_notMem (by simp [Ne.symm hn64]), Finset.card_singleton]
      have hdiff1 : (nbrsIn G V w \ {v3, w', v6}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub3, hc3]; have := hreg w hwV; unfold degIn at this; omega
      obtain ⟨uw, huw_eq⟩ := Finset.card_eq_one.mp hdiff1
      have huw_s := Finset.mem_sdiff.mp (show uw ∈ nbrsIn G V w \ {v3, w', v6} by rw [huw_eq]; simp)
      have hNw : nbrsIn G V w = {v3, w', v6, uw} := by
        ext x; constructor
        · intro hx; by_cases hm : x ∈ ({v3, w', v6} : Finset (Fin N))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
          · have : x ∈ ({uw} : Finset (Fin N)) := huw_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hm⟩
            rw [Finset.mem_singleton] at this; subst this; simp
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hsub3 (by simp)
          · exact hsub3 (by simp)
          · exact hsub3 (by simp)
          · exact huw_s.1
      -- Since `w` sees ALL 3 colors `≠ g w` (from `tryLocalMoves_none_spec`), and `g v3 = g v6`, `g uw` MUST be `g v2`!
      have hall_w := (tryLocalMoves_none_spec G (by omega) hOre hgeq.1 hgloc).1 w hwV
      have hgw_ne2 : g v2 ≠ g w := by rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h24; exact hg15 ▸ h21
      obtain ⟨z, hzN, hgz⟩ := hall_w (g v2) hgw_ne2
      rw [hNw] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
      have hguw : g uw = g v2 := by
        rcases hzN with rfl | rfl | rfl | rfl
        · exact absurd hgz h23.symm
        · rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd (hg15.symm ▸ hgz) h21.symm
          · exact absurd hgz h24.symm
        · exact absurd (hg36.symm ▸ hgz) h23.symm
        · exact hgz
      have hpt_uw : PointsTo G V g w uw := by
        refine ⟨hwV, ((mem_nbrsIn G).mp huw_s.1).1, ((mem_nbrsIn G).mp huw_s.1).2, fun x hx hfx => ?_⟩
        rw [hNw] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact absurd (hfx.trans hguw) h23.symm
        · rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd (hg15.symm ▸ hfx.trans hguw) h21.symm
          · exact absurd (hfx.trans hguw) h24.symm
        · exact absurd (hg36.symm ▸ hfx.trans hguw) h23.symm
        · rfl
      have hnot_v6 : ¬ PointsTo G V g w v6 := fun hpt =>
        hn63 (hpt.2.2.2 v3 (hsub3 (by simp)) hg36).symm
      exact ⟨uw, huw_s.1, huw_s.2, hNw, hguw, hpt_uw, hnot_v6⟩
    obtain ⟨u4, hu4N, _, hNv4, hgu4, hpt_4u4, hnot_46⟩ := hnbr_45 v4 v5 (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨u5, hu5N, _, hNv5, hgu5, hpt_5u5, hnot_56⟩ := hnbr_45 v5 v4 (Or.inr ⟨rfl, rfl⟩)
    -- Look at `v6`: `inNbrsDf G V g v6` (card 2, clique) is disjoint from `{v4, v5}`, so `nbrsIn G V v6 = {v4, v5} ∪ inNbrsDf v6`!
    -- Since `v6` (color `g v3`) sees color `g v2` and `g v4 ≠ g v2`, `g v5 ≠ g v2`, SOME `u6 ∈ inNbrsDf v6` has `g u6 = g v2`!
    have h45_sub6 : ({v4, v5} : Finset (Fin N)) ⊆ nbrsIn G V v6 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_nbrsIn G).mpr ⟨hv4V, hv46.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hv5V, hv56.symm⟩
    have hin6_eq : inNbrsDf G V g v6 = nbrsIn G V v6 \ {v4, v5} := Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1, fun hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact hnot_46 (Finset.mem_filter.mp hx).2; exact hnot_56 (Finset.mem_filter.mp hx).2⟩)
      (by rw [Finset.card_sdiff_of_subset h45_sub6, Finset.card_pair hn45, (hdeg v6 hv6V).2]
          have := hreg v6 hv6V; unfold degIn at this; omega)
    obtain ⟨u6, hu6N, hgu6⟩ := (tryLocalMoves_none_spec G (by omega) hOre hgeq.1 hgloc).1 v6 hv6V (g v2) (hg36 ▸ h23)
    have hu6_in6 : u6 ∈ inNbrsDf G V g v6 := by
      rw [hin6_eq]; refine Finset.mem_sdiff.mpr ⟨hu6N, fun hm => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact h24 hgu6.symm
      · exact h21 (hg15 ▸ hgu6.symm)
    -- `IsMutualPair G V g v6 u6`: `u6 → v6` since `u6 ∈ inNbrsDf v6`, AND `v6 → u6` since `inNbrsDf v6` is a clique (so its other vertex has color `≠ g v2`)!
    have hmut6 : IsMutualPair G V g v6 u6 := by
      have hpt_u6_6 : PointsTo G V g u6 v6 := (Finset.mem_filter.mp hu6_in6).2
      refine ⟨⟨hv6V, ((mem_nbrsIn G).mp hu6N).1, ((mem_nbrsIn G).mp hu6N).2, fun x hx hfx => ?_⟩, hpt_u6_6⟩
      by_contra hxu6
      have hx_in6 : x ∈ inNbrsDf G V g v6 := by
        rw [hin6_eq]; refine Finset.mem_sdiff.mpr ⟨hx, fun hm => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact h24 (hfx.trans hgu6).symm
        · exact h21 (hg15 ▸ (hfx.trans hgu6).symm)
      exact hgeq.1 x ((mem_nbrsIn G).mp hx).1 u6 ((mem_nbrsIn G).mp hu6N).1
        ((hcl_in v6 hv6V).1 x (Finset.mem_insert_of_mem hx_in6) u6 (Finset.mem_insert_of_mem hu6_in6) hxu6) hfx
    -- Check `v2` misses `v6` (by `v2 → v3` and `g v6 = g v3`) and `v2` misses `u6` (since `g v2 = g u6`),
    -- and `v3` misses `v6` (since `g v3 = g v6`) and `v3` misses `u6` (since `nbrsIn v3 = {v1,v2,v4,v5}` and `u6 ≠ v2`)!
    have hna_26 : ¬ G.Adj v2 v6 := fun h => hn63 (hmut23.1.2.2.2 v6 ((mem_nbrsIn G).mpr ⟨hv6V, h⟩) hg36.symm)
    have hu6_ne2 : u6 ≠ v2 := fun h => hna_26 (h ▸ ((mem_nbrsIn G).mp hu6N).2.symm)
    have hna_2u6 : ¬ G.Adj v2 u6 := fun h => hgeq.1 v2 hv2V u6 ((mem_nbrsIn G).mp hu6N).1 h hgu6.symm
    have hna_36 : ¬ G.Adj v3 v6 := fun h => hgeq.1 v3 hv3V v6 hv6V h hg36
    have hna_3u6 : ¬ G.Adj v3 u6 := fun h => by
      have hm : u6 ∈ nbrsIn G V v3 := (mem_nbrsIn G).mpr ⟨((mem_nbrsIn G).mp hu6N).1, h⟩
      rw [hNv3] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact h21 hgu6.symm
      · exact hu6_ne2 rfl
      · exact h24 hgu6.symm
      · exact h21 (hg15 ▸ hgu6.symm)
    -- Switch 1: `g1 := swapColors g v6 u6`; verify `IsMutualPair G V g1 v2 v3`!
    set g1 := swapColors g v6 u6
    have hmut1_23 : IsMutualPair G V g1 v2 v3 := by
      have hg1_v2 : g1 v2 = g v2 := by unfold g1 swapColors; rw [Function.update_of_ne hu6_ne2.symm, Function.update_of_ne (Ne.symm hn62)]
      have hg1_v3 : g1 v3 = g v3 := by
        have hu6_ne3 : u6 ≠ v3 := fun h => h23 (h ▸ hgu6.symm)
        unfold g1 swapColors; rw [Function.update_of_ne hu6_ne3.symm, Function.update_of_ne (Ne.symm hn63)]
      constructor
      · refine ⟨hv2V, hv3V, h23a, fun x hx hfx => ?_⟩
        have hx6 : x ≠ v6 := fun h => hna_26 (h ▸ ((mem_nbrsIn G).mp hx).2)
        have hxu6 : x ≠ u6 := fun h => hna_2u6 (h ▸ ((mem_nbrsIn G).mp hx).2)
        have hg1x : g1 x = g x := by unfold g1 swapColors; rw [Function.update_of_ne hxu6, Function.update_of_ne hx6]
        rw [hg1x, hg1_v3] at hfx; exact hmut23.1.2.2.2 x hx hfx
      · refine ⟨hv3V, hv2V, h23a.symm, fun x hx hfx => ?_⟩
        have hx6 : x ≠ v6 := fun h => hna_36 (h ▸ ((mem_nbrsIn G).mp hx).2)
        have hxu6 : x ≠ u6 := fun h => hna_3u6 (h ▸ ((mem_nbrsIn G).mp hx).2)
        have hg1x : g1 x = g x := by unfold g1 swapColors; rw [Function.update_of_ne hxu6, Function.update_of_ne hx6]
        rw [hg1x, hg1_v2] at hfx; exact hmut23.2.2.2.2 x hx hfx
    -- Switch 2: `g2 := swapColors g1 v2 v3`!
    set g2 := swapColors g1 v2 v3
    have hloc2 : tryLocalMoves G V 4 g2 = none :=
      trialSwaps_none_local G (trialSwaps_none_step G (trialSwaps_none_step G hgnone hmut6) hmut1_23)
    have heq2 := (swapColors_mutual_equal G (swapColors_mutual_equal G hgeq hmut6).1 hmut1_23).1
    -- At least one of `u4, u5` differs from `u6` (else `v4, v5, v6 ∈ inNbrsDf g u6`, contradicting `inDeg u6 = 2`!)
    have hor_ne : u4 ≠ u6 ∨ u5 ≠ u6 := by
      by_contra hboth; push Not at hboth
      obtain ⟨h4e, h5e⟩ := hboth
      have hsub3 : ({v4, v5, v6} : Finset (Fin N)) ⊆ inNbrsDf G V g u6 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hv4V, (h4e ▸ ((mem_nbrsIn G).mp hu4N).2).symm⟩, h4e ▸ hpt_4u4⟩
        · exact Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hv5V, (h5e ▸ ((mem_nbrsIn G).mp hu5N).2).symm⟩, h5e ▸ hpt_5u5⟩
        · exact Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hv6V, ((mem_nbrsIn G).mp hu6N).2.symm⟩, hmut6.1⟩
      have hle := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp [hn45, Ne.symm hn64]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hn65]), Finset.card_singleton,
          (hdeg u6 ((mem_nbrsIn G).mp hu6N).1).2] at hle; omega
    -- Helper: if `w ∈ {v4, v5}` has `uw ≠ u6`, then `w` misses color `g v3` under `g2`!
    have hkill : ∀ (w w' uw : Fin N),
        ((w = v4 ∧ w' = v5) ∨ (w = v5 ∧ w' = v4)) →
        nbrsIn G V w = {v3, w', v6, uw} → g uw = g v2 → uw ≠ u6 → False := by
      intro w w' uw hww' hNw hguw huw_u6
      have hwV : w ∈ V := by rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have huw_ne2 : uw ≠ v2 := fun h => by
        have h1 : v2 ∈ nbrsIn G V w := by rw [hNw, ← h]; simp
        rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hna24 ((mem_nbrsIn G).mp h1).2.symm
        · exact hna25 ((mem_nbrsIn G).mp h1).2.symm
      have huw_ne3 : uw ≠ v3 := fun h => h23 (h ▸ hguw.symm)
      have huw_ne6 : uw ≠ v6 := fun h => h23 (hg36.symm ▸ h ▸ hguw.symm)
      have hw_not4 : w ≠ v2 ∧ w ≠ v3 ∧ w ≠ v6 ∧ w ≠ u6 := by
        rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(Ne.symm hn24), (Ne.symm hn34), (Ne.symm hn64), fun h => h24 (h ▸ hgu6.symm)⟩
        · exact ⟨(Ne.symm hn25), (Ne.symm hn35), (Ne.symm hn65), fun h => h21 (hg15 ▸ h ▸ hgu6.symm)⟩
      have hw'_not4 : w' ≠ v2 ∧ w' ≠ v3 ∧ w' ≠ v6 ∧ w' ≠ u6 := by
        rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(Ne.symm hn25), (Ne.symm hn35), (Ne.symm hn65), fun h => h21 (hg15 ▸ h ▸ hgu6.symm)⟩
        · exact ⟨(Ne.symm hn24), (Ne.symm hn34), (Ne.symm hn64), fun h => h24 (h ▸ hgu6.symm)⟩
      have hg2_fix : ∀ x, x ≠ v2 → x ≠ v3 → x ≠ v6 → x ≠ u6 → g2 x = g x := fun x h1 h2 h3 h4 => by
        unfold g2 g1 swapColors
        rw [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h4, Function.update_of_ne h3]
      have hg2_w_ne3 : g2 w ≠ g v3 := by
        rw [hg2_fix w hw_not4.1 hw_not4.2.1 hw_not4.2.2.1 hw_not4.2.2.2]
        rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h34.symm; exact hg15 ▸ h13
      obtain ⟨x, hxN, hgx⟩ := (tryLocalMoves_none_spec G (by omega) hOre heq2.1 hloc2).1 w hwV (g v3) hg2_w_ne3.symm
      change g2 x = g v3 at hgx
      rw [hNw] at hxN; simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
      rcases hxN with hx | hx | hx | hx <;> subst x
      · -- `g2 v3 = g1 v2 = g v2 ≠ g v3`!
        have : g2 v3 = g v2 := by
          unfold g2 g1 swapColors
          rw [Function.update_self, Function.update_of_ne hu6_ne2.symm, Function.update_of_ne (Ne.symm hn62)]
        exact h23 (this.symm.trans hgx)
      · rw [hg2_fix w' hw'_not4.1 hw'_not4.2.1 hw'_not4.2.2.1 hw'_not4.2.2.2] at hgx
        rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h13 (hg15.trans hgx)
        · exact h34 hgx.symm
      · -- `g2 v6 = g1 v6 = g u6 = g v2 ≠ g v3`!
        have hv6_ne_u6 : v6 ≠ u6 := G.ne_of_adj ((mem_nbrsIn G).mp hu6N).2
        have : g2 v6 = g v2 := by
          unfold g2 g1 swapColors
          rw [Function.update_of_ne hn63, Function.update_of_ne hn62, Function.update_of_ne hv6_ne_u6, Function.update_self, hgu6]
        exact h23 (this.symm.trans hgx)
      · rw [hg2_fix uw huw_ne2 huw_ne3 huw_ne6 huw_u6, hguw] at hgx
        exact h23 hgx
    rcases hor_ne with h4 | h5
    · exact hkill v4 v5 u4 (Or.inl ⟨rfl, rfl⟩) hNv4 hgu4 h4
    · exact hkill v5 v4 u5 (Or.inr ⟨rfl, rfl⟩) hNv5 hgu5 h5
  -- Now reduce ANY induced bow tie to `hbow_c3` (in at most 1 mutual switch `v2 ↔ v3`, depth `3 → 2`)!
  intro v1 v2 v3 v4 v5 hbow
  have hloc := trialSwaps_none_local G hnone
  obtain ⟨hreg, hdeg, hcl_in, hdup⟩ := regular_of_Kfree_no_local G (by omega) hOre heq.1 hKfree hloc
  -- Helper: given an induced bow tie where `inNbrsDf G V f v3 = {v1, v2}`, derive `False`!
  have hsym : ∀ a1 a2 c b1 b2 : Fin N, IsInducedBowTie G V a1 a2 c b1 b2 →
      inNbrsDf G V f c = {a1, a2} → False := by
    intro a1 a2 c b1 b2 hbo hin_eq
    obtain ⟨hnd, ha1V, ha2V, hcV, hb1V, hb2V, ha12, ha1c, ha2c, hcb1, hcb2, hb12, hna11, hna12, hna21, hna22⟩ := id hbo
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨hna1a2, hna1c, hna1b1, hna1b2⟩, ⟨hna2c, hna2b1, hna2b2⟩, ⟨hncb1, hncb2⟩, hnb1b2, _⟩ := hnd
    have hNc : nbrsIn G V c = {a1, a2, b1, b2} := by
      have hsub : ({a1, a2, b1, b2} : Finset (Fin N)) ⊆ nbrsIn G V c := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (mem_nbrsIn G).mpr ⟨ha1V, ha1c.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨ha2V, ha2c.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨hb1V, hcb1⟩
        · exact (mem_nbrsIn G).mpr ⟨hb2V, hcb2⟩
      have hc4 : ({a1, a2, b1, b2} : Finset (Fin N)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hna1a2, hna1b1, hna1b2]),
            Finset.card_insert_of_notMem (by simp [hna2b1, hna2b2]),
            Finset.card_insert_of_notMem (by simp [hnb1b2]), Finset.card_singleton]
      have hd := hreg c hcV; unfold degIn at hd
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    -- The duplicated color at `c` appears ONCE in `{a1, a2}` and ONCE in `{b1, b2}`!
    obtain ⟨d1, d2, hd12, hd1N, hd2N, hfd12, _, _⟩ := hdup c hcV
    have hna_d : ¬ G.Adj d1 d2 := fun h => heq.1 d1 ((mem_nbrsIn G).mp hd1N).1 d2 ((mem_nbrsIn G).mp hd2N).1 h hfd12
    have hdup_sides : (f a1 = f b2) ∨ (f a1 = f b1) ∨ (f a2 = f b2) ∨ (f a2 = f b1) := by
      rw [hNc] at hd1N hd2N; simp only [Finset.mem_insert, Finset.mem_singleton] at hd1N hd2N
      rcases hd1N with h | h | h | h <;> subst d1 <;>
        rcases hd2N with h | h | h | h <;> subst d2
      all_goals first
        | exact absurd rfl hd12
        | exact absurd ha12 hna_d | exact absurd ha12.symm hna_d
        | exact absurd hb12 hna_d | exact absurd hb12.symm hna_d
        | exact Or.inl hfd12 | exact Or.inl hfd12.symm
        | exact Or.inr (Or.inl hfd12) | exact Or.inr (Or.inl hfd12.symm)
        | exact Or.inr (Or.inr (Or.inl hfd12)) | exact Or.inr (Or.inr (Or.inl hfd12.symm))
        | exact Or.inr (Or.inr (Or.inr hfd12)) | exact Or.inr (Or.inr (Or.inr hfd12.symm))
    -- Core helper once ordered so `f u1 = f u5` and `inNbrsDf c = {u1, u2}`!
    have hordered : ∀ u1 u2 u4 u5 : Fin N,
        IsInducedBowTie G V u1 u2 c u4 u5 → inNbrsDf G V f c = {u1, u2} → f u1 = f u5 → False := by
      intro u1 u2 u4 u5 hbo' hin' hf15
      obtain ⟨hnd', hu1V, hu2V, _, hu4V, hu5V, hu12, hu1c, hu2c, hcu4, hcu5, hu45, hnau14, _, hnau24, _⟩ := id hbo'
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
      obtain ⟨⟨hnu12, hnu1c, hnu14, hnu15⟩, ⟨hnu2c, hnu24, hnu25⟩, ⟨hncu4, hncu5⟩, hnu45, _⟩ := hnd'
      have hNc' : nbrsIn G V c = {u1, u2, u4, u5} := by
        have hsub : ({u1, u2, u4, u5} : Finset (Fin N)) ⊆ nbrsIn G V c := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact (mem_nbrsIn G).mpr ⟨hu1V, hu1c.symm⟩
          · exact (mem_nbrsIn G).mpr ⟨hu2V, hu2c.symm⟩
          · exact (mem_nbrsIn G).mpr ⟨hu4V, hcu4⟩
          · exact (mem_nbrsIn G).mpr ⟨hu5V, hcu5⟩
        have hc4 : ({u1, u2, u4, u5} : Finset (Fin N)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hnu12, hnu14, hnu15]),
              Finset.card_insert_of_notMem (by simp [hnu24, hnu25]),
              Finset.card_insert_of_notMem (by simp [hnu45]), Finset.card_singleton]
        have hd := hreg c hcV; unfold degIn at hd
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      -- `f u1, f u2, f c, f u4` are 4 distinct colors!
      have h12_c : f u2 ≠ f u1 := (heq.1 u1 hu1V u2 hu2V hu12).symm
      have h23_c : f u2 ≠ f c := heq.1 u2 hu2V c hcV hu2c
      have h13_c : f u1 ≠ f c := heq.1 u1 hu1V c hcV hu1c
      have h34_c : f c ≠ f u4 := heq.1 c hcV u4 hu4V hcu4
      have h14_c : f u1 ≠ f u4 := fun h => heq.1 u4 hu4V u5 hu5V hu45 (h.symm.trans hf15)
      have h24_c : f u2 ≠ f u4 := fun h => by
        -- Then `c` only sees 2 colors (`f u1` and `f u2`), missing a 4th color, contradicting `tryLocalMoves_none_spec`!
        have hall_c := (tryLocalMoves_none_spec G (by omega) hOre heq.1 hloc).1 c hcV
        have hsub : (Finset.univ : Finset (Fin 4)).erase (f c) ⊆ {f u1, f u2} := fun col hcol => by
          obtain ⟨z, hzN, rfl⟩ := hall_c col (Finset.mem_erase.mp hcol).1
          rw [hNc'] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
          rcases hzN with rfl | rfl | rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm)
          · exact Finset.mem_insert.mpr (Or.inl hf15.symm)
        have hle := le_trans (Finset.card_le_card hsub) Finset.card_le_two
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle; omega
      -- `IsMutualPair G V f u2 c`:
      have hmut2c : IsMutualPair G V f u2 c := by
        have hpt_2c : PointsTo G V f u2 c :=
          (Finset.mem_filter.mp (show u2 ∈ inNbrsDf G V f c by rw [hin']; simp)).2
        refine ⟨hpt_2c, ⟨hcV, hu2V, hu2c.symm, fun x hx hfx => ?_⟩⟩
        rw [hNc'] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact absurd hfx.symm h12_c
        · rfl
        · exact absurd hfx.symm h24_c
        · exact absurd (hfx.symm.trans hf15.symm) h12_c
      -- `u4 → u5` (since `u4 ∉ inNbrsDf c`, so `f c` is duplicated at `u4`, and `f u5 = f u1 ≠ f c`!)
      have hpt_45 : PointsTo G V f u4 u5 := by
        have hu4_not_c : ¬ PointsTo G V f u4 c := fun hp => by
          have hm : u4 ∈ ({u1, u2} : Finset (Fin N)) := hin' ▸ Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hu4V, hcu4⟩, hp⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl; exact hnu14 rfl; exact hnu24 rfl
        obtain ⟨d1, d2, _, _, _, hfd12, hdiff4, _⟩ := hdup u4 hu4V
        have hc_in_d : c ∈ ({d1, d2} : Finset (Fin N)) := hdiff4 ▸ Finset.mem_sdiff.mpr
          ⟨(mem_nbrsIn G).mpr ⟨hcV, hcu4.symm⟩, fun ho => hu4_not_c (Finset.mem_filter.mp ho).2⟩
        have hfc_d1 : f c = f d1 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in_d; rcases hc_in_d with rfl | rfl; rfl; exact hfd12.symm
        by_contra hnot
        have hu5_in_d : u5 ∈ ({d1, d2} : Finset (Fin N)) := hdiff4 ▸ Finset.mem_sdiff.mpr
          ⟨(mem_nbrsIn G).mpr ⟨hu5V, hu45⟩, fun ho => hnot (Finset.mem_filter.mp ho).2⟩
        have hfu5_d1 : f u5 = f d1 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hu5_in_d; rcases hu5_in_d with rfl | rfl; rfl; exact hfd12.symm
        exact h13_c (hf15.trans (hfu5_d1.trans hfc_d1.symm))
      -- Let `v6` be the OTHER vertex of `inNbrsDf G V f u5` (`≠ u4`)!
      have hu4_in5 : u4 ∈ inNbrsDf G V f u5 := Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hu4V, hu45.symm⟩, hpt_45⟩
      obtain ⟨v6, hv6_er⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hu4_in5, (hdeg u5 hu5V).2]; omega : 0 < ((inNbrsDf G V f u5).erase u4).card)
      have ⟨hv6_ne4, hv6_in5⟩ := Finset.mem_erase.mp hv6_er
      have hv6V : v6 ∈ V := ((mem_nbrsIn G).mp (Finset.mem_filter.mp hv6_in5).1).1
      have hv56 : G.Adj u5 v6 := ((mem_nbrsIn G).mp (Finset.mem_filter.mp hv6_in5).1).2
      have hv46 : G.Adj u4 v6 := (hcl_in u5 hu5V).1 u4 (Finset.mem_insert_of_mem hu4_in5) v6 (Finset.mem_insert_of_mem hv6_in5) hv6_ne4.symm
      have hv6_not5 : v6 ∉ ({u1, u2, c, u4, u5} : Finset (Fin N)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => hnau14 (h ▸ hv46.symm), fun h => hnau24 (h ▸ hv46.symm), fun h => ?_, hv6_ne4, (G.ne_of_adj hv56).symm⟩
        -- If `v6 = c`, then `c → u5`, contradicting `f u1 = f u5` at `c`!
        subst h
        exact hnu15 ((Finset.mem_filter.mp hv6_in5).2.2.2.2 u1 ((mem_nbrsIn G).mpr ⟨hu1V, hu1c.symm⟩) hf15)
      -- `f v6 ∉ {f u4, f u5}` ⇒ `f v6 = f c ∨ f v6 = f u2`!
      have hfv6_or : f v6 = f c ∨ f v6 = f u2 := by
        have hne4 : f v6 ≠ f u4 := (heq.1 u4 hu4V v6 hv6V hv46).symm
        have hne1 : f v6 ≠ f u1 := fun h => heq.1 u5 hu5V v6 hv6V hv56 (hf15.symm.trans h.symm)
        by_cases h : f v6 = f c
        · exact Or.inl h
        · exact Or.inr (fourthColor h12_c.symm h13_c h14_c h23_c h24_c h34_c hne1 h hne4)
      rcases hfv6_or with hf6c | hf62
      · exact hbow_c3 f u1 u2 c u4 u5 v6 heq (trialSwaps_none_mono G (by omega) hnone) hbo'
          hv6V hv6_not5 hv46 hv56 hmut2c hf15 hf6c.symm h12_c h23_c h24_c h13_c h14_c h34_c
      · -- Switch `u2 ↔ c`: `f1 := swapColors f u2 c` has `trialSwaps depth 2 = none` and `f1 c = f1 v6 = f u2`!
        set f1 := swapColors f u2 c
        have hf1_none : trialSwaps G V 4 2 f1 = none := trialSwaps_none_step G hnone hmut2c
        have hf1_eq := (swapColors_mutual_equal G heq hmut2c).1
        have hf1_mut : IsMutualPair G V f1 u2 c := isMutualPair_swapColors G heq.1 hmut2c
        have hv6_ne2 : v6 ≠ u2 := fun h => hv6_not5 (by simp [h])
        have hv6_nec : v6 ≠ c := fun h => hv6_not5 (by simp [h])
        have hf1_u1 : f1 u1 = f u1 := by unfold f1 swapColors; rw [Function.update_of_ne hnu1c, Function.update_of_ne hnu12]
        have hf1_u2 : f1 u2 = f c := by unfold f1 swapColors; rw [Function.update_of_ne hnu2c, Function.update_self]
        have hf1_c : f1 c = f u2 := by unfold f1 swapColors; rw [Function.update_self]
        have hf1_u4 : f1 u4 = f u4 := by unfold f1 swapColors; rw [Function.update_of_ne (Ne.symm hncu4), Function.update_of_ne (Ne.symm hnu24)]
        have hf1_u5 : f1 u5 = f u5 := by unfold f1 swapColors; rw [Function.update_of_ne (Ne.symm hncu5), Function.update_of_ne (Ne.symm hnu25)]
        have hf1_v6 : f1 v6 = f u2 := by unfold f1 swapColors; rw [Function.update_of_ne hv6_nec, Function.update_of_ne hv6_ne2]; exact hf62
        exact hbow_c3 f1 u1 u2 c u4 u5 v6 hf1_eq hf1_none hbo' hv6V hv6_not5 hv46 hv56 hf1_mut
          (by rw [hf1_u1, hf1_u5]; exact hf15) (by rw [hf1_c, hf1_v6])
          (by rw [hf1_u2, hf1_u1]; exact h13_c.symm) (by rw [hf1_u2, hf1_c]; exact h23_c.symm)
          (by rw [hf1_u2, hf1_u4]; exact h34_c) (by rw [hf1_u1, hf1_c]; exact h12_c.symm)
          (by rw [hf1_u1, hf1_u4]; exact h14_c) (by rw [hf1_c, hf1_u4]; exact h24_c)
    -- Dispatch all 4 possible pairings of the duplicated color at `c`!
    rcases hdup_sides with h | h | h | h
    · exact hordered a1 a2 b1 b2 hbo hin_eq h
    · refine hordered a1 a2 b2 b1 ?_ hin_eq h
      refine ⟨?_, ha1V, ha2V, hcV, hb2V, hb1V, ha12, ha1c, ha2c, hcb2, hcb1, hb12.symm, hna12, hna11, hna22, hna21⟩
      simp [hna1a2, hna1c, hna1b1, hna1b2, hna2c, hna2b1, hna2b2, hncb1, hncb2, Ne.symm hnb1b2]
    · refine hordered a2 a1 b1 b2 ?_ (hin_eq.trans (reversePair a1 a2)) h
      refine ⟨?_, ha2V, ha1V, hcV, hb1V, hb2V, ha12.symm, ha2c, ha1c, hcb1, hcb2, hb12, hna21, hna22, hna11, hna12⟩
      simp [Ne.symm hna1a2, hna1c, hna1b1, hna1b2, hna2c, hna2b1, hna2b2, hncb1, hncb2, hnb1b2]
    · refine hordered a2 a1 b2 b1 ?_ (hin_eq.trans (reversePair a1 a2)) h
      refine ⟨?_, ha2V, ha1V, hcV, hb2V, hb1V, ha12.symm, ha2c, ha1c, hcb2, hcb1, hb12.symm, hna22, hna21, hna12, hna11⟩
      simp [Ne.symm hna1a2, hna1c, hna1b1, hna1b2, hna2c, hna2b1, hna2b2, hncb1, hncb2, Ne.symm hnb1b2]
  -- Determine whether `inNbrsDf G V f v3` is `{v1, v2}` or `{v4, v5}`!
  obtain ⟨hnd, hv1V, hv2V, hv3V, hv4V, hv5V, h12, h13, h23, h34, h35, h45, hna14, hna15, hna24, hna25⟩ := id hbow
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hn12, hn13, hn14, hn15⟩, ⟨hn23, hn24, hn25⟩, ⟨hn34, hn35⟩, hn45, _⟩ := hnd
  have hNv3 : nbrsIn G V v3 = {v1, v2, v4, v5} := by
    have hsub : ({v1, v2, v4, v5} : Finset (Fin N)) ⊆ nbrsIn G V v3 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (mem_nbrsIn G).mpr ⟨hv1V, h13.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hv2V, h23.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hv4V, h34⟩
      · exact (mem_nbrsIn G).mpr ⟨hv5V, h35⟩
    have hc4 : ({v1, v2, v4, v5} : Finset (Fin N)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hn12, hn14, hn15]),
          Finset.card_insert_of_notMem (by simp [hn24, hn25]),
          Finset.card_insert_of_notMem (by simp [hn45]), Finset.card_singleton]
    have hd := hreg v3 hv3V; unfold degIn at hd
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp (hdeg v3 hv3V).2
  have hpIn : p ∈ inNbrsDf G V f v3 := by rw [hpq_eq]; simp
  have hqIn : q ∈ inNbrsDf G V f v3 := by rw [hpq_eq]; simp
  have hpN : p ∈ ({v1, v2, v4, v5} : Finset (Fin N)) := by
    rw [← hNv3]
    exact (Finset.mem_filter.mp hpIn).1
  have hqN : q ∈ ({v1, v2, v4, v5} : Finset (Fin N)) := by
    rw [← hNv3]
    exact (Finset.mem_filter.mp hqIn).1
  have hadj_pq : G.Adj p q := (hcl_in v3 hv3V).1 p (Finset.mem_insert_of_mem hpIn)
    q (Finset.mem_insert_of_mem hqIn) hpq
  have hbow_rev : IsInducedBowTie G V v4 v5 v3 v1 v2 := by
    refine ⟨?_, hv4V, hv5V, hv3V, hv1V, hv2V, h45, h34.symm, h35.symm, h13.symm, h23.symm, h12,
      fun h => hna14 h.symm, fun h => hna24 h.symm, fun h => hna15 h.symm, fun h => hna25 h.symm⟩
    simp [hn12, hn45,
      Ne.symm hn13, Ne.symm hn14, Ne.symm hn15, Ne.symm hn23, Ne.symm hn24, Ne.symm hn25, Ne.symm hn34, Ne.symm hn35]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpN hqN
  rcases hpN with hp | hp | hp | hp <;> subst p <;>
    rcases hqN with hq | hq | hq | hq <;> subst q
  all_goals first
    | exact absurd rfl hpq
    | exact absurd hadj_pq hna14 | exact absurd hadj_pq hna15 | exact absurd hadj_pq hna24 | exact absurd hadj_pq hna25
    | exact absurd hadj_pq.symm hna14 | exact absurd hadj_pq.symm hna15 | exact absurd hadj_pq.symm hna24 | exact absurd hadj_pq.symm hna25
    | exact hsym v1 v2 v3 v4 v5 hbow hpq_eq
    | exact hsym v1 v2 v3 v4 v5 hbow (hpq_eq.trans (reversePair v2 v1))
    | exact hsym v4 v5 v3 v1 v2 hbow_rev hpq_eq
    | exact hsym v4 v5 v3 v1 v2 hbow_rev (hpq_eq.trans (reversePair v5 v4))

set_option maxHeartbeats 2400000 in
/-- **Lemma 9.9 (`lem:bow`, Part 2)**: In the 4-color regular `K_4`-free case with `V.Nonempty` and
`trialSwaps G V 4 3 f = none`, a 6-vertex path square MUST exist in `G[V]`! -/
theorem exists_pathSquare6_r4 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {f : Fin N → Fin 4}
    (hOre : HasOreOn G V 8) (heq : IsEqualOn G V 4 f)
    (hKfree : ∀ K ⊆ V, K.card = 4 → ¬ IsCliqueIn G K)
    (hVne : V.Nonempty) (hnone : trialSwaps G V 4 3 f = none) :
    ∃ a b c d e z : Fin N, IsPathSquare G V [a, b, c, d, e, z] := by
  by_contra hno6
  have hloc := trialSwaps_none_local G hnone
  obtain ⟨hreg, hdeg, hcl_in, hdup⟩ := regular_of_Kfree_no_local G (by omega) hOre heq.1 hKfree hloc
  have hnobow := no_induced_bow_tie_r4 G hOre heq hKfree hnone
  have hnoK4 : ∀ a b c d : Fin N, a ∈ V → b ∈ V → c ∈ V → d ∈ V →
      G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → ¬ G.Adj c d := fun a b c d ha hb hc hd hab hac had hbc hbd hcd => by
    refine hKfree {a, b, c, d} (Finset.insert_subset ha (Finset.insert_subset hb (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd))))
      (by rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hab, G.ne_of_adj hac, G.ne_of_adj had]),
              Finset.card_insert_of_notMem (by simp [G.ne_of_adj hbc, G.ne_of_adj hbd]),
              Finset.card_insert_of_notMem (by simp [G.ne_of_adj hcd]), Finset.card_singleton]) ?_
    intro u hu v hv huv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl huv | assumption | exact SimpleGraph.Adj.symm (by assumption)
  -- Helper: given a 4-vertex path square `[w1, w2, w3, w4]` AND no 5-vertex path square, derive a bow tie → `False`!
  -- And given a 5-vertex path square `[w1, w2, w3, w4, w5]` AND no 6-vertex path square, derive a bow tie → `False`!
  have hno_diamond_step : ∀ (w1 w2 w3 w4 : Fin N) (extra : Option (Fin N)),
      [w1, w2, w3, w4].Nodup → w1 ∈ V → w2 ∈ V → w3 ∈ V → w4 ∈ V →
      G.Adj w1 w2 → G.Adj w1 w3 → G.Adj w2 w3 → G.Adj w2 w4 → G.Adj w3 w4 →
      (∀ w5, extra = some w5 → w5 ∈ V ∧ w5 ∉ ({w1, w2, w3, w4} : Finset (Fin N)) ∧ G.Adj w3 w5 ∧ G.Adj w4 w5) →
      (∀ u ∈ V, u ∉ ({w1, w2, w3, w4} : Finset (Fin N)) → (∀ w5, extra = some w5 → u ≠ w5) →
        G.Adj u w1 → ¬ G.Adj u w2 ∧ ¬ G.Adj u w3) → False := by
    intro w1 w2 w3 w4 extra hnd hw1 hw2 hw3 hw4 h12 h13 h23 h24 h34 hextra hmax
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨hn12, hn13, hn14⟩, ⟨hn23, hn24⟩, hn34, _⟩ := hnd
    have hna14' : ¬ G.Adj w1 w4 := fun h14 => hnoK4 w1 w2 w3 w4 hw1 hw2 hw3 hw4 h12 h13 h14 h23 h24 h34
    -- If `extra = some w5`, prove `¬ G.Adj w1 w5` (by the 4-cycle rim argument around `w3`!)!
    have hna15 : ∀ w5, extra = some w5 → ¬ G.Adj w1 w5 := by
      intro w5 he5 h15
      obtain ⟨hw5, hw5Not, h35, h45⟩ := hextra w5 he5
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw5Not
      obtain ⟨hn51, hn52, _, hn54⟩ := hw5Not
      have hna25 : ¬ G.Adj w2 w5 := fun h25 => hnoK4 w2 w3 w4 w5 hw2 hw3 hw4 hw5 h23 h24 h25 h34 h35 h45
      have hNw3 : nbrsIn G V w3 = {w1, w2, w4, w5} := by
        have hsub : ({w1, w2, w4, w5} : Finset (Fin N)) ⊆ nbrsIn G V w3 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact (mem_nbrsIn G).mpr ⟨hw1, h13.symm⟩
          · exact (mem_nbrsIn G).mpr ⟨hw2, h23.symm⟩
          · exact (mem_nbrsIn G).mpr ⟨hw4, h34⟩
          · exact (mem_nbrsIn G).mpr ⟨hw5, h35⟩
        have hc4 : ({w1, w2, w4, w5} : Finset (Fin N)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hn12, hn14, Ne.symm hn51]),
              Finset.card_insert_of_notMem (by simp [hn24, Ne.symm hn52]),
              Finset.card_insert_of_notMem (by simp [Ne.symm hn54]), Finset.card_singleton]
        have hd := hreg w3 hw3; unfold degIn at hd
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      obtain ⟨d1, d2, hd12, hd1N, hd2N, hfd12, _, _⟩ := hdup w3 hw3
      have hna_d : ¬ G.Adj d1 d2 := fun h => heq.1 d1 ((mem_nbrsIn G).mp hd1N).1 d2 ((mem_nbrsIn G).mp hd2N).1 h hfd12
      rw [hNw3] at hd1N hd2N; simp only [Finset.mem_insert, Finset.mem_singleton] at hd1N hd2N
      have hor_opp : f w1 = f w4 ∨ f w2 = f w5 := by
        rcases hd1N with h | h | h | h <;> subst d1 <;>
          rcases hd2N with h | h | h | h <;> subst d2
        all_goals first
          | exact absurd rfl hd12
          | exact absurd h12 hna_d | exact absurd h12.symm hna_d
          | exact absurd h15 hna_d | exact absurd h15.symm hna_d | exact absurd h24 hna_d | exact absurd h24.symm hna_d
          | exact absurd h45 hna_d | exact absurd h45.symm hna_d
          | exact Or.inl hfd12 | exact Or.inl hfd12.symm | exact Or.inr hfd12 | exact Or.inr hfd12.symm
      -- If `f w1 = f w4`, then `w2` and `w5` both see `w1, w4` (duplicated color!) so both point to `w3`, forcing `G.Adj w2 w5`!
      -- Symmetrically if `f w2 = f w5`, then `w1` and `w4` both point to `w3`, forcing `G.Adj w1 w4`!
      have hpt_from_dup' : ∀ (p q1 q2 : Fin N), p ∈ V → q1 ∈ V → q2 ∈ V → q1 ≠ q2 →
          G.Adj p w3 → G.Adj p q1 → G.Adj p q2 → f q1 = f q2 → f q1 ≠ f w3 → PointsTo G V f p w3 := by
        intro p q1 q2 hpV hq1V hq2V hq12 hpw3 hpq1 hpq2 hfq12 hfq1_w3
        obtain ⟨a, b, _, _, _, hfab, hpdiff, _⟩ := hdup p hpV
        have hq1_no : q1 ∈ ({a, b} : Finset (Fin N)) := hpdiff ▸ Finset.mem_sdiff.mpr
          ⟨(mem_nbrsIn G).mpr ⟨hq1V, hpq1⟩, fun ho => hq12 ((Finset.mem_filter.mp ho).2.2.2.2 q2 ((mem_nbrsIn G).mpr ⟨hq2V, hpq2⟩) hfq12.symm).symm⟩
        have hfa : f q1 = f a := by simp only [Finset.mem_insert, Finset.mem_singleton] at hq1_no; rcases hq1_no with rfl | rfl; rfl; exact hfab.symm
        by_contra hnot
        have hw3_no : w3 ∈ ({a, b} : Finset (Fin N)) := hpdiff ▸ Finset.mem_sdiff.mpr
          ⟨(mem_nbrsIn G).mpr ⟨hw3, hpw3⟩, fun ho => hnot (Finset.mem_filter.mp ho).2⟩
        have hfw3 : f w3 = f a := by simp only [Finset.mem_insert, Finset.mem_singleton] at hw3_no; rcases hw3_no with rfl | rfl; rfl; exact hfab.symm
        exact hfq1_w3 (hfa.trans hfw3.symm)
      rcases hor_opp with h14eq | h25eq
      · have hp2 : PointsTo G V f w2 w3 := hpt_from_dup' w2 w1 w4 hw2 hw1 hw4 hn14 h23 h12.symm h24 h14eq (heq.1 w1 hw1 w3 hw3 h13)
        have hp5 : PointsTo G V f w5 w3 := hpt_from_dup' w5 w1 w4 hw5 hw1 hw4 hn14 h35.symm h15.symm h45.symm h14eq (heq.1 w1 hw1 w3 hw3 h13)
        exact hna25 ((hcl_in w3 hw3).1 w2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hw2, h23.symm⟩, hp2⟩))
          w5 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hw5, h35⟩, hp5⟩)) (Ne.symm hn52))
      · have hp1 : PointsTo G V f w1 w3 := hpt_from_dup' w1 w2 w5 hw1 hw2 hw5 (Ne.symm hn52) h13 h12 h15 h25eq (heq.1 w2 hw2 w3 hw3 h23)
        have hp4 : PointsTo G V f w4 w3 := hpt_from_dup' w4 w2 w5 hw4 hw2 hw5 (Ne.symm hn52) h34.symm h24.symm h45 h25eq (heq.1 w2 hw2 w3 hw3 h23)
        exact hna14' ((hcl_in w3 hw3).1 w1 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hw1, h13.symm⟩, hp1⟩))
          w4 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hw4, h34⟩, hp4⟩)) hn14)
    -- `w1` has at most 1 out-neighbor in the triangle `{w2, w3, w4}` (by `overlap_outside_bounds`!),
    -- and `outDeg w1 = 2`, so `w1` has an out-neighbor `u ∉ {w2, w3, w4}`!
    have htri_234_cl : IsCliqueIn G ({w2, w3, w4} : Finset (Fin N)) := by
      intro x hx y hy hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy | assumption | exact SimpleGraph.Adj.symm (by assumption)
    have htri_234_c : ({w2, w3, w4} : Finset (Fin N)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hn23, hn24]), Finset.card_insert_of_notMem (by simp [hn34]), Finset.card_singleton]
    have hout1 := (overlap_outside_bounds G (by omega) hOre heq.1 hKfree hloc
      (Finset.insert_subset hw2 (Finset.insert_subset hw3 (Finset.singleton_subset_iff.mpr hw4))) htri_234_c htri_234_cl
      hw1 (by simp [hn12, hn13, hn14])).1
    have hdiff_pos : 0 < (outNbrsDf G V f w1 \ {w2, w3, w4}).card := by
      have := Finset.card_sdiff_add_card_inter (outNbrsDf G V f w1) {w2, w3, w4}
      rw [(hdeg w1 hw1).1] at this; omega
    obtain ⟨u, hu_s⟩ := Finset.card_pos.mp hdiff_pos
    have ⟨huO, huNot234⟩ := Finset.mem_sdiff.mp hu_s
    have hpt_1u : PointsTo G V f w1 u := (Finset.mem_filter.mp huO).2
    have huV : u ∈ V := hpt_1u.2.1; have h1u : G.Adj w1 u := hpt_1u.2.2.1
    have huNot4 : u ∉ ({w1, w2, w3, w4} : Finset (Fin N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huNot234 ⊢
      exact ⟨(G.ne_of_adj h1u).symm, huNot234⟩
    have huNot5 : ∀ w5, extra = some w5 → u ≠ w5 := fun w5 he5 h => hna15 w5 he5 (h ▸ h1u)
    have ⟨hna_u2, hna_u3⟩ := hmax u huV huNot4 huNot5 h1u.symm
    -- Let `v` be the OTHER vertex of `inNbrsDf G V f u` (`≠ w1`)!
    have hw1_inu : w1 ∈ inNbrsDf G V f u := Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hw1, h1u.symm⟩, hpt_1u⟩
    obtain ⟨v, hv_er⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hw1_inu, (hdeg u huV).2]; omega : 0 < ((inNbrsDf G V f u).erase w1).card)
    have ⟨hvw1, hv_inu⟩ := Finset.mem_erase.mp hv_er
    have hvV : v ∈ V := ((mem_nbrsIn G).mp (Finset.mem_filter.mp hv_inu).1).1
    have huv : G.Adj u v := ((mem_nbrsIn G).mp (Finset.mem_filter.mp hv_inu).1).2
    have h1v : G.Adj w1 v := (hcl_in u huV).1 w1 (Finset.mem_insert_of_mem hw1_inu) v (Finset.mem_insert_of_mem hv_inu) hvw1.symm
    have hvNot4 : v ∉ ({w1, w2, w3, w4} : Finset (Fin N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hvw1, fun h => hna_u2 (h ▸ huv), fun h => hna_u3 (h ▸ huv), fun h => hna14' (h ▸ h1v)⟩
    have hvNot5 : ∀ w5, extra = some w5 → v ≠ w5 := fun w5 he5 h => hna15 w5 he5 (h ▸ h1v)
    have ⟨hna_v2, hna_v3⟩ := hmax v hvV hvNot4 hvNot5 h1v.symm
    -- Therefore `IsInducedBowTie G V w2 w3 w1 u v`, contradicting `hnobow`!
    refine hnobow w2 w3 w1 u v ⟨?_, hw2, hw3, hw1, huV, hvV, h23, h12.symm, h13.symm, h1u, h1v, huv,
      fun h => hna_u2 h.symm, fun h => hna_v2 h.symm, fun h => hna_u3 h.symm, fun h => hna_v3 h.symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huNot4 hvNot4
    have huv_ne : u ≠ v := G.ne_of_adj huv
    simp [hn23, Ne.symm hn12, Ne.symm hn13, Ne.symm huNot4.1, Ne.symm huNot4.2.1, Ne.symm huNot4.2.2.1,
      Ne.symm hvNot4.1, Ne.symm hvNot4.2.1, Ne.symm hvNot4.2.2.1, huv_ne]
  -- Case 1: Suppose a 5-vertex path square exists! Apply `hno_diamond_step` with `extra = some w5`!
  by_cases hex5 : ∃ w1 w2 w3 w4 w5 : Fin N, IsPathSquare G V [w1, w2, w3, w4, w5]
  · obtain ⟨w1, w2, w3, w4, w5, hnd5, hmem5, ha1, ha2⟩ := hex5
    have hw1 : w1 ∈ V := hmem5 w1 (by simp); have hw2 : w2 ∈ V := hmem5 w2 (by simp)
    have hw3 : w3 ∈ V := hmem5 w3 (by simp); have hw4 : w4 ∈ V := hmem5 w4 (by simp)
    have hw5 : w5 ∈ V := hmem5 w5 (by simp)
    have h12 : G.Adj w1 w2 := ha1 0 (by simp); have h23 : G.Adj w2 w3 := ha1 1 (by simp)
    have h34 : G.Adj w3 w4 := ha1 2 (by simp); have h45 : G.Adj w4 w5 := ha1 3 (by simp)
    have h13 : G.Adj w1 w3 := ha2 0 (by simp); have h24 : G.Adj w2 w4 := ha2 1 (by simp)
    have h35 : G.Adj w3 w5 := ha2 2 (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd5
    obtain ⟨⟨hn12, hn13, hn14, hn15⟩, ⟨hn23, hn24, hn25⟩, ⟨hn34, hn35⟩, hn45, _⟩ := hnd5
    have hNw3 : nbrsIn G V w3 = {w1, w2, w4, w5} := by
      have hsub : ({w1, w2, w4, w5} : Finset (Fin N)) ⊆ nbrsIn G V w3 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (mem_nbrsIn G).mpr ⟨hw1, h13.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨hw2, h23.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨hw4, h34⟩
        · exact (mem_nbrsIn G).mpr ⟨hw5, h35⟩
      have hc4 : ({w1, w2, w4, w5} : Finset (Fin N)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hn12, hn14, hn15]),
            Finset.card_insert_of_notMem (by simp [hn24, hn25]),
            Finset.card_insert_of_notMem (by simp [hn45]), Finset.card_singleton]
      have hd := hreg w3 hw3; unfold degIn at hd
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    refine hno_diamond_step w1 w2 w3 w4 (some w5) (by simp [hn12, hn13, hn14, hn23, hn24, hn34])
      hw1 hw2 hw3 hw4 h12 h13 h23 h24 h34
      (fun _ h => by cases h; exact ⟨hw5, by simp [Ne.symm hn15, Ne.symm hn25, Ne.symm hn35, Ne.symm hn45], h35, h45⟩) ?_
    intro u hu huNot4 huNot5 hu1
    have hu5 : u ≠ w5 := huNot5 w5 rfl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huNot4
    refine ⟨fun hu2 => hno6 ⟨u, w1, w2, w3, w4, w5, ?_, ?_, ?_, ?_⟩, fun hu3 => ?_⟩
    · simp [huNot4.1, huNot4.2.1, huNot4.2.2.1, huNot4.2.2.2, hu5, hn12, hn13, hn14, hn15, hn23, hn24, hn25, hn34, hn35, hn45]
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro i hi
      have hi' : i + 1 < 6 := hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
      · exact hu1
      · exact h12
      · exact h23
      · exact h34
      · exact h45
    · intro i hi
      have hi' : i + 2 < 6 := hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact hu2
      · exact h13
      · exact h24
      · exact h35
    · have hm : u ∈ nbrsIn G V w3 := (mem_nbrsIn G).mpr ⟨hu, hu3.symm⟩
      rw [hNw3] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact huNot4.1 rfl
      · exact huNot4.2.1 rfl
      · exact huNot4.2.2.2 rfl
      · exact hu5 rfl
  -- Case 2: No 5-vertex path square exists! Find a 4-vertex diamond from `overlap_exists_intersecting`!
  obtain ⟨u, huV, v, hvV, hne, hinter⟩ :=
    overlap_exists_intersecting G (by omega) hOre heq hKfree (trialSwaps_none_mono G (by omega) hnone) (show V ⊆ V from fun _ h => h) hVne (fun _ _ _ hy _ => hy)
  set Q1 := cliqueOf G V f u; set Q2 := cliqueOf G V f v
  have hQsub : ∀ w ∈ V, cliqueOf G V f w ⊆ V := fun w hw z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hz'; exact hw; exact ((mem_nbrsIn G).mp (Finset.mem_filter.mp hz').1).1
  have hbnd := overlap_intersecting_bounds G (Q1 := Q1) (Q2 := Q2) (by omega) hOre heq.1 hKfree hloc
    (hQsub u huV) (hcl_in u huV).2 (hcl_in u huV).1 (hQsub v hvV) (hcl_in v hvV).2 (hcl_in v hvV).1 hne hinter
  have hQ1c : Q1.card = 3 := (hcl_in u huV).2
  have hQ2c : Q2.card = 3 := (hcl_in v hvV).2
  have hinter_c : (Q1 ∩ Q2).card = 1 ∨ (Q1 ∩ Q2).card = 2 := by
    omega
  have hex4 : ∃ w1 w2 w3 w4 : Fin N, [w1, w2, w3, w4].Nodup ∧ w1 ∈ V ∧ w2 ∈ V ∧ w3 ∈ V ∧ w4 ∈ V ∧
      G.Adj w1 w2 ∧ G.Adj w1 w3 ∧ G.Adj w2 w3 ∧ G.Adj w2 w4 ∧ G.Adj w3 w4 := by
    rcases hinter_c with hc1 | hc2
    · obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hc1
      have hcI : c ∈ Q1 ∩ Q2 := by rw [hc_eq]; simp
      have ⟨hc1m, hc2m⟩ := Finset.mem_inter.mp hcI
      obtain ⟨a, b, hab, hQ1e⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hc1m, hQ1c] : (Q1.erase c).card = 2)
      obtain ⟨d, e, hde, hQ2e⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hc2m, hQ2c] : (Q2.erase c).card = 2)
      have ha1 : a ∈ Q1 ∧ a ≠ c := by
        have hm : a ∈ Q1.erase c := by rw [hQ1e]; simp
        exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
      have hb1 : b ∈ Q1 ∧ b ≠ c := by
        have hm : b ∈ Q1.erase c := by rw [hQ1e]; simp
        exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
      have hd2 : d ∈ Q2 ∧ d ≠ c := by
        have hm : d ∈ Q2.erase c := by rw [hQ2e]; simp
        exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
      have he2 : e ∈ Q2 ∧ e ≠ c := by
        have hm : e ∈ Q2.erase c := by rw [hQ2e]; simp
        exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
      have hdisj_ab_de : ∀ x ∈ ({a, b} : Finset (Fin N)), ∀ y ∈ ({d, e} : Finset (Fin N)), x ≠ y := fun x hx y hy hxy => by
        subst y
        have hx1 : x ∈ Q1 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact ha1.1; exact hb1.1
        have hx2 : x ∈ Q2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl; exact hd2.1; exact he2.1
        have hxI : x ∈ Q1 ∩ Q2 := Finset.mem_inter.mpr ⟨hx1, hx2⟩
        rw [hc_eq, Finset.mem_singleton] at hxI
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha1.2 hxI
        · exact hb1.2 hxI
      have h12 : G.Adj a b := (hcl_in u huV).1 a ha1.1 b hb1.1 hab
      have h1c : G.Adj a c := (hcl_in u huV).1 a ha1.1 c hc1m ha1.2
      have h2c : G.Adj b c := (hcl_in u huV).1 b hb1.1 c hc1m hb1.2
      have hcd : G.Adj c d := (hcl_in v hvV).1 c hc2m d hd2.1 hd2.2.symm
      have hce : G.Adj c e := (hcl_in v hvV).1 c hc2m e he2.1 he2.2.symm
      have hde_a : G.Adj d e := (hcl_in v hvV).1 d hd2.1 e he2.1 hde
      -- Some cross-edge MUST exist between `{a, b}` and `{d, e}` (else induced bow tie!)!
      by_cases had : G.Adj a d
      · exact ⟨b, a, c, d, by simp [(Ne.symm hab), hb1.2, ha1.2, hdisj_ab_de b (by simp) d (by simp), hdisj_ab_de a (by simp) d (by simp), hd2.2.symm],
          hQsub u huV hb1.1, hQsub u huV ha1.1, hQsub u huV hc1m, hQsub v hvV hd2.1, h12.symm, h2c, h1c, had, hcd⟩
      · by_cases hae : G.Adj a e
        · exact ⟨b, a, c, e, by simp [(Ne.symm hab), hb1.2, ha1.2, hdisj_ab_de b (by simp) e (by simp), hdisj_ab_de a (by simp) e (by simp), he2.2.symm],
            hQsub u huV hb1.1, hQsub u huV ha1.1, hQsub u huV hc1m, hQsub v hvV he2.1, h12.symm, h2c, h1c, hae, hce⟩
        · by_cases hbd : G.Adj b d
          · exact ⟨a, b, c, d, by simp [hab, ha1.2, hb1.2, hdisj_ab_de a (by simp) d (by simp), hdisj_ab_de b (by simp) d (by simp), hd2.2.symm],
              hQsub u huV ha1.1, hQsub u huV hb1.1, hQsub u huV hc1m, hQsub v hvV hd2.1, h12, h1c, h2c, hbd, hcd⟩
          · by_cases hbe : G.Adj b e
            · exact ⟨a, b, c, e, by simp [hab, ha1.2, hb1.2, hdisj_ab_de a (by simp) e (by simp), hdisj_ab_de b (by simp) e (by simp), he2.2.symm],
                hQsub u huV ha1.1, hQsub u huV hb1.1, hQsub u huV hc1m, hQsub v hvV he2.1, h12, h1c, h2c, hbe, hce⟩
            · exfalso; refine hnobow a b c d e ⟨?_, hQsub u huV ha1.1, hQsub u huV hb1.1, hQsub u huV hc1m, hQsub v hvV hd2.1, hQsub v hvV he2.1,
                h12, h1c, h2c, hcd, hce, hde_a, had, hae, hbd, hbe⟩
              simp [hab, ha1.2, hb1.2, hd2.2.symm, he2.2.symm, hde,
                hdisj_ab_de a (by simp) d (by simp), hdisj_ab_de a (by simp) e (by simp),
                hdisj_ab_de b (by simp) d (by simp), hdisj_ab_de b (by simp) e (by simp)]
    · obtain ⟨w2, w3, h23ne, hIeq⟩ := Finset.card_eq_two.mp hc2
      obtain ⟨w1, hw1_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hQ1c, hc2] : (Q1 \ (Q1 ∩ Q2)).card = 1)
      obtain ⟨w4, hw4_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hQ2c, hc2] : (Q2 \ (Q1 ∩ Q2)).card = 1)
      have hw1_s := Finset.mem_sdiff.mp (show w1 ∈ Q1 \ (Q1 ∩ Q2) by rw [hw1_eq]; simp)
      have hw4_s := Finset.mem_sdiff.mp (show w4 ∈ Q2 \ (Q1 ∩ Q2) by rw [hw4_eq]; simp)
      have hw2 : w2 ∈ Q1 ∩ Q2 := by rw [hIeq]; simp
      have hw3 : w3 ∈ Q1 ∩ Q2 := by rw [hIeq]; simp
      have hw2_i := Finset.mem_inter.mp hw2
      have hw3_i := Finset.mem_inter.mp hw3
      have hn12 : w1 ≠ w2 := fun h => hw1_s.2 (h.symm ▸ hw2)
      have hn13 : w1 ≠ w3 := fun h => hw1_s.2 (h.symm ▸ hw3)
      have hn24 : w2 ≠ w4 := fun h => hw4_s.2 (h ▸ hw2)
      have hn34 : w3 ≠ w4 := fun h => hw4_s.2 (h ▸ hw3)
      have hn14 : w1 ≠ w4 := fun h => hw1_s.2 (Finset.mem_inter.mpr ⟨hw1_s.1, h ▸ hw4_s.1⟩)
      exact ⟨w1, w2, w3, w4, by simp [hn12, hn13, hn14, h23ne, hn24, hn34],
        hQsub u huV hw1_s.1, hQsub u huV hw2_i.1, hQsub u huV hw3_i.1, hQsub v hvV hw4_s.1,
        (hcl_in u huV).1 w1 hw1_s.1 w2 hw2_i.1 hn12, (hcl_in u huV).1 w1 hw1_s.1 w3 hw3_i.1 hn13,
        (hcl_in u huV).1 w2 hw2_i.1 w3 hw3_i.1 h23ne, (hcl_in v hvV).1 w2 hw2_i.2 w4 hw4_s.1 hn24,
        (hcl_in v hvV).1 w3 hw3_i.2 w4 hw4_s.1 hn34⟩
  obtain ⟨w1, w2, w3, w4, hnd4, hw1, hw2, hw3, hw4, h12, h13, h23, h24, h34⟩ := hex4
  refine hno_diamond_step w1 w2 w3 w4 none hnd4 hw1 hw2 hw3 hw4 h12 h13 h23 h24 h34 (fun _ h => by cases h) ?_
  intro u hu huNot4 _ hu1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huNot4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
  obtain ⟨⟨hn12, hn13, hn14⟩, ⟨hn23, hn24⟩, hn34, _⟩ := hnd4
  refine ⟨fun hu2 => hex5 ⟨u, w1, w2, w3, w4, ?_, ?_, ?_, ?_⟩, fun hu3 => hex5 ⟨u, w1, w3, w2, w4, ?_, ?_, ?_, ?_⟩⟩
  · simp [huNot4.1, huNot4.2.1, huNot4.2.2.1, huNot4.2.2.2, hn12, hn13, hn14, hn23, hn24, hn34]
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro i hi
    have hi' : i + 1 < 5 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact hu1
    · exact h12
    · exact h23
    · exact h34
  · intro i hi
    have hi' : i + 2 < 5 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact hu2
    · exact h13
    · exact h24
  · simp [huNot4.1, huNot4.2.1, huNot4.2.2.1, huNot4.2.2.2, hn12, hn13, hn14, Ne.symm hn23, hn24, hn34]
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro i hi
    have hi' : i + 1 < 5 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact hu1
    · exact h13
    · exact h23.symm
    · exact h24
  · intro i hi
    have hi' : i + 2 < 5 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact hu3
    · exact h12
    · exact h34

/-- Deterministic search for a 6-vertex path square in `G[V]` (at `Δ ≤ 4`, checks at most `|V| * 4^5` tuples!). -/
def findPathSquare6 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) : Option (Fin N × Fin N × Fin N × Fin N × Fin N × Fin N) :=
  (V.sort (· ≤ ·)).findSome? fun a =>
    ((nbrsIn G V a).sort (· ≤ ·)).findSome? fun b =>
      ((nbrsIn G V b).sort (· ≤ ·)).findSome? fun c =>
        if c ≠ a ∧ G.Adj a c then
          ((nbrsIn G V c).sort (· ≤ ·)).findSome? fun d =>
            if d ≠ a ∧ d ≠ b ∧ G.Adj b d then
              ((nbrsIn G V d).sort (· ≤ ·)).findSome? fun e =>
                if e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ G.Adj c e then
                  ((nbrsIn G V e).sort (· ≤ ·)).findSome? fun z =>
                    if z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d ∧ G.Adj d z then
                      some (a, b, c, d, e, z)
                    else none
                else none
            else none
        else none

lemma findPathSquare6_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} :
    (∀ a b c d e z, findPathSquare6 G V = some (a, b, c, d, e, z) → IsPathSquare G V [a, b, c, d, e, z]) ∧
    (findPathSquare6 G V = none → ∀ a b c d e z, ¬ IsPathSquare G V [a, b, c, d, e, z]) := by
  constructor
  · intro a b c d e z hres
    unfold findPathSquare6 at hres
    obtain ⟨a', ha', h1⟩ := List.exists_of_findSome?_eq_some hres
    obtain ⟨b', hb', h2⟩ := List.exists_of_findSome?_eq_some h1
    obtain ⟨c', hc', h3⟩ := List.exists_of_findSome?_eq_some h2
    by_cases hca : c' ≠ a' ∧ G.Adj a' c'
    · simp only [eq_true hca, ↓reduceIte] at h3
      obtain ⟨d', hd', h4⟩ := List.exists_of_findSome?_eq_some h3
      by_cases hdab : d' ≠ a' ∧ d' ≠ b' ∧ G.Adj b' d'
      · simp only [eq_true hdab, ↓reduceIte] at h4
        obtain ⟨e', he', h5⟩ := List.exists_of_findSome?_eq_some h4
        by_cases heabc : e' ≠ a' ∧ e' ≠ b' ∧ e' ≠ c' ∧ G.Adj c' e'
        · simp only [eq_true heabc, ↓reduceIte] at h5
          obtain ⟨z', hz', h6⟩ := List.exists_of_findSome?_eq_some h5
          by_cases hzabcd : z' ≠ a' ∧ z' ≠ b' ∧ z' ≠ c' ∧ z' ≠ d' ∧ G.Adj d' z'
          · simp only [eq_true hzabcd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h6
            rcases h6 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            have haV := (Finset.mem_sort (· ≤ ·)).mp ha'
            have hbN := (mem_nbrsIn G).mp ((Finset.mem_sort (· ≤ ·)).mp hb')
            have hcN := (mem_nbrsIn G).mp ((Finset.mem_sort (· ≤ ·)).mp hc')
            have hdN := (mem_nbrsIn G).mp ((Finset.mem_sort (· ≤ ·)).mp hd')
            have heN := (mem_nbrsIn G).mp ((Finset.mem_sort (· ≤ ·)).mp he')
            have hzN := (mem_nbrsIn G).mp ((Finset.mem_sort (· ≤ ·)).mp hz')
            refine ⟨by simp [G.ne_of_adj hbN.2, Ne.symm hca.1, Ne.symm hdab.1, Ne.symm heabc.1, Ne.symm hzabcd.1,
              G.ne_of_adj hcN.2, Ne.symm hdab.2.1, Ne.symm heabc.2.1, Ne.symm hzabcd.2.1,
              G.ne_of_adj hdN.2, Ne.symm heabc.2.2.1, Ne.symm hzabcd.2.2.1,
              G.ne_of_adj heN.2, Ne.symm hzabcd.2.2.2.1, G.ne_of_adj hzN.2], ?_, ?_, ?_⟩
            · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
              · exact haV
              · exact hbN.1
              · exact hcN.1
              · exact hdN.1
              · exact heN.1
              · exact hzN.1
            · intro i hi
              have hi' : i + 1 < 6 := hi
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
              · exact hbN.2
              · exact hcN.2
              · exact hdN.2
              · exact heN.2
              · exact hzN.2
            · intro i hi
              have hi' : i + 2 < 6 := hi
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
              · exact hca.2
              · exact hdab.2.2
              · exact heabc.2.2.2
              · exact hzabcd.2.2.2.2
          · simp only [eq_false hzabcd, ↓reduceIte] at h6; cases h6
        · simp only [eq_false heabc, ↓reduceIte] at h5; cases h5
      · simp only [eq_false hdab, ↓reduceIte] at h4; cases h4
    · simp only [eq_false hca, ↓reduceIte] at h3; cases h3
  · intro hnone a b c d e z ⟨hnd, hmem, ha1, ha2⟩
    unfold findPathSquare6 at hnone
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨_, hac, had, hae, haz⟩, ⟨_, hbd, hbe, hbz⟩, ⟨_, hce, hcz⟩, ⟨_, hdz⟩, _, _⟩ := hnd
    have h1 := List.findSome?_eq_none_iff.mp hnone a ((Finset.mem_sort (· ≤ ·)).mpr (hmem a (by simp)))
    have h2 := List.findSome?_eq_none_iff.mp h1 b ((Finset.mem_sort (· ≤ ·)).mpr ((mem_nbrsIn G).mpr ⟨hmem b (by simp), ha1 0 (by simp)⟩))
    have h3 := List.findSome?_eq_none_iff.mp h2 c ((Finset.mem_sort (· ≤ ·)).mpr ((mem_nbrsIn G).mpr ⟨hmem c (by simp), ha1 1 (by simp)⟩))
    rw [ite_eq_left (show c ≠ a ∧ G.Adj a c from ⟨(Ne.symm hac), ha2 0 (by simp)⟩)] at h3
    have h4 := List.findSome?_eq_none_iff.mp h3 d ((Finset.mem_sort (· ≤ ·)).mpr ((mem_nbrsIn G).mpr ⟨hmem d (by simp), ha1 2 (by simp)⟩))
    rw [ite_eq_left (show d ≠ a ∧ d ≠ b ∧ G.Adj b d from ⟨(Ne.symm had), (Ne.symm hbd), ha2 1 (by simp)⟩)] at h4
    have h5 := List.findSome?_eq_none_iff.mp h4 e ((Finset.mem_sort (· ≤ ·)).mpr ((mem_nbrsIn G).mpr ⟨hmem e (by simp), ha1 3 (by simp)⟩))
    rw [ite_eq_left (show e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ G.Adj c e from ⟨(Ne.symm hae), (Ne.symm hbe), (Ne.symm hce), ha2 2 (by simp)⟩)] at h5
    have h6 := List.findSome?_eq_none_iff.mp h5 z ((Finset.mem_sort (· ≤ ·)).mpr ((mem_nbrsIn G).mpr ⟨hmem z (by simp), ha1 4 (by simp)⟩))
    rw [ite_eq_left (show z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d ∧ G.Adj d z from ⟨(Ne.symm haz), (Ne.symm hbz), (Ne.symm hcz), (Ne.symm hdz), ha2 3 (by simp)⟩)] at h6
    cases h6

/-- Rotate the 3-cycle `[a, b, c]` or 4-cycle `[a, b, d, c]` to separate `f a` and `f z` (`lem:square`)! -/
def separateSquareEnds (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (f : Fin N → Fin 4) (a b c d : Fin N) (z : Fin N) : Fin N → Fin 4 :=
  if f a ≠ f z then f
  else
    let f3 := Function.update (Function.update (Function.update f a (f b)) b (f c)) c (f a)
    if decide (IsProperOn G V 4 f3) then f3
    else Function.update (Function.update (Function.update (Function.update f a (f b)) b (f d)) d (f c)) c (f a)

set_option maxHeartbeats 2400000 in
lemma separateSquareEnds_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {f : Fin N → Fin 4} {a b c d e z : Fin N}
    (hOre : HasOreOn G V 8) (heq : IsEqualOn G V 4 f)
    (hKfree : ∀ K ⊆ V, K.card = 4 → ¬ IsCliqueIn G K)
    (hloc : tryLocalMoves G V 4 f = none)
    (hsq : IsPathSquare G V [a, b, c, d, e, z]) :
    let f' := separateSquareEnds G V f a b c d z
    IsEqualOn G V 4 f' ∧ f' a ≠ f' z := by
  unfold separateSquareEnds
  by_cases hne : f a ≠ f z
  · rw [ite_eq_left hne]
    exact ⟨heq, hne⟩
  · rw [ite_eq_right hne]
    push Not at hne
    obtain ⟨hreg, _, hcl_in, hdup⟩ := regular_of_Kfree_no_local G (by omega) hOre heq.1 hKfree hloc
    obtain ⟨hnd, hmem, ha1, ha2⟩ := hsq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨hab, hac, had, hae, haz⟩, ⟨hbc, hbd, hbe, hbz⟩, ⟨hcd, hce, hcz⟩, ⟨hde, hdz⟩, hez, _⟩ := hnd
    have haV : a ∈ V := hmem a (by simp); have hbV : b ∈ V := hmem b (by simp)
    have hcV : c ∈ V := hmem c (by simp); have hdV : d ∈ V := hmem d (by simp)
    have heV : e ∈ V := hmem e (by simp); have hzV : z ∈ V := hmem z (by simp)
    have hab_a : G.Adj a b := ha1 0 (by simp); have hbc_a : G.Adj b c := ha1 1 (by simp)
    have hcd_a : G.Adj c d := ha1 2 (by simp); have hde_a : G.Adj d e := ha1 3 (by simp)
    have hez_a : G.Adj e z := ha1 4 (by simp)
    have hac_a : G.Adj a c := ha2 0 (by simp); have hbd_a : G.Adj b d := ha2 1 (by simp)
    have hce_a : G.Adj c e := ha2 2 (by simp); have hdz_a : G.Adj d z := ha2 3 (by simp)
    -- `f a, f b, f c, f d` are ALL 4 DISTINCT COLORS of `Fin 4`, and `f e = f b`!
    have hfab : f a ≠ f b := heq.1 a haV b hbV hab_a
    have hfac : f a ≠ f c := heq.1 a haV c hcV hac_a
    have hfbc : f b ≠ f c := heq.1 b hbV c hcV hbc_a
    have hfbd : f b ≠ f d := heq.1 b hbV d hdV hbd_a
    have hfcd : f c ≠ f d := heq.1 c hcV d hdV hcd_a
    have hfad : f a ≠ f d := hne.symm ▸ (heq.1 d hdV z hzV hdz_a).symm
    have hfeb : f e = f b := by
      have hf1 : f e ≠ f a := hne.symm ▸ heq.1 e heV z hzV hez_a
      have hf2 : f e ≠ f c := (heq.1 c hcV e heV hce_a).symm
      have hf3 : f e ≠ f d := (heq.1 d hdV e heV hde_a).symm
      exact fourthColor hfab hfac hfad hfbc hfbd hfcd hf1 hf2 hf3
    -- `nbrsIn c = {a, b, d, e}` ⇒ `c → a` and `c → d`! `nbrsIn d = {b, c, e, z}` ⇒ `d → c`!
    have hNc : nbrsIn G V c = {a, b, d, e} := by
      have hsub : ({a, b, d, e} : Finset (Fin N)) ⊆ nbrsIn G V c := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (mem_nbrsIn G).mpr ⟨haV, hac_a.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨hbV, hbc_a.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨hdV, hcd_a⟩
        · exact (mem_nbrsIn G).mpr ⟨heV, hce_a⟩
      have hc4 : ({a, b, d, e} : Finset (Fin N)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, had, hae]),
            Finset.card_insert_of_notMem (by simp [hbd, hbe]),
            Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
      have hd := hreg c hcV; unfold degIn at hd
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hNd : nbrsIn G V d = {b, c, e, z} := by
      have hsub : ({b, c, e, z} : Finset (Fin N)) ⊆ nbrsIn G V d := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (mem_nbrsIn G).mpr ⟨hbV, hbd_a.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨hcV, hcd_a.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨heV, hde_a⟩
        · exact (mem_nbrsIn G).mpr ⟨hzV, hdz_a⟩
      have hc4 : ({b, c, e, z} : Finset (Fin N)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hbc, hbe, hbz]),
            Finset.card_insert_of_notMem (by simp [hce, hcz]),
            Finset.card_insert_of_notMem (by simp [hez]), Finset.card_singleton]
      have hd := hreg d hdV; unfold degIn at hd
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hpt_ca : PointsTo G V f c a := ⟨hcV, haV, hac_a.symm, fun x hx hfx => by
      rw [hNc] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hfx.symm hfab
      · exact absurd hfx.symm hfad
      · exact absurd (hfeb ▸ hfx.symm) hfab⟩
    have hpt_dc : PointsTo G V f d c := ⟨hdV, hcV, hcd_a.symm, fun x hx hfx => by
      rw [hNd] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact absurd hfx hfbc
      · rfl
      · exact absurd (hfeb ▸ hfx) hfbc
      · exact absurd (hne.symm ▸ hfx) hfac⟩
    -- Helper: rotating a directed cycle of `3` or `4` vertices with distinct colors preserves counts and propriety!
    have hcc_perm3 : ∀ (f3 : Fin N → Fin 4),
        f3 = Function.update (Function.update (Function.update f a (f b)) b (f c)) c (f a) →
        ∀ j : Fin 4, (colorClassOn V f3 j).card = (colorClassOn V f j).card := by
      intro f3 hf3 j
      have hsub3 : ({a, b, c} : Finset (Fin N)) ⊆ V := Finset.insert_subset haV (Finset.insert_subset hbV (Finset.singleton_subset_iff.mpr hcV))
      have hsp : ∀ colFn : Fin N → Fin 4, (colorClassOn V colFn j).card =
          (colorClassOn (V \ {a, b, c}) colFn j).card + (colorClassOn {a, b, c} colFn j).card := fun colFn => classCardSplit hsub3 colFn j
      have hout : colorClassOn (V \ {a, b, c}) f3 j = colorClassOn (V \ {a, b, c}) f j := by
        ext u; simp only [colorClassOn, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨⟨huV, h1, h2, h3⟩, h⟩; refine ⟨⟨huV, h1, h2, h3⟩, ?_⟩
          rw [hf3, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1] at h; exact h
        · rintro ⟨⟨huV, h1, h2, h3⟩, h⟩; refine ⟨⟨huV, h1, h2, h3⟩, ?_⟩
          rw [hf3, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]; exact h
      have hf3a : f3 a = f b := by rw [hf3, Function.update_of_ne hac, Function.update_of_ne hab, Function.update_self]
      have hf3b : f3 b = f c := by rw [hf3, Function.update_of_ne hbc, Function.update_self]
      have hf3c : f3 c = f a := by rw [hf3, Function.update_self]
      have hin : (colorClassOn {a, b, c} f3 j).card = (colorClassOn {a, b, c} f j).card := by
        unfold colorClassOn
        simp only [Finset.card_filter, Finset.sum_insert (show a ∉ ({b, c} : Finset (Fin N)) by simp [hab, hac]),
          Finset.sum_insert (show b ∉ ({c} : Finset (Fin N)) by simp [hbc]),
          Finset.sum_singleton, hf3a, hf3b, hf3c]
        ac_rfl
      rw [hsp f3, hsp f, hout, hin]
    set f3 := Function.update (Function.update (Function.update f a (f b)) b (f c)) c (f a)
    by_cases hp3 : IsProperOn G V 4 f3
    · simp only [decide_eq_true hp3, ↓reduceIte]
      refine ⟨⟨hp3, fun i j => by rw [hcc_perm3 f3 rfl i, hcc_perm3 f3 rfl j]; exact heq.2 i j⟩, ?_⟩
      have hf3a : f3 a = f b := by unfold f3; rw [Function.update_of_ne hac, Function.update_of_ne hab, Function.update_self]
      have hf3z : f3 z = f a := by unfold f3; rw [Function.update_of_ne (Ne.symm hcz), Function.update_of_ne (Ne.symm hbz), Function.update_of_ne (Ne.symm haz), ← hne]
      rw [hf3a, hf3z]; exact hfab.symm
    · simp only [decide_eq_false hp3, Bool.false_eq_true, ↓reduceIte]
      -- Once a points to b, pointing from b to c would make f3 proper. Hence b points to d.
      have hpt_ab : PointsTo G V f a b := by
        -- `a` sees `b, c` of distinct colors, so `a → b ∨ a → c`; if `a → c`, `a, d ∈ inNbrsDf c` gives `G.Adj a d`, forming `K_4` on `{a, b, c, d}`!
        obtain ⟨u1, u2, _, _, _, hfu12, hadiff, _⟩ := hdup a haV
        have hor : PointsTo G V f a b ∨ PointsTo G V f a c := by
          by_contra hneither; push Not at hneither
          have hb_no : b ∈ ({u1, u2} : Finset (Fin N)) := hadiff ▸ Finset.mem_sdiff.mpr
            ⟨(mem_nbrsIn G).mpr ⟨hbV, hab_a⟩, fun ho => hneither.1 (Finset.mem_filter.mp ho).2⟩
          have hc_no : c ∈ ({u1, u2} : Finset (Fin N)) := hadiff ▸ Finset.mem_sdiff.mpr
            ⟨(mem_nbrsIn G).mpr ⟨hcV, hac_a⟩, fun ho => hneither.2 (Finset.mem_filter.mp ho).2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_no hc_no
          rcases hb_no with rfl | rfl <;> rcases hc_no with rfl | rfl
          · exact hbc rfl
          · exact hfbc hfu12
          · exact hfbc hfu12.symm
          · exact hbc rfl
        refine hor.resolve_right (fun hpt_ac => ?_)
        have had_a : G.Adj a d := (hcl_in c hcV).1 a
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨haV, hac_a.symm⟩, hpt_ac⟩))
          d (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hdV, hcd_a⟩, hpt_dc⟩)) had
        refine hKfree {a, b, c, d} (Finset.insert_subset haV (Finset.insert_subset hbV (Finset.insert_subset hcV (Finset.singleton_subset_iff.mpr hdV))))
          (by rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), Finset.card_insert_of_notMem (by simp [hbc, hbd]),
                  Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]) ?_
        intro x hx y hy hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy | assumption | exact SimpleGraph.Adj.symm (by assumption)
      have hpt_bd : PointsTo G V f b d := by
        obtain ⟨u1, u2, _, _, _, hfu12, hbdiff, _⟩ := hdup b hbV
        have hor : PointsTo G V f b c ∨ PointsTo G V f b d := by
          by_contra hneither; push Not at hneither
          have hc_no : c ∈ ({u1, u2} : Finset (Fin N)) := hbdiff ▸ Finset.mem_sdiff.mpr
            ⟨(mem_nbrsIn G).mpr ⟨hcV, hbc_a⟩, fun ho => hneither.1 (Finset.mem_filter.mp ho).2⟩
          have hd_no : d ∈ ({u1, u2} : Finset (Fin N)) := hbdiff ▸ Finset.mem_sdiff.mpr
            ⟨(mem_nbrsIn G).mpr ⟨hdV, hbd_a⟩, fun ho => hneither.2 (Finset.mem_filter.mp ho).2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc_no hd_no
          rcases hc_no with rfl | rfl <;> rcases hd_no with rfl | rfl
          · exact hcd rfl
          · exact hfcd hfu12
          · exact hfcd hfu12.symm
          · exact hcd rfl
        refine hor.resolve_left (fun hpt_bc => hp3 ?_)
        -- If `b → c`, then `f3` IS proper!
        have hf3a : f3 a = f b := by unfold f3; rw [Function.update_of_ne hac, Function.update_of_ne hab, Function.update_self]
        have hf3b : f3 b = f c := by unfold f3; rw [Function.update_of_ne hbc, Function.update_self]
        have hf3c : f3 c = f a := by unfold f3; rw [Function.update_self]
        have hf3o : ∀ u, u ≠ a → u ≠ b → u ≠ c → f3 u = f u := fun u h1 h2 h3 => by
          unfold f3; rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
        have hstep : ∀ x ∈ V, ∀ y ∈ V, G.Adj x y → (x = a ∨ x = b ∨ x = c) → f3 x ≠ f3 y := by
          intro x _ y hy hxy hx3
          rcases hx3 with hx | hx | hx <;> subst x
          · rw [hf3a]
            by_cases hyb : y = b
            · subst y; rw [hf3b]; exact hfbc
            by_cases hyc : y = c
            · subst y; rw [hf3c]; exact hfab.symm
            have hya : y ≠ a := (G.ne_of_adj hxy).symm
            rw [hf3o y hya hyb hyc]; intro h; exact hyb (hpt_ab.2.2.2 y ((mem_nbrsIn G).mpr ⟨hy, hxy⟩) h.symm)
          · rw [hf3b]
            by_cases hya : y = a
            · subst y; rw [hf3a]; exact hfbc.symm
            by_cases hyc : y = c
            · subst y; rw [hf3c]; exact hfac.symm
            have hyb : y ≠ b := (G.ne_of_adj hxy).symm
            rw [hf3o y hya hyb hyc]; intro h; exact hyc (hpt_bc.2.2.2 y ((mem_nbrsIn G).mpr ⟨hy, hxy⟩) h.symm)
          · rw [hf3c]
            by_cases hya : y = a
            · subst y; rw [hf3a]; exact hfab
            by_cases hyb : y = b
            · subst y; rw [hf3b]; exact hfac
            have hyc : y ≠ c := (G.ne_of_adj hxy).symm
            rw [hf3o y hya hyb hyc]; intro h; exact hya (hpt_ca.2.2.2 y ((mem_nbrsIn G).mpr ⟨hy, hxy⟩) h.symm)
        intro x hx y hy hxy
        by_cases hx3 : x = a ∨ x = b ∨ x = c
        · exact hstep x hx y hy hxy hx3
        · by_cases hy3 : y = a ∨ y = b ∨ y = c
          · exact (hstep y hy x hx hxy.symm hy3).symm
          · push Not at hx3 hy3; rw [hf3o x hx3.1 hx3.2.1 hx3.2.2, hf3o y hy3.1 hy3.2.1 hy3.2.2]; exact heq.1 x hx y hy hxy
      -- Now verify `f4` is proper, preserves counts, and `f4 a ≠ f4 z`!
      set f4 := Function.update (Function.update (Function.update (Function.update f a (f b)) b (f d)) d (f c)) c (f a)
      have hf4a : f4 a = f b := by unfold f4; rw [Function.update_of_ne hac, Function.update_of_ne had, Function.update_of_ne hab, Function.update_self]
      have hf4b : f4 b = f d := by unfold f4; rw [Function.update_of_ne hbc, Function.update_of_ne hbd, Function.update_self]
      have hf4d : f4 d = f c := by unfold f4; rw [Function.update_of_ne (Ne.symm hcd), Function.update_self]
      have hf4c : f4 c = f a := by unfold f4; rw [Function.update_self]
      have hf4o : ∀ u, u ≠ a → u ≠ b → u ≠ c → u ≠ d → f4 u = f u := fun u h1 h2 h3 h4 => by
        unfold f4; rw [Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h2, Function.update_of_ne h1]
      have hp4 : IsProperOn G V 4 f4 := by
        have hstep : ∀ x ∈ V, ∀ y ∈ V, G.Adj x y → (x = a ∨ x = b ∨ x = c ∨ x = d) → f4 x ≠ f4 y := by
          intro x _ y hy hxy hx4
          rcases hx4 with hx | hx | hx | hx <;> subst x
          · rw [hf4a]
            by_cases hyb : y = b
            · subst y; rw [hf4b]; exact hfbd
            by_cases hyc : y = c
            · subst y; rw [hf4c]; exact hfab.symm
            by_cases hyd : y = d
            · subst y; rw [hf4d]; exact hfbc
            rw [hf4o y (G.ne_of_adj hxy).symm hyb hyc hyd]; intro h; exact hyb (hpt_ab.2.2.2 y ((mem_nbrsIn G).mpr ⟨hy, hxy⟩) h.symm)
          · rw [hf4b]
            by_cases hya : y = a
            · subst y; rw [hf4a]; exact hfbd.symm
            by_cases hyc : y = c
            · subst y; rw [hf4c]; exact hfad.symm
            by_cases hyd : y = d
            · subst y; rw [hf4d]; exact hfcd.symm
            rw [hf4o y hya (G.ne_of_adj hxy).symm hyc hyd]; intro h; exact hyd (hpt_bd.2.2.2 y ((mem_nbrsIn G).mpr ⟨hy, hxy⟩) h.symm)
          · rw [hf4c]
            by_cases hya : y = a
            · subst y; rw [hf4a]; exact hfab
            by_cases hyb : y = b
            · subst y; rw [hf4b]; exact hfad
            by_cases hyd : y = d
            · subst y; rw [hf4d]; exact hfac
            rw [hf4o y hya hyb (G.ne_of_adj hxy).symm hyd]; intro h; exact hya (hpt_ca.2.2.2 y ((mem_nbrsIn G).mpr ⟨hy, hxy⟩) h.symm)
          · rw [hf4d]
            by_cases hya : y = a
            · subst y; rw [hf4a]; exact hfbc.symm
            by_cases hyb : y = b
            · subst y; rw [hf4b]; exact hfcd
            by_cases hyc : y = c
            · subst y; rw [hf4c]; exact hfac.symm
            rw [hf4o y hya hyb hyc (G.ne_of_adj hxy).symm]; intro h; exact hyc (hpt_dc.2.2.2 y ((mem_nbrsIn G).mpr ⟨hy, hxy⟩) h.symm)
        intro x hx y hy hxy
        by_cases hx4 : x = a ∨ x = b ∨ x = c ∨ x = d
        · exact hstep x hx y hy hxy hx4
        · by_cases hy4 : y = a ∨ y = b ∨ y = c ∨ y = d
          · exact (hstep y hy x hx hxy.symm hy4).symm
          · push Not at hx4 hy4; rw [hf4o x hx4.1 hx4.2.1 hx4.2.2.1 hx4.2.2.2, hf4o y hy4.1 hy4.2.1 hy4.2.2.1 hy4.2.2.2]; exact heq.1 x hx y hy hxy
      have hcc4 : ∀ j : Fin 4, (colorClassOn V f4 j).card = (colorClassOn V f j).card := by
        intro j
        have hsub4 : ({a, b, c, d} : Finset (Fin N)) ⊆ V :=
          Finset.insert_subset haV (Finset.insert_subset hbV (Finset.insert_subset hcV (Finset.singleton_subset_iff.mpr hdV)))
        have hsp : ∀ colFn : Fin N → Fin 4, (colorClassOn V colFn j).card =
            (colorClassOn (V \ {a, b, c, d}) colFn j).card + (colorClassOn {a, b, c, d} colFn j).card := fun colFn => classCardSplit hsub4 colFn j
        have hout : colorClassOn (V \ {a, b, c, d}) f4 j = colorClassOn (V \ {a, b, c, d}) f j := by
          ext u; simp only [colorClassOn, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨⟨huV, h1, h2, h3, h4⟩, h⟩; rw [hf4o u h1 h2 h3 h4] at h; exact ⟨⟨huV, h1, h2, h3, h4⟩, h⟩
          · rintro ⟨⟨huV, h1, h2, h3, h4⟩, h⟩; rw [hf4o u h1 h2 h3 h4]; exact ⟨⟨huV, h1, h2, h3, h4⟩, h⟩
        have hin : (colorClassOn {a, b, c, d} f4 j).card = (colorClassOn {a, b, c, d} f j).card := by
          unfold colorClassOn
          simp only [Finset.card_filter, Finset.sum_insert (show a ∉ ({b, c, d} : Finset (Fin N)) by simp [hab, hac, had]),
            Finset.sum_insert (show b ∉ ({c, d} : Finset (Fin N)) by simp [hbc, hbd]),
            Finset.sum_insert (show c ∉ ({d} : Finset (Fin N)) by simp [hcd]),
            Finset.sum_singleton, hf4a, hf4b, hf4c, hf4d]
          ac_rfl
        rw [hsp f4, hsp f, hout, hin]
      refine ⟨⟨hp4, fun i j => by rw [hcc4 i, hcc4 j]; exact heq.2 i j⟩, ?_⟩
      rw [hf4a, hf4o z (Ne.symm haz) (Ne.symm hbz) (Ne.symm hcz) (Ne.symm hdz), ← hne]; exact hfab.symm

set_option maxHeartbeats 2400000 in
/-- **Lemma 9.10 (`lem:square`, Direct Lift)**: Any proper 4-coloring `g` of `H = addEdge G a z`
on `V \ {b, c, d, e}` lifts to `G` on `V` via `directListLift G V {b, c, d, e} g` using each of
the 4 colors ONCE on `{b, c, d, e}`! -/
lemma liftPathSquare4_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {g : Fin N → Fin 4} {a b c d e z : Fin N}
    (hDeg : ∀ v ∈ V, degIn G V v ≤ 4)
    (hsq : IsPathSquare G V [a, b, c, d, e, z])
    (hpropH : IsProperOn (addEdge G a z) (V \ {b, c, d, e}) 4 g) :
    let W : Finset (Fin N) := {b, c, d, e}
    ∃ c' : Fin N → Fin 4, directListLift G V W g = some c' ∧
      (∀ v ∉ W, c' v = g v) ∧
      IsProperOn G V 4 c' ∧
      ∀ i : Fin 4, (colorClassOn V c' i).card = (colorClassOn (V \ W) g i).card + 1 := by
  obtain ⟨hnd, hmem, ha1, ha2⟩ := hsq
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hab, hac, had, hae, haz⟩, ⟨hbc, hbd, hbe, hbz⟩, ⟨hcd, hce, hcz⟩, ⟨hde, hdz⟩, hez, _⟩ := hnd
  have haV : a ∈ V := hmem a (by simp); have hbV : b ∈ V := hmem b (by simp)
  have hcV : c ∈ V := hmem c (by simp); have hdV : d ∈ V := hmem d (by simp)
  have heV : e ∈ V := hmem e (by simp); have hzV : z ∈ V := hmem z (by simp)
  have hab_a : G.Adj a b := ha1 0 (by simp); have hbc_a : G.Adj b c := ha1 1 (by simp)
  have hcd_a : G.Adj c d := ha1 2 (by simp); have hde_a : G.Adj d e := ha1 3 (by simp)
  have hez_a : G.Adj e z := ha1 4 (by simp)
  have hac_a : G.Adj a c := ha2 0 (by simp); have hbd_a : G.Adj b d := ha2 1 (by simp)
  have hce_a : G.Adj c e := ha2 2 (by simp); have hdz_a : G.Adj d z := ha2 3 (by simp)
  set W : Finset (Fin N) := {b, c, d, e}
  have hWV : W ⊆ V := Finset.insert_subset hbV (Finset.insert_subset hcV (Finset.insert_subset hdV (Finset.singleton_subset_iff.mpr heV)))
  have hWc : W.card = 4 := by
    unfold W
    rw [Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]), Finset.card_insert_of_notMem (by simp [hcd, hce]),
        Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
  have haVW : a ∈ V \ W := Finset.mem_sdiff.mpr ⟨haV, by simp [W, hab, hac, had, hae]⟩
  have hzVW : z ∈ V \ W := Finset.mem_sdiff.mpr ⟨hzV, by simp [W, Ne.symm hbz, Ne.symm hcz, Ne.symm hdz, Ne.symm hez]⟩
  have hgaz : g a ≠ g z := hpropH a haVW z hzVW (Or.inr ⟨haz, Or.inl ⟨rfl, rfl⟩⟩)
  -- Exact outside neighborhoods of `b, c, d, e` in `V \ W`!
  have hdeg_c : nbrsIn G (V \ W) c = {a} := by
    have hsub : ({a, b, d, e} : Finset (Fin N)) ⊆ nbrsIn G V c := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (mem_nbrsIn G).mpr ⟨haV, hac_a.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hbV, hbc_a.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hdV, hcd_a⟩
      · exact (mem_nbrsIn G).mpr ⟨heV, hce_a⟩
    have hc4 : ({a, b, d, e} : Finset (Fin N)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, had, hae]), Finset.card_insert_of_notMem (by simp [hbd, hbe]),
          Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
    have hNc : nbrsIn G V c = {a, b, d, e} := (Finset.eq_of_subset_of_card_le hsub (by have := hDeg c hcV; unfold degIn at this; omega)).symm
    ext x; simp only [mem_nbrsIn, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxV, hxNW⟩, hcx⟩
      have hxN : x ∈ nbrsIn G V c := (mem_nbrsIn G).mpr ⟨hxV, hcx⟩
      rw [hNc] at hxN; simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
      rcases hxN with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (by simp [W]) hxNW
      · exact absurd (by simp [W]) hxNW
      · exact absurd (by simp [W]) hxNW
    · rintro rfl; exact ⟨Finset.mem_sdiff.mp haVW, hac_a.symm⟩
  have hdeg_d : nbrsIn G (V \ W) d = {z} := by
    have hsub : ({b, c, e, z} : Finset (Fin N)) ⊆ nbrsIn G V d := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (mem_nbrsIn G).mpr ⟨hbV, hbd_a.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hcV, hcd_a.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨heV, hde_a⟩
      · exact (mem_nbrsIn G).mpr ⟨hzV, hdz_a⟩
    have hc4 : ({b, c, e, z} : Finset (Fin N)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hbc, hbe, hbz]), Finset.card_insert_of_notMem (by simp [hce, hcz]),
          Finset.card_insert_of_notMem (by simp [hez]), Finset.card_singleton]
    have hNd : nbrsIn G V d = {b, c, e, z} := (Finset.eq_of_subset_of_card_le hsub (by have := hDeg d hdV; unfold degIn at this; omega)).symm
    ext x; simp only [mem_nbrsIn, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxV, hxNW⟩, hdx⟩
      have hxN : x ∈ nbrsIn G V d := (mem_nbrsIn G).mpr ⟨hxV, hdx⟩
      rw [hNd] at hxN; simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
      rcases hxN with rfl | rfl | rfl | rfl
      · exact absurd (by simp [W]) hxNW
      · exact absurd (by simp [W]) hxNW
      · exact absurd (by simp [W]) hxNW
      · rfl
    · rintro rfl; exact ⟨Finset.mem_sdiff.mp hzVW, hdz_a⟩
  have hdeg_b : (nbrsIn G (V \ W) b).card ≤ 2 := by
    have hW_b : ({c, d} : Finset (Fin N)) ⊆ nbrsIn G W b := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact (mem_nbrsIn G).mpr ⟨by simp [W], hbc_a⟩; exact (mem_nbrsIn G).mpr ⟨by simp [W], hbd_a⟩
    have hge2 : 2 ≤ degIn G W b := by have := Finset.card_le_card hW_b; rw [Finset.card_pair hcd] at this; exact this
    have hsp := degIn_sdiff G hWV b; have hd := hDeg b hbV; unfold degIn at hsp hd hge2; omega
  have hdeg_e : (nbrsIn G (V \ W) e).card ≤ 2 := by
    have hW_e : ({c, d} : Finset (Fin N)) ⊆ nbrsIn G W e := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact (mem_nbrsIn G).mpr ⟨by simp [W], hce_a.symm⟩; exact (mem_nbrsIn G).mpr ⟨by simp [W], hde_a.symm⟩
    have hge2 : 2 ≤ degIn G W e := by have := Finset.card_le_card hW_e; rw [Finset.card_pair hcd] at this; exact this
    have hsp := degIn_sdiff G hWV e; have hd := hDeg e heV; unfold degIn at hsp hd hge2; omega
  -- Construct an explicit rainbow assignment `colW : W → Fin 4` avoiding `nbrsIn G (V \ W)` at each vertex,
  -- which IMMEDIATELY implies Hall's condition for `directListLift_spec`!
  let listOf (u : Fin N) : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)) \ (nbrsIn G (V \ W) u).image g
  -- Pick the two colors `γ, δ` outside `{g a, g z}`:
  have h2rem : ((Finset.univ : Finset (Fin 4)) \ {g a, g z}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hgaz]
  obtain ⟨γ, δ, hγδ, hrem_eq⟩ := Finset.card_eq_two.mp h2rem
  have hγ_ne : γ ≠ g a ∧ γ ≠ g z := by
    have hm : γ ∈ (Finset.univ : Finset (Fin 4)) \ {g a, g z} := by rw [hrem_eq]; simp
    have := (Finset.mem_sdiff.mp hm).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
  have hδ_ne : δ ≠ g a ∧ δ ≠ g z := by
    have hm : δ ∈ (Finset.univ : Finset (Fin 4)) \ {g a, g z} := by rw [hrem_eq]; simp
    have := (Finset.mem_sdiff.mp hm).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
  -- Since `a ∈ nbrsIn G (V \ W) b` and `|nbrsIn G (V \ W) b| ≤ 2`, at most ONE color of `{g z, γ}` is forbidden at `b`!
  have hb_ex : ∃ cb ∈ ({g z, γ} : Finset (Fin 4)), cb ∈ listOf b := by
    have haNb : a ∈ nbrsIn G (V \ W) b := (mem_nbrsIn G).mpr ⟨haVW, hab_a.symm⟩
    have h1 : (((nbrsIn G (V \ W) b).erase a).image g).card ≤ 1 := by
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_erase_of_mem haNb]; omega
    have hpos : 0 < (({g z, γ} : Finset (Fin 4)) \ ((nbrsIn G (V \ W) b).erase a).image g).card := by
      have := Finset.card_sdiff_add_card_inter ({g z, γ} : Finset (Fin 4)) (((nbrsIn G (V \ W) b).erase a).image g)
      have hi : (({g z, γ} : Finset (Fin 4)) ∩ ((nbrsIn G (V \ W) b).erase a).image g).card ≤ 1 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) h1
      rw [Finset.card_pair hγ_ne.2.symm] at this; omega
    obtain ⟨cb, hcb⟩ := Finset.card_pos.mp hpos
    have ⟨hcb1, hcb2⟩ := Finset.mem_sdiff.mp hcb
    refine ⟨cb, hcb1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hbad => ?_⟩⟩
    obtain ⟨u, huN, rfl⟩ := Finset.mem_image.mp hbad
    by_cases hua : u = a
    · subst hua; simp only [Finset.mem_insert, Finset.mem_singleton] at hcb1
      rcases hcb1 with h | h; exact hgaz h; exact hγ_ne.1 h.symm
    · exact hcb2 (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hua, huN⟩, rfl⟩)
  have he_ex : ∃ ce ∈ ({g a, δ} : Finset (Fin 4)), ce ∈ listOf e := by
    have hzNe : z ∈ nbrsIn G (V \ W) e := (mem_nbrsIn G).mpr ⟨hzVW, hez_a⟩
    have h1 : (((nbrsIn G (V \ W) e).erase z).image g).card ≤ 1 := by
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_erase_of_mem hzNe]; omega
    have hpos : 0 < (({g a, δ} : Finset (Fin 4)) \ ((nbrsIn G (V \ W) e).erase z).image g).card := by
      have := Finset.card_sdiff_add_card_inter ({g a, δ} : Finset (Fin 4)) (((nbrsIn G (V \ W) e).erase z).image g)
      have hi : (({g a, δ} : Finset (Fin 4)) ∩ ((nbrsIn G (V \ W) e).erase z).image g).card ≤ 1 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) h1
      rw [Finset.card_pair hδ_ne.1.symm] at this; omega
    obtain ⟨ce, hce⟩ := Finset.card_pos.mp hpos
    have ⟨hce1, hce2⟩ := Finset.mem_sdiff.mp hce
    refine ⟨ce, hce1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hbad => ?_⟩⟩
    obtain ⟨u, huN, rfl⟩ := Finset.mem_image.mp hbad
    by_cases huz : u = z
    · subst huz; simp only [Finset.mem_insert, Finset.mem_singleton] at hce1
      rcases hce1 with h | h; exact hgaz.symm h; exact hδ_ne.2 h.symm
    · exact hce2 (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huz, huN⟩, rfl⟩)
  obtain ⟨cb, hcb_in, hcb_L⟩ := hb_ex
  obtain ⟨ce, hce_in, hce_L⟩ := he_ex
  have hcb_ne_ce : cb ≠ ce := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcb_in hce_in
    rcases hcb_in with rfl | rfl <;> rcases hce_in with rfl | rfl
    · exact hgaz.symm
    · exact hδ_ne.2.symm
    · exact hγ_ne.1
    · exact hγδ
  have h2left : ((Finset.univ : Finset (Fin 4)) \ {cb, ce}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hcb_ne_ce]
  obtain ⟨c1, c2, hc12, hleft_eq⟩ := Finset.card_eq_two.mp h2left
  have hc1_ne : c1 ≠ cb ∧ c1 ≠ ce := by
    have hm : c1 ∈ (Finset.univ : Finset (Fin 4)) \ {cb, ce} := by rw [hleft_eq]; simp
    have := (Finset.mem_sdiff.mp hm).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
  have hc2_ne : c2 ≠ cb ∧ c2 ≠ ce := by
    have hm : c2 ∈ (Finset.univ : Finset (Fin 4)) \ {cb, ce} := by rw [hleft_eq]; simp
    have := (Finset.mem_sdiff.mp hm).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
  -- Choose `(cc, cd)` as either `(c1, c2)` or `(c2, c1)` so `cc ≠ g a` and `cd ≠ g z`!
  have hcd_ex : ∃ cc cd : Fin 4, cc ≠ cd ∧ cc ≠ cb ∧ cc ≠ ce ∧ cd ≠ cb ∧ cd ≠ ce ∧ cc ∈ listOf c ∧ cd ∈ listOf d := by
    have hlc : ∀ col, col ≠ g a → col ∈ listOf c := fun col hne =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [hdeg_c, Finset.image_singleton, Finset.mem_singleton]; exact hne⟩
    have hld : ∀ col, col ≠ g z → col ∈ listOf d := fun col hne =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [hdeg_d, Finset.image_singleton, Finset.mem_singleton]; exact hne⟩
    by_cases h1 : c1 ≠ g a ∧ c2 ≠ g z
    · exact ⟨c1, c2, hc12, hc1_ne.1, hc1_ne.2, hc2_ne.1, hc2_ne.2, hlc c1 h1.1, hld c2 h1.2⟩
    · refine ⟨c2, c1, hc12.symm, hc2_ne.1, hc2_ne.2, hc1_ne.1, hc1_ne.2, ?_, ?_⟩
      by_cases h1a : c1 = g a
      · exact hlc c2 (h1a ▸ hc12.symm)
      · have h2z : c2 = g z := by by_contra h; exact h1 ⟨h1a, h⟩
        exact hlc c2 (h2z ▸ hgaz.symm)
      by_cases h1a : c1 = g a
      · exact hld c1 (h1a ▸ hgaz)
      · have h2z : c2 = g z := by by_contra h; exact h1 ⟨h1a, h⟩
        exact hld c1 (h2z ▸ hc12)
  obtain ⟨cc, cd, hcccd, hcccb, hccce, hcdcb, hcdce, hcc_L, hcd_L⟩ := hcd_ex
  -- Define the injective map `phi : Fin N → Fin 4` on `W` with `phi u ∈ listOf u` → Hall's condition is 3 lines!
  let phi : Fin N → Fin 4 := fun u => if u = b then cb else if u = c then cc else if u = d then cd else ce
  have hpb : phi b = cb := by simp [phi]
  have hpc : phi c = cc := by simp [phi, Ne.symm hbc]
  have hpd : phi d = cd := by simp [phi, Ne.symm hbd, Ne.symm hcd]
  have hpe : phi e = ce := by simp [phi, Ne.symm hbe, Ne.symm hce, Ne.symm hde]
  have hphi_mem : ∀ u ∈ W, phi u ∈ listOf u := fun u hu => by
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h | h <;> subst u
    · rw [hpb]; exact hcb_L
    · rw [hpc]; exact hcc_L
    · rw [hpd]; exact hcd_L
    · rw [hpe]; exact hce_L
  have hphi_inj : Set.InjOn phi (W : Set (Fin N)) := by
    apply Finset.card_image_iff.mp
    rw [hWc]
    unfold W
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
        hpb, hpc, hpd, hpe,
        Finset.card_insert_of_notMem (by simp [hcccb.symm, hcdcb.symm, hcb_ne_ce]),
        Finset.card_insert_of_notMem (by simp [hcccd, hccce]), Finset.card_pair hcdce]
  have hpropG : IsProperOn G (V \ W) 4 g := fun u hu v hv huv => hpropH u hu v hv (Or.inl huv)
  refine directListLift_spec G hWV hWc hpropG (fun S hSW => ?_)
  have hsub : S.image phi ⊆ S.biUnion listOf := fun col hcol => by
    obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hcol
    exact Finset.mem_biUnion.mpr ⟨u, huS, hphi_mem u (hSW huS)⟩
  calc S.card = (S.image phi).card := (Finset.card_image_of_injOn (show Set.InjOn phi (S : Set (Fin N)) from fun _ hu _ hv h => hphi_inj (hSW hu) (hSW hv) h)).symm
    _ ≤ (S.biUnion listOf).card := Finset.card_le_card hsub

set_option maxHeartbeats 6000000 in
/-- **Lemma 9.10 (`lem:square`, Preservation under path-square descent)**:
In the 4-color 4-regular `K_4`-free case with `¬ HasBasicDecomp G V 4`, deleting `W = {b, c, d, e}`
of a 6-vertex path square `[a, b, c, d, e, z]` and adding edge `az` (`H := addEdge G a z`) ALWAYS
preserves `¬ HasBasicDecomp H (V \ W) 4` (by exact 8-vertex `F_2` uniqueness)! -/
theorem pathSquare_descent_nonbasic (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {a b c d e z : Fin N}
    (hreg : ∀ v ∈ V, degIn G V v = 4)
    (hKfree : ∀ K ⊆ V, K.card = 4 → ¬ IsCliqueIn G K)
    (hnotbd : ¬ HasBasicDecomp G V 4)
    (hsq : IsPathSquare G V [a, b, c, d, e, z]) :
    let W : Finset (Fin N) := {b, c, d, e}
    let H := addEdge G a z
    (∀ u ∈ V \ W, degIn H (V \ W) u ≤ 4) ∧
    (∀ K ⊆ V \ W, K.card = 5 → ¬ IsCliqueIn H K) ∧
    ¬ HasBasicDecomp H (V \ W) 4 := by
  obtain ⟨hnd, hmem, ha1, ha2⟩ := hsq
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hab, hac, had, hae, haz⟩, ⟨hbc, hbd, hbe, hbz⟩, ⟨hcd, hce, hcz⟩, ⟨hde, hdz⟩, hez, _⟩ := hnd
  have haV : a ∈ V := hmem a (by simp); have hbV : b ∈ V := hmem b (by simp)
  have hcV : c ∈ V := hmem c (by simp); have hdV : d ∈ V := hmem d (by simp)
  have heV : e ∈ V := hmem e (by simp); have hzV : z ∈ V := hmem z (by simp)
  have hab_a : G.Adj a b := ha1 0 (by simp); have hbc_a : G.Adj b c := ha1 1 (by simp)
  have hcd_a : G.Adj c d := ha1 2 (by simp); have hde_a : G.Adj d e := ha1 3 (by simp)
  have hez_a : G.Adj e z := ha1 4 (by simp)
  have hac_a : G.Adj a c := ha2 0 (by simp); have hbd_a : G.Adj b d := ha2 1 (by simp)
  have hce_a : G.Adj c e := ha2 2 (by simp); have hdz_a : G.Adj d z := ha2 3 (by simp)
  dsimp only
  let W : Finset (Fin N) := {b, c, d, e}
  let H := addEdge G a z
  have hWV : W ⊆ V := Finset.insert_subset hbV (Finset.insert_subset hcV (Finset.insert_subset hdV (Finset.singleton_subset_iff.mpr heV)))
  have haVW : a ∈ V \ W := Finset.mem_sdiff.mpr ⟨haV, by simp [W, hab, hac, had, hae]⟩
  -- Degree bounds in `H[V \ W]`: `deg_H(a) ≤ 3`, `deg_H(z) ≤ 3`, and `deg_H(u) ≤ 4` everywhere!
  have hda3 : degIn H (V \ W) a ≤ 3 := by
    have hWa : ({b, c} : Finset (Fin N)) ⊆ nbrsIn G W a := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact (mem_nbrsIn G).mpr ⟨by simp [W], hab_a⟩; exact (mem_nbrsIn G).mpr ⟨by simp [W], hac_a⟩
    have hge2 : 2 ≤ degIn G W a := by have := Finset.card_le_card hWa; rw [Finset.card_pair hbc] at this; exact this
    have hsp := degIn_sdiff G hWV a; have h1 := degIn_addEdge_le G (x := a) (y := z) (V \ W) a
    have hd := hreg a haV
    rw [ite_eq_left (show a = a ∨ a = z from Or.inl rfl)] at h1
    exact h1.trans (by omega)
  have hdz3 : degIn H (V \ W) z ≤ 3 := by
    have hWz : ({d, e} : Finset (Fin N)) ⊆ nbrsIn G W z := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact (mem_nbrsIn G).mpr ⟨by simp [W], hdz_a.symm⟩; exact (mem_nbrsIn G).mpr ⟨by simp [W], hez_a.symm⟩
    have hge2 : 2 ≤ degIn G W z := by have := Finset.card_le_card hWz; rw [Finset.card_pair hde] at this; exact this
    have hsp := degIn_sdiff G hWV z; have h1 := degIn_addEdge_le G (x := a) (y := z) (V \ W) z
    have hd := hreg z hzV
    rw [ite_eq_left (show z = a ∨ z = z from Or.inr rfl)] at h1
    exact h1.trans (by omega)
  have hDegH : ∀ u ∈ V \ W, degIn H (V \ W) u ≤ 4 := fun u hu => by
    by_cases hua : u = a
    · subst hua; omega
    · by_cases huz : u = z
      · subst huz; omega
      · unfold H
        rw [degIn_addEdge_other G (V \ W) hua huz]
        exact le_trans (degIn_mono G Finset.sdiff_subset u) (le_of_eq (hreg u (Finset.sdiff_subset hu)))
  have hK5H : ∀ K ⊆ V \ W, K.card = 5 → ¬ IsCliqueIn H K := fun K hK hKc hKcl => by
    -- Any 5-clique in `H[V \ W]` has degree `≥ 4` at every vertex, so `a, z ∉ K`, giving a 5-clique (hence 4-clique!) in `G`!
    have hno_az : a ∉ K ∧ z ∉ K := by
      constructor <;> intro hm
      · have hsub : K.erase a ⊆ nbrsIn H (V \ W) a := fun x hx =>
          (mem_nbrsIn H).mpr ⟨hK (Finset.mem_of_mem_erase hx), hKcl a hm x (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1.symm⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hm, hKc] at hle; unfold degIn at hda3; omega
      · have hsub : K.erase z ⊆ nbrsIn H (V \ W) z := fun x hx =>
          (mem_nbrsIn H).mpr ⟨hK (Finset.mem_of_mem_erase hx), hKcl z hm x (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1.symm⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hm, hKc] at hle; unfold degIn at hdz3; omega
    obtain ⟨K4, hK4sub, hK4c⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ K.card)
    refine hKfree K4 (Finset.Subset.trans hK4sub (Finset.Subset.trans hK Finset.sdiff_subset)) hK4c (fun x hx y hy hxy => ?_)
    rcases hKcl x (hK4sub hx) y (hK4sub hy) hxy with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h
    · exact absurd (hK4sub hx) hno_az.1
    · exact absurd (hK4sub hy) hno_az.1
  refine ⟨hDegH, hK5H, fun ⟨ps, hpw, hcov, hall⟩ => ?_⟩
  -- Analyze every part `P ∈ ps`!
  -- Helper: check `F_2` and `F_4` are 4-regular, and in `F_3` `{0, 1, 2, 3}` is a `K_4` of degree-4 vertices!
  have hF2_reg : ∀ i : Fin 8, tmplF2.deg i = 4 := by intro i; fin_cases i <;> decide
  have hF4_reg : ∀ i : Fin 12, tmplF4.deg i = 4 := by intro i; fin_cases i <;> decide
  have hF3_K4 : (∀ i j : Fin 8, i.val < 4 → j.val < 4 → i ≠ j → tmplF3.adj i j = true) ∧
      (∀ i : Fin 8, i.val < 4 → tmplF3.deg i = 4) := by
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i; fin_cases i <;> decide
  -- No part `P ∈ ps` can be `F_3`, and any part `P ∈ ps` containing `a` or `z` MUST be a `K_4` containing BOTH `a` and `z`!
  have hpart_class : ∀ P ∈ ps,
      (P.card = 4 ∧ IsCliqueIn H P ∧ a ∈ P ∧ z ∈ P) ∨
      (a ∉ P ∧ z ∉ P ∧ (∃ T ∈ ([tmplF2, tmplF4] : List BasicTemplate), IsInducedCopy G T P) ∧
        ∀ x ∈ P, degIn G P x = 4) := by
    intro P hP
    have hPsub : P ⊆ V \ W := part_subset_of_cov hcov hP
    rcases hall P hP with ⟨hPc, hPcl⟩ | ⟨T, hTm, g, hginj, hgimg, hgadj⟩
    · -- `P` is a `K_4` in `H`; since `G` is `K_4`-free, `a ∈ P ∧ z ∈ P`!
      have haP : a ∈ P := by
        by_contra haNP
        refine hKfree P (Finset.Subset.trans hPsub Finset.sdiff_subset) hPc (fun x hx y hy hxy => ?_)
        rcases hPcl x hx y hy hxy with h | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩; exact h; exact absurd hx haNP; exact absurd hy haNP
      have hzP : z ∈ P := by
        by_contra hzNP
        refine hKfree P (Finset.Subset.trans hPsub Finset.sdiff_subset) hPc (fun x hx y hy hxy => ?_)
        rcases hPcl x hx y hy hxy with h | ⟨_, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩; exact h; exact absurd hy hzNP; exact absurd hx hzNP
      exact Or.inl ⟨hPc, hPcl, haP, hzP⟩
    · simp only [templatesFor, List.mem_cons, List.not_mem_nil, or_false] at hTm
      have hdeg_T : ∀ i : Fin T.h, degIn H P (g i) = T.deg i := fun i => by
        have hbij : (Finset.univ.filter (fun j : Fin T.h => T.adj i j = true)).image g = nbrsIn H P (g i) := by
          ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
          constructor
          · rintro ⟨j, hij, rfl⟩
            exact ⟨hgimg ▸ Finset.mem_image_of_mem g (Finset.mem_univ j), (hgadj i j).mpr hij⟩
          · rintro ⟨hyP, hadj⟩
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hgimg.symm ▸ hyP)
            exact ⟨j, (hgadj i j).mp hadj, rfl⟩
        unfold degIn BasicTemplate.deg; rw [← hbij, Finset.card_image_of_injective _ hginj]
      have hregular (hm : T ∈ [tmplF2, tmplF4]) (hd : ∀ i : Fin T.h, T.deg i = 4) :
          a ∉ P ∧ z ∉ P ∧ (∃ R ∈ ([tmplF2, tmplF4] : List BasicTemplate), IsInducedCopy G R P) ∧
          ∀ x ∈ P, degIn G P x = 4 := by
        have hfour : ∀ x ∈ P, degIn H P x = 4 := by
          intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hgimg.symm ▸ hx)
          exact (hdeg_T i).trans (hd i)
        have haNP : a ∉ P := fun haP => by
          have h1 := hfour a haP
          have h2 := degIn_mono H hPsub a
          omega
        have hzNP : z ∉ P := fun hzP => by
          have h1 := hfour z hzP
          have h2 := degIn_mono H hPsub z
          omega
        have hHG : ∀ x ∈ P, ∀ y ∈ P, H.Adj x y ↔ G.Adj x y := by
          intro x hx y hy
          refine ⟨?_, Or.inl⟩
          rintro (h | ⟨_, ⟨hxa, _⟩ | ⟨_, hya⟩⟩)
          · exact h
          · exact absurd (hxa ▸ hx) haNP
          · exact absurd (hya ▸ hy) haNP
        have hmemg (i : Fin T.h) : g i ∈ P := hgimg ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)
        refine ⟨haNP, hzNP, ⟨T, hm, g, hginj, hgimg, fun i j =>
          (hHG _ (hmemg i) _ (hmemg j)).symm.trans (hgadj i j)⟩, ?_⟩
        intro x hx
        have hNeq : nbrsIn G P x = nbrsIn H P x := by
          ext y
          simp only [mem_nbrsIn]
          exact and_congr_right (fun hy => (hHG x hx y hy).symm)
        unfold degIn
        rw [hNeq]
        exact hfour x hx
      rcases hTm with rfl | rfl | rfl
      · exact Or.inr (hregular (by simp) hF2_reg)
      · -- `T = tmplF3`: `{g 0, g 1, g 2, g 3}` is a `K_4` in `H` of vertices with `deg_H ≥ 4`, impossible since `G` is `K_4`-free!
        exfalso
        let K := (Finset.univ.filter (fun i : Fin 8 => i.val < 4)).image g
        have hKP : K ⊆ P := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hgimg ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)
        have hKc : K.card = 4 := by unfold K; rewrite [Finset.card_image_of_injective _ hginj]; decide
        have hKclH : IsCliqueIn H K := fun x hx y hy hxy => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
          exact (hgadj i j).mpr (hF3_K4.1 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (fun h => hxy (congrArg g h)))
        have haNK : a ∉ K := fun haK => by
          obtain ⟨i, hi, hgi⟩ := Finset.mem_image.mp haK
          have h1 : degIn H P a = 4 := hgi ▸ (hdeg_T i).trans (hF3_K4.2 i (Finset.mem_filter.mp hi).2)
          have h2 := degIn_mono H hPsub a; omega
        refine hKfree K (Finset.Subset.trans hKP (Finset.Subset.trans hPsub Finset.sdiff_subset)) hKc (fun x hx y hy hxy => ?_)
        rcases hKclH x hx y hy hxy with h | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩; exact h; exact absurd hx haNK; exact absurd hy haNK
      · exact Or.inr (hregular (by simp) hF4_reg)
  -- Pick the unique part `P0 ∈ ps` containing `a` (hence `P0` is a `K_4` in `H` containing `{a, z}`)!
  obtain ⟨P0, hP0m, haP0⟩ := mem_decomp_exists_part hcov haVW
  have hP0_info : P0.card = 4 ∧ IsCliqueIn H P0 ∧ a ∈ P0 ∧ z ∈ P0 :=
    (hpart_class P0 hP0m).resolve_right (fun h => h.1 haP0)
  obtain ⟨hP0c, hP0cl, _, hzP0⟩ := hP0_info
  have hP0sub : P0 ⊆ V \ W := part_subset_of_cov hcov hP0m
  -- Write `P0 \ {a, z} = {u, v}`!
  have hP0_er2 : ((P0.erase a).erase z).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(Ne.symm haz), hzP0⟩), Finset.card_erase_of_mem haP0, hP0c]
  obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hP0_er2
  have hu_e := Finset.mem_erase.mp (show u ∈ (P0.erase a).erase z by rw [huv_eq]; simp)
  have hv_e := Finset.mem_erase.mp (show v ∈ (P0.erase a).erase z by rw [huv_eq]; simp)
  have ⟨huz, hu_ea⟩ := hu_e; have ⟨hua, huP0⟩ := Finset.mem_erase.mp hu_ea
  have ⟨hvz, hv_ea⟩ := hv_e; have ⟨hva, hvP0⟩ := Finset.mem_erase.mp hv_ea
  have huV : u ∈ V := Finset.sdiff_subset (hP0sub huP0)
  have hvV : v ∈ V := Finset.sdiff_subset (hP0sub hvP0)
  have huNW : u ∉ W := (Finset.mem_sdiff.mp (hP0sub huP0)).2
  have hvNW : v ∉ W := (Finset.mem_sdiff.mp (hP0sub hvP0)).2
  have hP0_eq : P0 = {a, z, u, v} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hxP0
      by_cases h1 : x = a; · exact Or.inl h1
      by_cases h2 : x = z; · exact Or.inr (Or.inl h2)
      have hm := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hxP0⟩⟩
      rw [huv_eq] at hm
      exact Or.inr (Or.inr (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hm))
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  -- Extract all `G`-edges inside `P0`: `au, av, zu, zv, uv`, and `¬ G.Adj a z` (by `K_4`-free)!
  have hG_of_H : ∀ x y, H.Adj x y → (x ≠ a ∨ y ≠ z) → (x ≠ z ∨ y ≠ a) → G.Adj x y := fun x y h h1 h2 => by
    rcases h with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hG
    · exact False.elim (h1.elim (fun h => h rfl) (fun h => h rfl))
    · exact False.elim (h2.elim (fun h => h rfl) (fun h => h rfl))
  have hau : G.Adj a u := hG_of_H a u (hP0cl a haP0 u huP0 hua.symm) (Or.inr huz) (Or.inl haz)
  have hav : G.Adj a v := hG_of_H a v (hP0cl a haP0 v hvP0 hva.symm) (Or.inr hvz) (Or.inl haz)
  have hzu : G.Adj z u := hG_of_H z u (hP0cl z hzP0 u huP0 huz.symm) (Or.inl (Ne.symm haz)) (Or.inr hua)
  have hzv : G.Adj z v := hG_of_H z v (hP0cl z hzP0 v hvP0 hvz.symm) (Or.inl (Ne.symm haz)) (Or.inr hva)
  have huv_a : G.Adj u v := hG_of_H u v (hP0cl u huP0 v hvP0 huv) (Or.inl hua) (Or.inl huz)
  -- EVERY vertex of `P0 ∪ W` has ALL its `G`-neighbors inside `P0 ∪ W`!
  -- Why? Because EVERY OTHER part `P ∈ ps` (`P ≠ P0`) is 4-regular in `G` (`degIn G P x = 4 = degIn G V x`),
  -- so NO edge in `G` crosses between `P` and `V \ P`!
  have hclosed_P0W : ∀ x ∈ P0 ∪ W, ∀ y ∈ V, G.Adj x y → y ∈ P0 ∪ W := by
    intro x hx y hyV hxy
    by_contra hyNot
    have hyVW : y ∈ V \ W := Finset.mem_sdiff.mpr ⟨hyV, fun hm => hyNot (Finset.mem_union_right _ hm)⟩
    obtain ⟨Py, hPym, hyPy⟩ := mem_decomp_exists_part hcov hyVW
    have hPy_ne : Py ≠ P0 := fun h => hyNot (Finset.mem_union_left _ (h ▸ hyPy))
    have hPy_reg : ∀ w ∈ Py, degIn G Py w = 4 := by
      rcases hpart_class Py hPym with ⟨_, _, haPy, _⟩ | ⟨_, _, _, hregPy⟩
      · exfalso
        have hdisj : Disjoint Py P0 := by
          exact pairwise_disjoint_of_ne hpw hPym hP0m hPy_ne
        exact Finset.disjoint_left.mp hdisj haPy haP0
      · exact hregPy
    -- Since `degIn G Py y = 4 = degIn G V y`, `nbrsIn G V y = nbrsIn G Py y`, so `x ∈ Py`!
    have hNy_eq : nbrsIn G Py y = nbrsIn G V y :=
      Finset.eq_of_subset_of_card_le (fun w hw => (mem_nbrsIn G).mpr ⟨Finset.sdiff_subset (part_subset_of_cov hcov hPym ((mem_nbrsIn G).mp hw).1), ((mem_nbrsIn G).mp hw).2⟩)
        (by have h1 := hPy_reg y hyPy; have h2 := hreg y hyV; unfold degIn at h1 h2; omega)
    have hxV : x ∈ V := Finset.union_subset (Finset.Subset.trans hP0sub Finset.sdiff_subset) hWV hx
    have hxn : x ∈ nbrsIn G V y := (mem_nbrsIn G).mpr ⟨hxV, hxy.symm⟩
    rw [← hNy_eq] at hxn
    have hxPy := ((mem_nbrsIn G).mp hxn).1
    rcases Finset.mem_union.mp hx with hxP0 | hxW
    · have hdisj : Disjoint Py P0 := pairwise_disjoint_of_ne hpw hPym hP0m hPy_ne
      exact Finset.disjoint_left.mp hdisj hxPy hxP0
    · exact (Finset.mem_sdiff.mp (part_subset_of_cov hcov hPym hxPy)).2 hxW
  -- Both middle vertices already have all four neighbors on the path.
  have hNc : nbrsIn G V c = {a, b, d, e} := by
    have hsub : ({a, b, d, e} : Finset (Fin N)) ⊆ nbrsIn G V c := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (mem_nbrsIn G).mpr ⟨haV, hac_a.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hbV, hbc_a.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hdV, hcd_a⟩
      · exact (mem_nbrsIn G).mpr ⟨heV, hce_a⟩
    have hc4 : ({a, b, d, e} : Finset (Fin N)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, had, hae]), Finset.card_insert_of_notMem (by simp [hbd, hbe]),
          Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
    have hd := hreg c hcV; unfold degIn at hd
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hNd : nbrsIn G V d = {b, c, e, z} := by
    have hsub : ({b, c, e, z} : Finset (Fin N)) ⊆ nbrsIn G V d := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (mem_nbrsIn G).mpr ⟨hbV, hbd_a.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hcV, hcd_a.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨heV, hde_a⟩
      · exact (mem_nbrsIn G).mpr ⟨hzV, hdz_a⟩
    have hc4 : ({b, c, e, z} : Finset (Fin N)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hbc, hbe, hbz]), Finset.card_insert_of_notMem (by simp [hce, hcz]),
          Finset.card_insert_of_notMem (by simp [hez]), Finset.card_singleton]
    have hd := hreg d hdV; unfold degIn at hd
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Each remaining vertex of P0 needs an edge to one of the two ends of W.
  have h4th_uv : ∀ w w' : Fin N, ((w = u ∧ w' = v) ∨ (w = v ∧ w' = u)) →
      G.Adj w b ∨ G.Adj w e := by
    intro w w' hww
    have hwP0 : w ∈ P0 := by rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hwV : w ∈ V := Finset.sdiff_subset (hP0sub hwP0)
    have hsub3 : ({a, z, w'} : Finset (Fin N)) ⊆ nbrsIn G V w := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx with rfl | rfl | rfl
      · exact (mem_nbrsIn G).mpr ⟨haV, hau.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hzV, hzu.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hvV, huv_a⟩
      · exact (mem_nbrsIn G).mpr ⟨haV, hav.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hzV, hzv.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨huV, huv_a.symm⟩
    have hc3 : ({a, z, w'} : Finset (Fin N)).card = 3 := by
      rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Finset.card_insert_of_notMem (by simp [haz, Ne.symm hva]), Finset.card_insert_of_notMem (by simp [Ne.symm hvz]), Finset.card_singleton]
      · rw [Finset.card_insert_of_notMem (by simp [haz, Ne.symm hua]), Finset.card_insert_of_notMem (by simp [Ne.symm huz]), Finset.card_singleton]
    have hdiff1 : (nbrsIn G V w \ {a, z, w'}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub3, hc3]; have := hreg w hwV; unfold degIn at this; omega
    obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hdiff1
    have ht_s := Finset.mem_sdiff.mp (show t ∈ nbrsIn G V w \ {a, z, w'} by rw [ht_eq]; simp)
    have ht_in : t ∈ P0 ∪ W := hclosed_P0W w (Finset.mem_union_left _ hwP0) t ((mem_nbrsIn G).mp ht_s.1).1 ((mem_nbrsIn G).mp ht_s.1).2
    have htw : G.Adj w t := ((mem_nbrsIn G).mp ht_s.1).2
    have hwNW : w ∉ W := (Finset.mem_sdiff.mp (hP0sub hwP0)).2
    have hwa : w ≠ a := by rcases hww with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hwz : w ≠ z := by rcases hww with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have ht_not_c : t ≠ c := fun h => by
      have hm : w ∈ nbrsIn G V c := (mem_nbrsIn G).mpr ⟨hwV, h ▸ htw.symm⟩
      rw [hNc] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact hwa h
      · exact hwNW (by rw [h]; simp [W])
      · exact hwNW (by rw [h]; simp [W])
      · exact hwNW (by rw [h]; simp [W])
    have ht_not_d : t ≠ d := fun h => by
      have hm : w ∈ nbrsIn G V d := (mem_nbrsIn G).mpr ⟨hwV, h ▸ htw.symm⟩
      rw [hNd] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact hwNW (by rw [h]; simp [W])
      · exact hwNW (by rw [h]; simp [W])
      · exact hwNW (by rw [h]; simp [W])
      · exact hwz h
    rcases Finset.mem_union.mp ht_in with htP | htW
    · have hts := ht_s.2
      rw [hP0_eq] at htP
      simp only [Finset.mem_insert, Finset.mem_singleton] at htP hts
      have hne := htw.ne.symm
      rcases hww with ⟨hwu, hwv⟩ | ⟨hwv, hwu⟩
      · rw [hwu] at hne
        rw [hwv] at hts
        tauto
      · rw [hwv] at hne
        rw [hwu] at hts
        tauto
    · simp only [W, Finset.mem_insert, Finset.mem_singleton] at htW
      rcases htW with h | h | h | h
      · exact Or.inl (h ▸ htw)
      · exact absurd h ht_not_c
      · exact absurd h ht_not_d
      · exact Or.inr (h ▸ htw)
  have hu_4th := h4th_uv u v (Or.inl ⟨rfl, rfl⟩)
  have hv_4th := h4th_uv v u (Or.inr ⟨rfl, rfl⟩)
  -- Check `b` cannot see BOTH `u` and `v` (`deg b = 4`, already sees `a, c, d`), and `e` cannot see BOTH `u` and `v` (`deg e = 4`, already sees `c, d, z`)!
  have hnot_both_b : ¬ (G.Adj u b ∧ G.Adj v b) := fun ⟨hub, hvb⟩ => by
    have hsub5 : ({a, c, d, u, v} : Finset (Fin N)) ⊆ nbrsIn G V b := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (mem_nbrsIn G).mpr ⟨haV, hab_a.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hcV, hbc_a⟩
      · exact (mem_nbrsIn G).mpr ⟨hdV, hbd_a⟩
      · exact (mem_nbrsIn G).mpr ⟨huV, hub.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hvV, hvb.symm⟩
    have hc5 : ({a, c, d, u, v} : Finset (Fin N)).card = 5 := by
      have hcu : c ≠ u := fun h => huNW (h ▸ by simp [W])
      have hcv : c ≠ v := fun h => hvNW (h ▸ by simp [W])
      have hdu : d ≠ u := fun h => huNW (h ▸ by simp [W])
      have hdv : d ≠ v := fun h => hvNW (h ▸ by simp [W])
      rw [Finset.card_insert_of_notMem (by simp [hac, had, Ne.symm hua, Ne.symm hva]),
          Finset.card_insert_of_notMem (by simp [hcd, hcu, hcv]),
          Finset.card_insert_of_notMem (by simp [hdu, hdv]),
          Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub5; have hd := hreg b hbV; unfold degIn at hd; omega
  have hnot_both_e : ¬ (G.Adj u e ∧ G.Adj v e) := fun ⟨hue, hve⟩ => by
    have hsub5 : ({c, d, z, u, v} : Finset (Fin N)) ⊆ nbrsIn G V e := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (mem_nbrsIn G).mpr ⟨hcV, hce_a.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hdV, hde_a.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hzV, hez_a⟩
      · exact (mem_nbrsIn G).mpr ⟨huV, hue.symm⟩
      · exact (mem_nbrsIn G).mpr ⟨hvV, hve.symm⟩
    have hc5 : ({c, d, z, u, v} : Finset (Fin N)).card = 5 := by
      have hcu : c ≠ u := fun h => huNW (h ▸ by simp [W])
      have hcv : c ≠ v := fun h => hvNW (h ▸ by simp [W])
      have hdu : d ≠ u := fun h => huNW (h ▸ by simp [W])
      have hdv : d ≠ v := fun h => hvNW (h ▸ by simp [W])
      rw [Finset.card_insert_of_notMem (by simp [hcd, hcz, hcu, hcv]),
          Finset.card_insert_of_notMem (by simp [hdz, hdu, hdv]),
          Finset.card_insert_of_notMem (by simp [Ne.symm huz, Ne.symm hvz]),
          Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub5; have hd := hreg e heV; unfold degIn at hd; omega
  -- A bijection taking all F2 edges to G-edges is induced, since both degrees are four.
  have hmk_F2 : ∀ m1 m2 : Fin N, ((m1 = u ∧ m2 = v) ∨ (m1 = v ∧ m2 = u)) →
      G.Adj m1 b → G.Adj m2 e → IsInducedCopy G tmplF2 (P0 ∪ W) := by
    intro m1 m2 hmm hm1b hm2e
    have ham1 : G.Adj a m1 := by rcases hmm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have ham2 : G.Adj a m2 := by rcases hmm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hzm1 : G.Adj z m1 := by rcases hmm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hzm2 : G.Adj z m2 := by rcases hmm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hm12 : G.Adj m1 m2 := by rcases hmm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv_a; exact huv_a.symm
    let phi : Fin 8 → Fin N := ![b, c, d, e, a, m1, m2, z]
    have himg : Finset.univ.image phi = P0 ∪ W := by
      rw [hP0_eq]; ext x; simp only [W, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        rcases hmm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst m1 <;> subst m2 <;> fin_cases i <;>
          first | exact Or.inl (Or.inl rfl) | exact Or.inl (Or.inr (Or.inl rfl))
                | exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
                | exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
                | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
                | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · intro hx
        rcases hmm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst m1 <;> subst m2 <;>
          rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
        all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
                        | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
    have hdisj : Disjoint P0 W := Finset.disjoint_left.mpr fun _ hx =>
      (Finset.mem_sdiff.mp (hP0sub hx)).2
    have hWc : W.card = 4 := by
      unfold W
      rw [Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
        Finset.card_insert_of_notMem (by simp [hcd, hce]), Finset.card_pair hde]
    have hphi_card : (Finset.univ.image phi).card = (Finset.univ : Finset (Fin 8)).card := by
      rw [himg, Finset.card_union_of_disjoint hdisj, hP0c, hWc, Finset.card_univ, Fintype.card_fin]
    have hinj : Function.Injective phi := fun i j h =>
      (Finset.card_image_iff.mp hphi_card) (Finset.mem_univ i) (Finset.mem_univ j) h
    have hsubV : P0 ∪ W ⊆ V := Finset.union_subset (Finset.Subset.trans hP0sub Finset.sdiff_subset) hWV
    have hphiV (i : Fin 8) : phi i ∈ V :=
      hsubV (himg ▸ Finset.mem_image_of_mem phi (Finset.mem_univ i))
    have hedges : ∀ i j : Fin 8, tmplF2.adj i j = true → G.Adj (phi i) (phi j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> intro h
      all_goals first
        | exact absurd h (by decide)
        | exact hab_a | exact hab_a.symm | exact hbc_a | exact hbc_a.symm | exact hcd_a | exact hcd_a.symm
        | exact hde_a | exact hde_a.symm | exact hez_a | exact hez_a.symm | exact hac_a | exact hac_a.symm
        | exact hbd_a | exact hbd_a.symm | exact hce_a | exact hce_a.symm | exact hdz_a | exact hdz_a.symm
        | exact ham1 | exact ham1.symm | exact ham2 | exact ham2.symm | exact hzm1 | exact hzm1.symm
        | exact hzm2 | exact hzm2.symm | exact hm12 | exact hm12.symm | exact hm1b | exact hm1b.symm
        | exact hm2e | exact hm2e.symm
    refine ⟨phi, hinj, himg, fun i j => ⟨?_, hedges i j⟩⟩
    intro hij
    let S := Finset.univ.filter fun k : Fin 8 => tmplF2.adj i k = true
    have hsub : S.image phi ⊆ nbrsIn G V (phi i) := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_nbrsIn G).mpr ⟨hphiV k, hedges i k (Finset.mem_filter.mp hk).2⟩
    have he : S.image phi = nbrsIn G V (phi i) := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_image_of_injective _ hinj]
      exact le_of_eq ((hreg _ (hphiV i)).trans (hF2_reg i).symm)
    have hj : phi j ∈ nbrsIn G V (phi i) := (mem_nbrsIn G).mpr ⟨hphiV j, hij⟩
    rw [← he] at hj
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hj
    exact (hinj hkj) ▸ (Finset.mem_filter.mp hk).2
  have hF2_copy : IsInducedCopy G tmplF2 (P0 ∪ W) := by
    rcases hu_4th with hub | hue <;> rcases hv_4th with hvb | hve
    · exact absurd ⟨hub, hvb⟩ hnot_both_b
    · exact hmk_F2 u v (Or.inl ⟨rfl, rfl⟩) hub hve
    · exact hmk_F2 v u (Or.inr ⟨rfl, rfl⟩) hvb hue
    · exact absurd ⟨hue, hve⟩ hnot_both_e
  -- Finally replace `P0` by `P0 ∪ W` in `ps` (keeping all other parts, which are already `F_2` or `F_4` in `G`!) → `HasBasicDecomp G V 4`!
  have hps_sdiff : HasBasicDecomp G ((V \ W) \ P0) 4 := by
    let ps' := ps.filter (fun P => decide (P ≠ P0))
    have hpw' : ps'.Pairwise Disjoint := hpw.filter _
    have hcov' : ps'.foldr (· ∪ ·) ∅ = (V \ W) \ P0 := by
      ext x; constructor
      · intro hx
        obtain ⟨P, hP, hxP⟩ := mem_decomp_exists_part rfl hx
        have hPm := List.mem_of_mem_filter hP
        have hPne : P ≠ P0 := of_decide_eq_true (List.mem_filter.mp hP).2
        have hdisj : Disjoint P P0 := pairwise_disjoint_of_ne hpw hPm hP0m hPne
        exact Finset.mem_sdiff.mpr ⟨part_subset_of_cov hcov hPm hxP, fun hxP0 => Finset.disjoint_left.mp hdisj hxP hxP0⟩
      · intro hx
        have ⟨hxVW, hxNP0⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨P, hPm, hxP⟩ := mem_decomp_exists_part hcov hxVW
        have hPne : P ≠ P0 := fun h => hxNP0 (h ▸ hxP)
        exact part_subset_of_cov rfl (List.mem_filter.mpr ⟨hPm, decide_eq_true hPne⟩) hxP
    refine ⟨ps', hpw', hcov', fun P hP => ?_⟩
    have hPm := List.mem_of_mem_filter hP
    have hPne : P ≠ P0 := of_decide_eq_true (List.mem_filter.mp hP).2
    have hdisj : Disjoint P P0 := pairwise_disjoint_of_ne hpw hPm hP0m hPne
    rcases hpart_class P hPm with ⟨_, _, haP, _⟩ | ⟨_, _, ⟨T, hTm, hcopy⟩, _⟩
    · exact absurd haP (fun h => Finset.disjoint_left.mp hdisj h haP0)
    · exact Or.inr ⟨T, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hTm; rcases hTm with rfl | rfl <;> simp [templatesFor], hcopy⟩
  have hV_eq : V \ (P0 ∪ W) = (V \ W) \ P0 := by ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  rw [← hV_eq] at hps_sdiff
  exact hnotbd (hasBasicDecomp_of_insert_part G (Finset.union_subset (Finset.Subset.trans hP0sub Finset.sdiff_subset) hWV)
    (Or.inr ⟨tmplF2, by simp [templatesFor], hF2_copy⟩) hps_sdiff)

/-! ### 7. Complete `imbalanceSolve`, Theorem 9.1, and Rigidity Equivalence (KK09 Thm 22 / KK10 Thm 4) -/

/-- Any properly `r`-colorable graph on `V` is `K_{r+1}`-free on `V`. -/
lemma kFree_succ_of_properOn (G : SimpleGraph (Fin N)) {V : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r}
    (hprop : IsProperOn G V r f) :
    ∀ Q ⊆ V, Q.card = r + 1 → ¬ IsCliqueIn G Q := by
  intro Q hQV hQc hQcl
  have hinj : Set.InjOn f (Q : Set (Fin N)) := fun u hu v hv heq => by
    by_contra huv
    exact hprop u (hQV hu) v (hQV hv) (hQcl u hu v hv huv) heq
  have hle := Finset.card_le_univ (Q.image f)
  rw [Finset.card_image_of_injOn hinj, hQc, Fintype.card_fin] at hle; omega

/-- Deterministic `r`-clique finder on `G[V]` with `Δ ≤ r` via `Templates.cliquesAtVertex`. -/
def findRCliqueDegLe (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) : Option (Finset (Fin N)) :=
  (V.sort (· ≤ ·)).findSome? fun v => (cliquesAtVertex G V r v).1.head?

lemma findRCliqueDegLe_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 2 ≤ r)
    (hDeg : ∀ v ∈ V, degIn G V v ≤ r)
    (hKfree : ∀ K ⊆ V, K.card = r + 1 → ¬ IsCliqueIn G K) :
    (∀ Q, findRCliqueDegLe G V r = some Q → Q ⊆ V ∧ Q.card = r ∧ IsCliqueIn G Q) ∧
    (findRCliqueDegLe G V r = none → ∀ Q ⊆ V, Q.card = r → ¬ IsCliqueIn G Q) := by
  constructor
  · intro Q hres
    unfold findRCliqueDegLe at hres
    obtain ⟨v, hv_s, hv_h⟩ := List.exists_of_findSome?_eq_some hres
    have hvV := (Finset.mem_sort (· ≤ ·)).mp hv_s
    have hsp := cliquesAtVertex_spec G hr hKfree hvV (hDeg v hvV)
    apply hsp.2.2.1 Q
    change (cliquesAtVertex G V r v).1.head? = some Q at hv_h
    cases hl : (cliquesAtVertex G V r v).1 with
    | nil => rw [hl] at hv_h; cases hv_h
    | cons A rest =>
      rw [hl, List.head?_cons, Option.some.injEq] at hv_h
      exact List.mem_cons.mpr (Or.inl hv_h.symm)
  · intro hnone Q hQV hQc hQcl
    obtain ⟨v, hvQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    have hvV : v ∈ V := hQV hvQ
    have hsp := cliquesAtVertex_spec G hr hKfree hvV (hDeg v hvV)
    have hQm : Q ∈ (cliquesAtVertex G V r v).1 := hsp.2.2.2 Q hQV hvQ hQc hQcl
    unfold findRCliqueDegLe at hnone
    have h1 := List.findSome?_eq_none_iff.mp hnone v ((Finset.mem_sort (· ≤ ·)).mpr hvV)
    change (cliquesAtVertex G V r v).1.head? = none at h1
    cases hl : (cliquesAtVertex G V r v).1 with
    | nil => rw [hl] at hQm; simp at hQm
    | cons _ _ => rw [hl] at h1; simp at h1

/-- Compact accounting stats for `imbalanceSolveNonBasic`. -/
structure ImbStats where
  rigidityCalls : ℕ := 0
  templateTrials : ℕ := 0
  descents : ℕ := 0
  endpointRotations : ℕ := 0
  portRecolorings : ℕ := 0
  switchStates : ℕ := 0
  deriving DecidableEq, Repr

/-- Helper: terminal regular `K_r`-free step (`r = 4` path square OR `trialSwaps` depth 3 OR `r = 3` `tryThreeCycle`)! -/
def imbalanceSolveNonBasic (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) : ℕ → (Fin N → Fin r) → Option (Fin N → Fin r) × ImbStats
  | 0, _ => (none, {})
  | fuel + 1, f =>
    match tryLocalMoves G V r f with
    | some c' => (some c', { switchStates := 1 })
    | none =>
      match findRCliqueDegLe G V r with
      | some Q =>
        let H := V \ Q
        if (Q.sort (· ≤ ·)).any (fun q => decide (degIn G H q = 0)) then
          let subResult := imbalanceSolveNonBasic G H r fuel f
          let res := subResult.1
          let st := subResult.2
          match res with
          | some g => (directListLift G V Q g, { st with descents := st.descents + 1 })
          | none => (none, st)
        else
          let portsResult := findNonBasicPortPair G V Q r
          let xy? := portsResult.1
          let rc := portsResult.2.1
          let tr := portsResult.2.2
          match xy? with
          | none => (none, { rigidityCalls := rc, templateTrials := tr })
          | some (x, y) =>
            if f x ≠ f y then
              let subResult := imbalanceSolveNonBasic (addEdge G x y) H r fuel f
              let res := subResult.1
              let st := subResult.2
              match res with
              | some g => (directListLift G V Q g, {
                  rigidityCalls := st.rigidityCalls + rc,
                  templateTrials := st.templateTrials + tr,
                  descents := st.descents + 1,
                  endpointRotations := st.endpointRotations,
                  portRecolorings := st.portRecolorings,
                  switchStates := st.switchStates })
              | none => (none, { st with rigidityCalls := st.rigidityCalls + rc, templateTrials := st.templateTrials + tr })
            else
              let P := Q.biUnion (fun q => nbrsIn G H q)
              let z := ((P.sort (· ≤ ·)).find? (fun w => decide (f w ≠ f x))).getD x
              match kempeSeparatePorts G H r f x y z with
              | Sum.inl f' =>
                (directListLift G V Q f', {
                  rigidityCalls := rc,
                  templateTrials := tr,
                  descents := 1,
                  portRecolorings := 1 })
              | Sum.inr f' =>
                let subResult := imbalanceSolveNonBasic (addEdge G x y) H r fuel f'
                let res := subResult.1
                let st := subResult.2
                match res with
                | some g => (directListLift G V Q g, {
                    rigidityCalls := st.rigidityCalls + rc,
                    templateTrials := st.templateTrials + tr,
                    descents := st.descents + 1,
                    endpointRotations := st.endpointRotations,
                    portRecolorings := st.portRecolorings + 1,
                    switchStates := st.switchStates })
                | none => (none, { st with rigidityCalls := st.rigidityCalls + rc, templateTrials := st.templateTrials + tr })
      | none =>
        -- Regular `K_r`-free case!
        if hr4 : r = 4 then
          let f4 : Fin N → Fin 4 := fun v => Fin.cast hr4 (f v)
          match findPathSquare6 G V with
          | some (a, b, c, d, e, z) =>
            let f' := separateSquareEnds G V f4 a b c d z
            let W : Finset (Fin N) := {b, c, d, e}
            let H := addEdge G a z
            if f' b = f' e then
              match directListLift G V W f' with
              | some c4 => (some (fun v => Fin.cast hr4.symm (c4 v)), { descents := 1, endpointRotations := 1 })
              | none => (none, { descents := 1, endpointRotations := 1 })
            else
              let subResult := imbalanceSolveNonBasic H (V \ W) 4 fuel f'
              let res := subResult.1
              let st := subResult.2
              match res with
              | some g4 =>
                match directListLift G V W g4 with
                | some c4 => (some (fun v => Fin.cast hr4.symm (c4 v)), {
                    st with descents := st.descents + 1, endpointRotations := st.endpointRotations + 1 })
                | none => (none, { st with descents := st.descents + 1, endpointRotations := st.endpointRotations + 1 })
              | none => (none, st)
          | none =>
            (trialSwaps G V r 3 f, { switchStates := 1 + V.card ^ 2 + V.card ^ 4 + V.card ^ 6 })
        else
          match trialSwaps G V r 3 f with
          | some c' => (some c', { switchStates := 1 + V.card ^ 2 + V.card ^ 4 + V.card ^ 6 })
          | none =>
            if hr3 : r = 3 then
              let f3 : Fin N → Fin 3 := fun v => Fin.cast hr3 (f v)
              match tryThreeCycle G V f3 with
              | some c3 => (some (fun v => Fin.cast hr3.symm (c3 v)), {
                  switchStates := 1 + V.card ^ 2 + V.card ^ 4 + V.card ^ 6 + V.card * (1 + V.card ^ 2) + V.card ^ 3 })
              | none => (none, { switchStates := 1 + V.card ^ 2 + V.card ^ 4 + V.card ^ 6 + V.card * (1 + V.card ^ 2) + V.card ^ 3 })
            else
              (none, { switchStates := 1 + V.card ^ 2 + V.card ^ 4 + V.card ^ 6 })

/-- Helper: lifting a near `r`-coloring on `V \ W` across a rainbow `r`-set `W` preserves `IsNearOn`! -/
lemma isNearOn_of_rainbow_lift (G : SimpleGraph (Fin N)) {V W : Finset (Fin N)} {r : ℕ}
    {g c' : Fin N → Fin r} (hnear : IsNearOn G (V \ W) r g)
    (hprop : IsProperOn G V r c')
    (hcc : ∀ i : Fin r, (colorClassOn V c' i).card = (colorClassOn (V \ W) g i).card + 1) :
    IsNearOn G V r c' := by
  obtain ⟨_, s, iS, iL, hne, hS, hL, hO⟩ := hnear
  refine ⟨hprop, s + 1, iS, iL, hne, by rw [hcc iS]; omega, by rw [hcc iL]; omega,
    fun j hjS hjL => by rw [hcc j, hO j hjS hjL]⟩

/-- Helper: deleting an `r`-clique `Q ⊆ V` from an equal `r`-coloring leaves an equal `r`-coloring on `V \ Q`! -/
lemma isEqualOn_sdiff_clique (G : SimpleGraph (Fin N)) {V Q : Finset (Fin N)} {r s : ℕ} {f : Fin N → Fin r}
    (hr : 1 ≤ r) (hcard : V.card = r * s) (heq : IsEqualOn G V r f)
    (hQV : Q ⊆ V) (hQc : Q.card = r) (hQcl : IsCliqueIn G Q) :
    (V \ Q).card = r * (s - 1) ∧ IsEqualOn G (V \ Q) r f := by
  have hQimg_eq : Q.image f = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    have hinj : Set.InjOn f (Q : Set (Fin N)) := fun u hu v hv heqf => by
      by_contra huv; exact heq.1 u (hQV hu) v (hQV hv) (hQcl u hu v hv huv) heqf
    rw [Finset.card_image_of_injOn hinj, hQc, Finset.card_univ, Fintype.card_fin]
  have hQcc1 : ∀ i : Fin r, (colorClassOn Q f i).card = 1 := fun i => by
    obtain ⟨q, hqQ, hfq⟩ := Finset.mem_image.mp (hQimg_eq.symm ▸ Finset.mem_univ i)
    refine Finset.card_eq_one.mpr ⟨q, Finset.Subset.antisymm ?_
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hqQ, hfq⟩))⟩
    intro u hu
    apply Finset.mem_singleton.mpr
    have ⟨huQ, hfu⟩ := Finset.mem_filter.mp hu
    by_contra huq
    exact heq.1 u (hQV huQ) q (hQV hqQ) (hQcl u huQ q hqQ huq) (hfu.trans hfq.symm)
  have hcc_sdiff : ∀ i : Fin r, (colorClassOn (V \ Q) f i).card + 1 = s := fun i => by
    have hsp : (colorClassOn V f i).card = (colorClassOn (V \ Q) f i).card + (colorClassOn Q f i).card := classCardSplit hQV f i
    rw [equalOn_class_card hr hcard heq i, hQcc1 i] at hsp; exact hsp.symm
  refine ⟨by rw [Finset.card_sdiff_of_subset hQV, hcard, hQc, Nat.mul_sub_left_distrib, Nat.mul_one],
    fun u hu v hv huv => heq.1 u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) huv,
    fun i j => by have h1 := hcc_sdiff i; have h2 := hcc_sdiff j; omega⟩

private lemma switchBoundMono {n m : ℕ} (h : n ≤ m) :
    1 + n ^ 2 + n ^ 4 + n ^ 6 + n * (1 + n ^ 2) + n ^ 3 ≤
    1 + m ^ 2 + m ^ 4 + m ^ 6 + m * (1 + m ^ 2) + m ^ 3 := by
  have h2 := Nat.pow_le_pow_left h 2
  have h3 := Nat.pow_le_pow_left h 3
  have h4 := Nat.pow_le_pow_left h 4
  have h6 := Nat.pow_le_pow_left h 6
  have hm := Nat.mul_le_mul h (Nat.add_le_add_left h2 1)
  omega

set_option maxHeartbeats 6000000 in
/-- **Main Correctness & Complexity Theorem for `imbalanceSolveNonBasic`**:
Whenever `¬ ((∀ v ∈ V, degIn G V v ≤ r) ∧ HasBasicDecomp G V r)`, `imbalanceSolveNonBasic`
ALWAYS succeeds and returns a near `r`-coloring within all polynomial accounting ceilings! -/
theorem imbalanceSolveNonBasic_spec (fuel : ℕ) :
    ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (V : Finset (Fin N)) (r s : ℕ) (f : Fin N → Fin r),
      V.card ≤ fuel → 3 ≤ r → V.card = r * s →
      HasOreOn G V (2 * r) → IsEqualOn G V r f →
      ¬ ((∀ v ∈ V, degIn G V v ≤ r) ∧ HasBasicDecomp G V r) →
      let res := imbalanceSolveNonBasic G V r fuel f
      (∃ c', res.1 = some c' ∧ IsNearOn G V r c') ∧
      res.2.descents ≤ V.card ∧
      res.2.endpointRotations ≤ res.2.descents ∧
      res.2.portRecolorings ≤ res.2.descents ∧
      res.2.rigidityCalls ≤ V.card * (V.card * V.card) ∧
      res.2.templateTrials ≤ res.2.rigidityCalls * (6 * (2 * 5 ^ 11 - 2) * V.card) ∧
      res.2.switchStates ≤ 1 + V.card ^ 2 + V.card ^ 4 + V.card ^ 6 + V.card * (1 + V.card ^ 2) + V.card ^ 3 := by
  induction fuel with
  | zero =>
    intro G _ V r s f hle _ _ _ _ hnot
    exfalso
    have hVe : V = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hVe
    exact hnot ⟨fun _ h => by simp at h, ⟨[], List.Pairwise.nil, rfl, fun _ h => by simp at h⟩⟩
  | succ fuel ih =>
    intro G _ V r s f hle hr hcard hOre heq hnot
    have hVne : V.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h; subst h
      exact hnot ⟨fun _ h => by simp at h, ⟨[], List.Pairwise.nil, rfl, fun _ h => by simp at h⟩⟩
    have hVpos : 1 ≤ V.card := Finset.card_pos.mpr hVne
    have hKfree_succ : ∀ K ⊆ V, K.card = r + 1 → ¬ IsCliqueIn G K := kFree_succ_of_properOn G heq.1
    rw [imbalanceSolveNonBasic]
    cases hloc : tryLocalMoves G V r f with
    | some c' =>
      dsimp only
      refine ⟨⟨c', rfl, tryLocalMoves_sound G (by omega) hcard heq hloc⟩,
        by omega, by omega, by omega, by omega, by omega, by omega⟩
    | none =>
      dsimp only
      have hDeg : ∀ v ∈ V, degIn G V v ≤ r := (tryLocalMoves_none_spec G hr hOre heq.1 hloc).2.2.1
      have hnotbd : ¬ HasBasicDecomp G V r := fun hbd => hnot ⟨hDeg, hbd⟩
      cases hQopt : findRCliqueDegLe G V r with
      | some Q =>
        dsimp only
        obtain ⟨hQV, hQc, hQcl⟩ := (findRCliqueDegLe_spec G (by omega) hDeg hKfree_succ).1 Q hQopt
        set H := V \ Q
        have hHcard_lt : H.card < V.card := by unfold H; rw [Finset.card_sdiff_of_subset hQV, hQc]; omega
        have hHle : H.card ≤ fuel := by omega
        have ⟨hHcard, heqH⟩ := isEqualOn_sdiff_clique G (by omega) hcard heq hQV hQc hQcl
        have hq_deg1 : ∀ q ∈ Q, degIn G H q ≤ 1 := fun q hq => by
          have hQsub : Q.erase q ⊆ nbrsIn G Q q := fun u hu =>
            (mem_nbrsIn G).mpr ⟨Finset.mem_of_mem_erase hu, hQcl q hq u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1.symm⟩
          have hge : r - 1 ≤ degIn G Q q := by have := Finset.card_le_card hQsub; rw [Finset.card_erase_of_mem hq, hQc] at this; exact this
          have hsp := degIn_sdiff G hQV q
          have hd := hDeg q (hQV hq)
          unfold H
          omega
        by_cases hmiss : (Q.sort (· ≤ ·)).any (fun q => decide (degIn G H q = 0)) = true
        · simp only [hmiss, ↓reduceIte]
          obtain ⟨q0, hq0_s, hq0_0⟩ := List.any_eq_true.mp hmiss
          have hq0Q : q0 ∈ Q := (Finset.mem_sort (· ≤ ·)).mp hq0_s
          have hq0_deg0 : degIn G H q0 = 0 := of_decide_eq_true hq0_0
          have hDegH : ∀ u ∈ H, degIn G H u ≤ r := fun u hu => le_trans (degIn_mono G Finset.sdiff_subset u) (hDeg u (Finset.sdiff_subset hu))
          have hOreH : HasOreOn G H (2 * r) := fun u hu v hv _ => by have := hDegH u hu; have := hDegH v hv; omega
          have hnotH : ¬ ((∀ u ∈ H, degIn G H u ≤ r) ∧ HasBasicDecomp G H r) := fun ⟨_, hbdH⟩ =>
            hnotbd (hasBasicDecomp_of_insert_part G hQV (Or.inl ⟨hQc, hQcl⟩) hbdH)
          have hrec := ih G H r (s - 1) f hHle hr hHcard hOreH heqH hnotH
          obtain ⟨g, hg_eq, hg_near⟩ := hrec.1
          rw [hg_eq]; dsimp only
          obtain ⟨c', hc'_lift, _, hc'_prop, hc'_cc⟩ :=
            directListLift_of_clique_nonmono G (by omega) hQV hQc hq_deg1 hg_near.1 (Or.inl ⟨q0, hq0Q, hq0_deg0⟩)
          have hHleV : H.card ≤ V.card := Finset.card_le_card Finset.sdiff_subset
          refine ⟨⟨c', hc'_lift, isNearOn_of_rainbow_lift G hg_near hc'_prop hc'_cc⟩,
            by have := hrec.2.1; omega, by have := hrec.2.2.1; omega, by have := hrec.2.2.2.1; omega,
            le_trans hrec.2.2.2.2.1 (Nat.mul_le_mul hHleV (Nat.mul_le_mul hHleV hHleV)),
            le_trans hrec.2.2.2.2.2.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hHleV)),
            le_trans hrec.2.2.2.2.2.2 (switchBoundMono hHleV)⟩
        · simp only [Bool.not_eq_true] at hmiss
          simp only [hmiss, Bool.false_eq_true, ↓reduceIte]
          have hall1 : ∀ q ∈ Q, degIn G H q = 1 := fun q hq => by
            have hne0 : degIn G H q ≠ 0 := fun h0 => by
              have hhit : (Q.sort (· ≤ ·)).any (fun x => decide (degIn G H x = 0)) = true :=
                List.any_eq_true.mpr ⟨q, (Finset.mem_sort (· ≤ ·)).mpr hq, decide_eq_true h0⟩
              rw [hmiss] at hhit; cases hhit
            have := hq_deg1 q hq; omega
          have hfp := findNonBasicPortPair_spec G hr hDeg hKfree_succ hnotbd hQV hQc hQcl hall1
          set fp := findNonBasicPortPair G V Q r
          obtain ⟨x, y, hxy_eq, hxP, hyP, hxy, hDeg_add, _, hnotbd_add⟩ := hfp.2.2
          change fp.1 = some (x, y) at hxy_eq
          rw [hxy_eq]; dsimp only
          set P := Q.biUnion (fun q => nbrsIn G H q)
          have hPH : P ⊆ H := fun u hu => by obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu; exact ((mem_nbrsIn G).mp hq).1
          have hPcard_le : P.card ≤ V.card := Finset.card_le_card (Finset.Subset.trans hPH Finset.sdiff_subset)
          have hHleV : H.card ≤ V.card := Finset.card_le_card Finset.sdiff_subset
          have hOre_add : HasOreOn (addEdge G x y) H (2 * r) := fun u hu v hv _ => by
            rw [two_mul]
            exact Nat.add_le_add (hDeg_add u hu) (hDeg_add v hv)
          have hnot_add : ¬ ((∀ u ∈ H, degIn (addEdge G x y) H u ≤ r) ∧ HasBasicDecomp (addEdge G x y) H r) :=
            fun ⟨_, hbd⟩ => hnotbd_add hbd
          have hrc_le : fp.2.1 ≤ V.card * V.card := le_trans hfp.1 (Nat.mul_le_mul hPcard_le hPcard_le)
          have hrc_sum : ∀ st_rc : ℕ, st_rc ≤ H.card * (H.card * H.card) → st_rc + fp.2.1 ≤ V.card * (V.card * V.card) := fun st_rc hst => by
            have h1 : H.card * (H.card * H.card) ≤ (V.card - 1) * (V.card * V.card) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul hHleV hHleV)
            have h2 : (V.card - 1) * (V.card * V.card) + V.card * V.card = V.card * (V.card * V.card) := by
              calc (V.card - 1) * (V.card * V.card) + V.card * V.card
                  = (V.card - 1 + 1) * (V.card * V.card) := by rw [Nat.add_mul, Nat.one_mul]
                _ = V.card * (V.card * V.card) := by rw [Nat.sub_add_cancel hVpos]
            exact (Nat.add_le_add (hst.trans h1) hrc_le).trans h2.le
          have htr_sum : ∀ st_rc st_tr : ℕ, st_tr ≤ st_rc * (6 * (2 * 5 ^ 11 - 2) * H.card) →
              st_tr + fp.2.2 ≤ (st_rc + fp.2.1) * (6 * (2 * 5 ^ 11 - 2) * V.card) := fun st_rc st_tr hst => by
            have h1 : st_tr ≤ st_rc * (6 * (2 * 5 ^ 11 - 2) * V.card) :=
              le_trans hst (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hHleV))
            rw [Nat.add_mul]
            exact Nat.add_le_add h1 hfp.2.1
          by_cases hfxy : f x ≠ f y
          · simp only [eq_true hfxy, ↓reduceIte]
            have heq_add : IsEqualOn (addEdge G x y) H r f := ⟨fun u hu v hv huv => by
              rcases huv with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact heqH.1 u hu v hv hG
              · exact hfxy
              · exact hfxy.symm, heqH.2⟩
            have hrec := ih (addEdge G x y) H r (s - 1) f hHle hr hHcard hOre_add heq_add hnot_add
            obtain ⟨g, hg_eq, hg_near⟩ := hrec.1
            rw [hg_eq]; dsimp only
            have hg_propG : IsProperOn G H r g := fun u hu v hv huv => hg_near.1 u hu v hv (Or.inl huv)
            have hg_xy : g x ≠ g y := hg_near.1 x (hPH hxP) y (hPH hyP) (Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩)
            obtain ⟨q1, hq1Q, hxq1⟩ := Finset.mem_biUnion.mp hxP
            obtain ⟨q2, hq2Q, hyq2⟩ := Finset.mem_biUnion.mp hyP
            obtain ⟨c', hc'_lift, _, hc'_prop, hc'_cc⟩ :=
              directListLift_of_clique_nonmono G (by omega) hQV hQc hq_deg1 hg_propG
                (Or.inr ⟨q1, hq1Q, q2, hq2Q, x, hxq1, y, hyq2, hg_xy⟩)
            have hg_nearG : IsNearOn G H r g := ⟨hg_propG, hg_near.2⟩
            refine ⟨⟨c', hc'_lift, isNearOn_of_rainbow_lift G hg_nearG hc'_prop hc'_cc⟩,
              by have := hrec.2.1; omega, by have := hrec.2.2.1; omega, by have := hrec.2.2.2.1; omega,
              hrc_sum _ hrec.2.2.2.2.1, htr_sum _ _ hrec.2.2.2.2.2.1,
              le_trans hrec.2.2.2.2.2.2 (switchBoundMono hHleV)⟩
          · rw [ite_eq_right hfxy]
            have hfx_eq : f x = f y := not_not.mp hfxy
            -- Since `Q` is rainbow under `f`, some `q0 ∈ Q` has `f q0 = f x`, and its port `z0 ∈ P` satisfies `f z0 ≠ f x`!
            have hex_z : ∃ z ∈ P, f z ≠ f x := by
              have hinj : Set.InjOn f (Q : Set (Fin N)) := fun u hu v hv heqf => by
                by_contra huv
                exact heq.1 u (hQV hu) v (hQV hv) (hQcl u hu v hv huv) heqf
              have hQimg : Q.image f = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
                rw [Finset.card_image_of_injOn hinj, hQc, Finset.card_univ, Fintype.card_fin])
              obtain ⟨q0, hq0Q, hfq0⟩ := Finset.mem_image.mp (hQimg.symm ▸ Finset.mem_univ (f x))
              have hzpos : 0 < (nbrsIn G H q0).card := by
                rw [show (nbrsIn G H q0).card = 1 from hall1 q0 hq0Q]
                exact Nat.zero_lt_one
              obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hzpos
              exact ⟨z0, Finset.mem_biUnion.mpr ⟨q0, hq0Q, hz0⟩,
                fun hbad => heq.1 q0 (hQV hq0Q) z0 (Finset.sdiff_subset ((mem_nbrsIn G).mp hz0).1) ((mem_nbrsIn G).mp hz0).2 (hfq0.trans hbad.symm)⟩
            have hz_found : ∃ z : Fin N, (P.sort (· ≤ ·)).find? (fun w => decide (f w ≠ f x)) = some z := by
              cases hfz : (P.sort (· ≤ ·)).find? (fun w => decide (f w ≠ f x)) with
              | some z => exact ⟨z, rfl⟩
              | none =>
                exfalso; obtain ⟨z0, hz0P, hfz0⟩ := hex_z
                exact List.find?_eq_none.mp hfz z0 ((Finset.mem_sort (· ≤ ·)).mpr hz0P) (decide_eq_true hfz0)
            obtain ⟨z, hz_eq⟩ := hz_found
            have hzP : z ∈ P := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hz_eq)
            have hz_test := List.find?_some hz_eq
            have hfz_ne : f z ≠ f x := of_decide_eq_true hz_test
            have hz_get : ((P.sort (· ≤ ·)).find? (fun w => decide (f w ≠ f x))).getD x = z := by rewrite [hz_eq]; rfl
            rw [hz_get]
            have hDegH : ∀ u ∈ H, degIn G H u ≤ r := fun u hu => le_trans (degIn_mono G Finset.sdiff_subset u) (hDeg u (Finset.sdiff_subset hu))
            have hport_d : ∀ w ∈ P, degIn G H w ≤ r - 1 := fun w hw => by
              obtain ⟨q, hqQ, hqw⟩ := Finset.mem_biUnion.mp hw
              have hq_pos : 1 ≤ degIn G Q w := Finset.card_pos.mpr ⟨q, (mem_nbrsIn G).mpr ⟨hqQ, ((mem_nbrsIn G).mp hqw).2.symm⟩⟩
              have hsp := degIn_sdiff G hQV w; have hd := hDeg w (Finset.sdiff_subset (hPH hw)); unfold H; omega
            have hks := kempeSeparatePorts_spec G hr hHcard heqH hDegH (hPH hxP) (hPH hyP) (hPH hzP)
              (hport_d x hxP) (hport_d y hyP) hxy hfx_eq hfz_ne
            cases hkem : kempeSeparatePorts G H r f x y z with
            | inl f' =>
              rw [hkem] at hks; dsimp only at hks ⊢
              obtain ⟨hf'_near, hsep⟩ := hks
              obtain ⟨q1, hq1Q, hxq1⟩ := Finset.mem_biUnion.mp hxP
              obtain ⟨q2, hq2Q, hyq2⟩ := Finset.mem_biUnion.mp hyP
              obtain ⟨q3, hq3Q, hzq3⟩ := Finset.mem_biUnion.mp hzP
              have hnonm : ∃ qa ∈ Q, ∃ qb ∈ Q, ∃ u ∈ nbrsIn G H qa, ∃ v ∈ nbrsIn G H qb, f' u ≠ f' v := by
                rcases hsep with h1 | h2 | h3
                · exact ⟨q1, hq1Q, q2, hq2Q, x, hxq1, y, hyq2, h1⟩
                · exact ⟨q1, hq1Q, q3, hq3Q, x, hxq1, z, hzq3, h2⟩
                · exact ⟨q2, hq2Q, q3, hq3Q, y, hyq2, z, hzq3, h3⟩
              obtain ⟨c', hc'_lift, _, hc'_prop, hc'_cc⟩ :=
                directListLift_of_clique_nonmono G (by omega) hQV hQc hq_deg1 hf'_near.1 (Or.inr hnonm)
              refine ⟨⟨c', hc'_lift, isNearOn_of_rainbow_lift G hf'_near hc'_prop hc'_cc⟩,
                by omega, by omega, by omega,
                le_trans hrc_le (Nat.le_mul_of_pos_left _ hVpos), hfp.2.1, by omega⟩
            | inr f' =>
              rw [hkem] at hks; dsimp only at hks ⊢
              have hrec := ih (addEdge G x y) H r (s - 1) f' hHle hr hHcard hOre_add hks hnot_add
              obtain ⟨g, hg_eq, hg_near⟩ := hrec.1
              rw [hg_eq]; dsimp only
              have hg_propG : IsProperOn G H r g := fun u hu v hv huv => hg_near.1 u hu v hv (Or.inl huv)
              have hg_xy : g x ≠ g y := hg_near.1 x (hPH hxP) y (hPH hyP) (Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩)
              obtain ⟨q1, hq1Q, hxq1⟩ := Finset.mem_biUnion.mp hxP
              obtain ⟨q2, hq2Q, hyq2⟩ := Finset.mem_biUnion.mp hyP
              obtain ⟨c', hc'_lift, _, hc'_prop, hc'_cc⟩ :=
                directListLift_of_clique_nonmono G (by omega) hQV hQc hq_deg1 hg_propG
                  (Or.inr ⟨q1, hq1Q, q2, hq2Q, x, hxq1, y, hyq2, hg_xy⟩)
              have hg_nearG : IsNearOn G H r g := ⟨hg_propG, hg_near.2⟩
              refine ⟨⟨c', hc'_lift, isNearOn_of_rainbow_lift G hg_nearG hc'_prop hc'_cc⟩,
                by have := hrec.2.1; omega, by have := hrec.2.2.1; omega, by have := hrec.2.2.2.1; omega,
                hrc_sum _ hrec.2.2.2.2.1, htr_sum _ _ hrec.2.2.2.2.2.1,
                le_trans hrec.2.2.2.2.2.2 (switchBoundMono hHleV)⟩
      | none =>
        dsimp only
        have hKr_free : ∀ K ⊆ V, K.card = r → ¬ IsCliqueIn G K :=
          (findRCliqueDegLe_spec G (by omega) hDeg hKfree_succ).2 hQopt
        obtain ⟨hreg, _, _, _⟩ := regular_of_Kfree_no_local G hr hOre heq.1 hKr_free hloc
        by_cases hr4 : r = 4
        · rw [dite_eq_left hr4]
          subst r
          have hcast4 : (fun v => Fin.cast (show 4 = 4 from rfl) (f v)) = f := rfl
          rw [hcast4]
          cases hsq_opt : findPathSquare6 G V with
          | some tup =>
            obtain ⟨a, b, c, d, e, z⟩ := tup
            dsimp only
            have hsq := (findPathSquare6_spec G (V := V)).1 a b c d e z hsq_opt
            obtain ⟨hf'_eq, hf'_az⟩ := separateSquareEnds_spec G hOre heq hKr_free hloc hsq
            set f' := separateSquareEnds G V f a b c d z
            set W : Finset (Fin N) := {b, c, d, e}
            set H := addEdge G a z
            obtain ⟨hDegH, _, hnotbdH⟩ := pathSquare_descent_nonbasic G hreg hKr_free hnotbd hsq
            obtain ⟨hnd, hmem, ha1, ha2⟩ := id hsq
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
            obtain ⟨_, ⟨hbc, hbd, hbe, _⟩, ⟨hcd, hce, _⟩, ⟨hde, _⟩, _⟩ := hnd
            have hWV : W ⊆ V := Finset.insert_subset (hmem b (by simp))
              (Finset.insert_subset (hmem c (by simp)) (Finset.insert_subset (hmem d (by simp)) (Finset.singleton_subset_iff.mpr (hmem e (by simp)))))
            have hWc : W.card = 4 := by
              unfold W
              rw [Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]), Finset.card_insert_of_notMem (by simp [hcd, hce]),
                  Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
            have hpropH : IsProperOn H (V \ W) 4 f' := fun u hu v hv huv => by
              rcases huv with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact hf'_eq.1 u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) hG
              · exact hf'_az
              · exact hf'_az.symm
            -- Compute `colorClassOn (V \ W) f' j` from `W = {b, c, d, e}` (where `b, c, d` is a triangle and `e` sees `c, d`)!
            have hf'bc : f' b ≠ f' c := hf'_eq.1 b (hmem b (by simp)) c (hmem c (by simp)) (ha1 1 (by simp))
            have hf'bd : f' b ≠ f' d := hf'_eq.1 b (hmem b (by simp)) d (hmem d (by simp)) (ha2 1 (by simp))
            have hf'cd : f' c ≠ f' d := hf'_eq.1 c (hmem c (by simp)) d (hmem d (by simp)) (ha1 2 (by simp))
            have hf'ec : f' e ≠ f' c := (hf'_eq.1 c (hmem c (by simp)) e (hmem e (by simp)) (ha2 2 (by simp))).symm
            have hf'ed : f' e ≠ f' d := (hf'_eq.1 d (hmem d (by simp)) e (hmem e (by simp)) (ha1 3 (by simp))).symm
            have hspW : ∀ j : Fin 4, (colorClassOn (V \ W) f' j).card + (colorClassOn W f' j).card = s :=
              fun j => (classCardSplit hWV f' j).symm.trans (equalOn_class_card (by omega) hcard hf'_eq j)
            have hWsum (j : Fin 4) : (colorClassOn W f' j).card =
                (if f' b = j then 1 else 0) + ((if f' c = j then 1 else 0) +
                  ((if f' d = j then 1 else 0) + (if f' e = j then 1 else 0))) := by
              unfold colorClassOn W
              rw [Finset.card_filter, Finset.sum_insert (by simp [hbc, hbd, hbe]),
                Finset.sum_insert (by simp [hcd, hce]), Finset.sum_insert (by simp [hde]),
                Finset.sum_singleton]
            by_cases hbe_col : f' b = f' e
            · simp only [eq_true hbe_col, ↓reduceIte]
              obtain ⟨c4, hc4_lift, _, hc4_prop, hc4_cc⟩ := liftPathSquare4_spec G hDeg hsq hpropH
              rw [hc4_lift]; dsimp only
              -- Find the 4th color `δ` absent from `{f' b, f' c, f' d}`:
              have h4th : ∃ δ : Fin 4, δ ≠ f' b ∧ δ ≠ f' c ∧ δ ≠ f' d := by
                have hcard1 : ((Finset.univ : Finset (Fin 4)) \ {f' b, f' c, f' d}).card = 1 := by
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                      Finset.card_insert_of_notMem (by simp [hf'bc, hf'bd]), Finset.card_pair hf'cd]
                obtain ⟨δ, hδ⟩ := Finset.card_eq_one.mp hcard1
                have hδm : δ ∈ (Finset.univ : Finset (Fin 4)) \ {f' b, f' c, f' d} := by rw [hδ]; simp
                have h2 := (Finset.mem_sdiff.mp hδm).2
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2; exact ⟨δ, h2⟩
              obtain ⟨δ, hδb, hδc, hδd⟩ := h4th
              have hWcc : ∀ j : Fin 4, (colorClassOn W f' j).card =
                  if j = f' b then 2 else if j = δ then 0 else 1 := fun j => by
                rw [hWsum, ← hbe_col]
                by_cases hjb : j = f' b
                · subst j
                  simp [hf'bc.symm, hf'bd.symm]
                by_cases hjc : j = f' c
                · subst j
                  simp [hf'bc, hf'bc.symm, hf'cd.symm, hδc.symm]
                by_cases hjd : j = f' d
                · subst j
                  simp [hf'bd, hf'bd.symm, hf'cd, hδd.symm]
                have hjδ : j = δ :=
                  fourthColor hδb.symm hf'bc hf'bd hδc hδd hf'cd hjb hjc hjd
                subst j
                simp [hδb, hδb.symm, hδc.symm, hδd.symm]
              have hnear4 : IsNearOn G V 4 c4 := by
                refine ⟨hc4_prop, s, f' b, δ, hδb.symm, ?_, ?_, fun j hjb hjδ => ?_⟩
                · have hs := hspW (f' b)
                  rw [hWcc, ite_eq_left (show f' b = f' b from rfl)] at hs
                  rw [hc4_cc]
                  exact hs
                · have hs := hspW δ
                  rw [hWcc, ite_eq_right hδb, ite_eq_left (show δ = δ from rfl)] at hs
                  rw [hc4_cc]
                  exact congrArg Nat.succ hs
                · have hs := hspW j
                  rw [hWcc, ite_eq_right hjb, ite_eq_right hjδ] at hs
                  rw [hc4_cc]
                  exact hs
              refine ⟨⟨c4, rfl, hnear4⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩
            · simp only [eq_false hbe_col, ↓reduceIte]
              -- `f' b, f' c, f' d, f' e` are ALL 4 DISTINCT colors of `Fin 4`, so `f'` is `IsEqualOn H (V \ W) 4`!
              have hWcc1 : ∀ j : Fin 4, (colorClassOn W f' j).card = 1 := fun j => by
                rw [hWsum]
                by_cases hjb : j = f' b
                · subst j
                  simp [hf'bc.symm, hf'bd.symm, Ne.symm hbe_col]
                by_cases hjc : j = f' c
                · subst j
                  simp [hf'bc, hf'cd.symm, hf'ec]
                by_cases hjd : j = f' d
                · subst j
                  simp [hf'bd, hf'cd, hf'ed]
                have hje : j = f' e :=
                  fourthColor hbe_col hf'bc hf'bd hf'ec hf'ed hf'cd hjb hjc hjd
                subst j
                simp [hbe_col, hf'ec.symm, hf'ed.symm]
              have heqH : IsEqualOn H (V \ W) 4 f' :=
                ⟨hpropH, fun i j => by have h1 := hspW i; have h2 := hspW j; rw [hWcc1 i] at h1; rw [hWcc1 j] at h2; omega⟩
              have hVWcard : (V \ W).card = 4 * (s - 1) := by
                rw [Finset.card_sdiff_of_subset hWV, hcard, hWc, Nat.mul_sub_left_distrib, Nat.mul_one]
              have hVWle : (V \ W).card ≤ fuel := by rw [Finset.card_sdiff_of_subset hWV, hWc]; omega
              have hVWleV : (V \ W).card ≤ V.card := Finset.card_le_card Finset.sdiff_subset
              have hOreH : HasOreOn H (V \ W) 8 := fun u hu v hv _ =>
                Nat.add_le_add (hDegH u hu) (hDegH v hv)
              have hrec := ih H (V \ W) 4 (s - 1) f' hVWle (by omega) hVWcard hOreH heqH (fun ⟨_, hbd⟩ => hnotbdH hbd)
              obtain ⟨g4, hg4_eq, hg4_near⟩ := hrec.1
              rw [hg4_eq]; dsimp only
              obtain ⟨c4, hc4_lift, _, hc4_prop, hc4_cc⟩ := liftPathSquare4_spec G hDeg hsq hg4_near.1
              rw [hc4_lift]; dsimp only
              have hg4_nearG : IsNearOn G (V \ W) 4 g4 := ⟨fun u hu v hv huv => hg4_near.1 u hu v hv (Or.inl huv), hg4_near.2⟩
              refine ⟨⟨c4, rfl, isNearOn_of_rainbow_lift G hg4_nearG hc4_prop hc4_cc⟩,
                (Nat.add_le_add_right hrec.2.1 1).trans (by
                  rw [Finset.card_sdiff_of_subset hWV, hWc]
                  omega),
                Nat.add_le_add_right hrec.2.2.1 1,
                hrec.2.2.2.1.trans (Nat.le_add_right _ 1),
                le_trans hrec.2.2.2.2.1 (Nat.mul_le_mul hVWleV (Nat.mul_le_mul hVWleV hVWleV)),
                le_trans hrec.2.2.2.2.2.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hVWleV)),
                le_trans hrec.2.2.2.2.2.2 (switchBoundMono hVWleV)⟩
          | none =>
            dsimp only
            cases hts : trialSwaps G V 4 3 f with
            | some c' =>
              refine ⟨⟨c', rfl, trialSwaps_sound G (by omega) hcard 3 f c' heq hts⟩,
                by omega, by omega, by omega, by omega, by omega, by omega⟩
            | none =>
              exfalso
              obtain ⟨a, b, c, d, e, z, hsq⟩ := exists_pathSquare6_r4 G hOre heq hKr_free hVne hts
              exact (findPathSquare6_spec G (V := V)).2 hsq_opt a b c d e z hsq
        · rw [dite_eq_right hr4]
          cases hts : trialSwaps G V r 3 f with
          | some c' =>
            dsimp only
            refine ⟨⟨c', rfl, trialSwaps_sound G (by omega) hcard 3 f c' heq hts⟩,
              by omega, by omega, by omega, by omega, by omega, by omega⟩
          | none =>
            dsimp only
            by_cases hr3 : r = 3
            · rw [dite_eq_left hr3]
              subst r
              have hcast3 : (fun v => Fin.cast (show 3 = 3 from rfl) (f v)) = f := rfl
              rw [hcast3]
              cases htc : tryThreeCycle G V f with
              | some c3 =>
                dsimp only
                refine ⟨⟨c3, rfl, tryThreeCycle_sound G hcard htc⟩,
                  by omega, by omega, by omega, by omega, by omega, by omega⟩
              | none =>
                exfalso
                exact tryThreeCycle_complete G hOre heq hKr_free hVne (trialSwaps_none_mono G (by omega) hts) htc
            · exfalso
              by_cases hr5 : r = 5
              · subst hr5
                exact hnotbd (regular_Kfree_r5_hasBasicDecomp G hOre heq hKr_free (trialSwaps_none_mono G (by omega) hts))
              · exact no_regular_Kfree_r_ge_6 G (by omega) hOre heq hKr_free hVne (trialSwaps_none_mono G (by omega) hts)

private lemma equalCard {G : SimpleGraph (Fin N)} {V : Finset (Fin N)}
    {r : ℕ} {f : Fin N → Fin r} (h : IsEqualOn G V r f) (i : Fin r) :
    V.card = r * (colorClassOn V f i).card := by
  calc V.card = ∑ j : Fin r, (colorClassOn V f j).card := (sum_colorClassOn_card V f).symm
    _ = ∑ _j : Fin r, (colorClassOn V f i).card := Finset.sum_congr rfl (fun j _ => h.2 j i)
    _ = r * (colorClassOn V f i).card := by simp

/-- **Proof of KK09 Theorem 22 / KK10 Theorem 4 (`IsRigidOn ↔ Δ ≤ r ∧ HasBasicDecomp`)**! -/
theorem isRigidOn_iff_hasBasicDecomp (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r) (hOre : HasOreOn G V (2 * r))
    (hKfree : ∀ K ⊆ V, K.card = r + 1 → ¬ IsCliqueIn G K) :
    IsRigidOn G V r ↔ (∀ v ∈ V, degIn G V v ≤ r) ∧ HasBasicDecomp G V r := by
  constructor
  · intro hrig
    obtain ⟨⟨f, hfprop⟩, hall_eq⟩ := hrig
    have hfeq : IsEqualOn G V r f := hall_eq f hfprop
    have hs := equalCard hfeq ⟨0, by omega⟩
    by_contra hnot
    obtain ⟨⟨c', _, hc'_near⟩, _⟩ :=
      imbalanceSolveNonBasic_spec V.card G V r (colorClassOn V f ⟨0, by omega⟩).card f (le_refl _) hr hs hOre hfeq hnot
    have hc'_eq : IsEqualOn G V r c' := hall_eq c' hc'_near.1
    obtain ⟨_, s0, iS, iL, _, hS, hL, _⟩ := hc'_near
    have := hc'_eq.2 iS iL; omega
  · rintro ⟨_, hbd⟩
    exact isRigidOn_of_hasBasicDecomp G hr hOre hKfree hbd

/-- Full subset-level imbalance solver returning `Option (Fin N → Fin r) × EqualityCost`! -/
def imbalanceSolveOn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (f : Fin N → Fin r) : Option (Fin N → Fin r) × EqualityCost :=
  let basicResult := isBasicDecomposable G V r
  let isBd := basicResult.1
  let dc := basicResult.2
  if isBd then
    (none, {
      reductions := 0, pairAugmentations := 0, strictCalls := 0, insertions := 0,
      threeColorChildren := 0, nearRepairs := 0, movePaths := 0, circuitStarts := 0,
      vacancyShifts := 0, fourAccessCalls := 0, cleaningExchanges := 0, replacementBicliques := 0,
      triangleRemovals := 0, candidateEdits := 0, orientTransitions := 0,
      rigidityCalls := 1, templateTrials := dc.templateTrials, descents := 0,
      endpointRotations := 0, portRecolorings := 0, switchStates := 0,
      probes := dc.probes, scans := dc.scans, wordOps := dc.probes + dc.scans + dc.templateTrials + 1 })
  else
    let subResult := imbalanceSolveNonBasic G V r V.card f
    let res := subResult.1
    let st := subResult.2
    let rc := st.rigidityCalls + 1
    let tr := st.templateTrials + dc.templateTrials
    let pr := rc * (V.card ^ 3 / 2 + 11 * 6 * (2 * 5 ^ 11 - 2) * V.card) + st.switchStates * (8 * V.card ^ 3)
    let sc := rc * (2 * V.card) + st.switchStates * (8 * V.card ^ 3)
    (res, {
      reductions := 0, pairAugmentations := 0, strictCalls := 0, insertions := 0,
      threeColorChildren := 0, nearRepairs := 0, movePaths := 0, circuitStarts := 0,
      vacancyShifts := 0, fourAccessCalls := 0, cleaningExchanges := 0, replacementBicliques := 0,
      triangleRemovals := 0, candidateEdits := 0, orientTransitions := 0,
      rigidityCalls := rc, templateTrials := tr, descents := st.descents,
      endpointRotations := st.endpointRotations, portRecolorings := st.portRecolorings,
      switchStates := st.switchStates, probes := pr, scans := sc, wordOps := pr + sc + tr + 1 })

private lemma lePower {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : n ≤ n ^ k := by
  have h : n ^ 1 ≤ n ^ k := Nat.pow_le_pow_right hn hk
  rw [Nat.pow_one] at h
  exact h

private lemma wordBound {p s t m : ℕ} (hm : 1 ≤ m)
    (hp : p ≤ 2 ^ 50 * m ^ 12) (hs : s ≤ 2 ^ 50 * m ^ 12) (ht : t ≤ 2 ^ 42 * m ^ 6) :
    p + s + t + 1 ≤ 2 ^ 60 * m ^ 20 := by
  have h12 : m ^ 12 ≤ m ^ 20 := Nat.pow_le_pow_right hm (by omega)
  have h6 : m ^ 6 ≤ m ^ 20 := Nat.pow_le_pow_right hm (by omega)
  have h1 : 1 ≤ m ^ 20 := Nat.one_le_pow 20 m hm
  calc p + s + t + 1
      ≤ 2 ^ 50 * m ^ 20 + 2 ^ 50 * m ^ 20 + 2 ^ 42 * m ^ 20 + m ^ 20 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (hp.trans (Nat.mul_le_mul_left _ h12)) (hs.trans (Nat.mul_le_mul_left _ h12)))
          (ht.trans (Nat.mul_le_mul_left _ h6))) h1
    _ = (2 ^ 50 + 2 ^ 50 + 2 ^ 42 + 1) * m ^ 20 := by
      simp only [Nat.add_mul, Nat.one_mul]
    _ ≤ 2 ^ 60 * m ^ 20 := Nat.mul_le_mul_right _ (by norm_num)

set_option maxHeartbeats 2400000 in
theorem imbalanceSolveOn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r}
    (hr : 3 ≤ r) (hOre : HasOreOn G V (2 * r)) (heq : IsEqualOn G V r f) :
    let res := imbalanceSolveOn G V r f
    (res.1 = none ↔ IsRigidOn G V r) ∧
    (∀ c', res.1 = some c' → IsNearOn G V r c') ∧
    (1 ≤ V.card → res.2.Valid V.card) := by
  have hKfree : ∀ K ⊆ V, K.card = r + 1 → ¬ IsCliqueIn G K := kFree_succ_of_properOn G heq.1
  have hbd_sp := isBasicDecomposable_spec G hr hKfree
  have hrig_iff := isRigidOn_iff_hasBasicDecomp G hr hOre hKfree
  simp only [imbalanceSolveOn]
  set bd := isBasicDecomposable G V r
  have htr_dc : bd.2.templateTrials ≤ 6 * (2 * 5 ^ 11 - 2) * V.card := hbd_sp.2.1
  have hsc_dc : bd.2.scans ≤ 2 * V.card := hbd_sp.2.2.1
  have hpr_dc : bd.2.probes ≤ V.card ^ 3 / 2 + 11 * bd.2.templateTrials := hbd_sp.2.2.2
  by_cases hbd1 : bd.1 = true
  · rw [ite_eq_left hbd1]
    have hrig : IsRigidOn G V r := hrig_iff.mpr (hbd_sp.1.mp hbd1)
    refine ⟨⟨fun _ => hrig, fun _ => rfl⟩, (fun _ h => by cases h), fun hV1 => ?_⟩
    dsimp only [EqualityCost.Valid]
    have hM1 : 1 ≤ 2 * V.card := by omega
    have hM_ge : V.card ≤ 2 * V.card := by omega
    have hconst : 6 * (2 * 5 ^ 11 - 2) ≤ 2 ^ 30 := by norm_num
    have htr_le : bd.2.templateTrials ≤ 2 ^ 30 * V.card := le_trans htr_dc (Nat.mul_le_mul_right V.card hconst)
    have ht : bd.2.templateTrials ≤ 2 ^ 42 * (2 * V.card) ^ 6 :=
      htr_le.trans (Nat.mul_le_mul (by norm_num) (hM_ge.trans (lePower hM1 (by omega))))
    have hp : bd.2.probes ≤ 2 ^ 50 * (2 * V.card) ^ 12 := by
      have h3 : V.card ^ 3 ≤ (2 * V.card) ^ 12 :=
        (Nat.pow_le_pow_left hM_ge 3).trans (Nat.pow_le_pow_right hM1 (by omega))
      have h1 : V.card ≤ (2 * V.card) ^ 12 := hM_ge.trans (lePower hM1 (by omega))
      calc bd.2.probes
          ≤ (2 * V.card) ^ 12 + 11 * (2 ^ 30 * (2 * V.card) ^ 12) :=
            hpr_dc.trans (Nat.add_le_add ((Nat.div_le_self _ _).trans h3)
              (Nat.mul_le_mul_left _ (htr_le.trans (Nat.mul_le_mul_left _ h1))))
        _ = (1 + 11 * 2 ^ 30) * (2 * V.card) ^ 12 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 11]
        _ ≤ 2 ^ 50 * (2 * V.card) ^ 12 := Nat.mul_le_mul_right _ (by norm_num)
    have hs : bd.2.scans ≤ 2 ^ 50 * (2 * V.card) ^ 12 :=
      (hsc_dc.trans (lePower hM1 (by omega : 1 ≤ 12))).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    have hr1 : 1 ≤ 16 * (2 * V.card) ^ 3 :=
      (Nat.one_le_pow 3 _ hM1).trans (Nat.le_mul_of_pos_left _ (by omega))
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      hr1, ht, by omega, by omega, by omega, by omega, hp, hs, wordBound hM1 hp hs ht⟩
  · rw [ite_eq_right hbd1]
    have hnot : ¬ ((∀ v ∈ V, degIn G V v ≤ r) ∧ HasBasicDecomp G V r) :=
      fun h => hbd1 (hbd_sp.1.mpr h)
    have hnot_rig : ¬ IsRigidOn G V r := fun hr' => hnot (hrig_iff.mp hr')
    have hs := equalCard heq ⟨0, by omega⟩
    have hnb := imbalanceSolveNonBasic_spec V.card G V r (colorClassOn V f ⟨0, by omega⟩).card f (le_refl _) hr hs hOre heq hnot
    obtain ⟨c', hc'_eq, hc'_near⟩ := hnb.1
    set st := (imbalanceSolveNonBasic G V r V.card f).2
    refine ⟨⟨(fun h => by rw [hc'_eq] at h; cases h), fun hr' => absurd hr' hnot_rig⟩,
      fun c0 hc0 => by rw [hc'_eq, Option.some.injEq] at hc0; subst hc0; exact hc'_near,
      fun hV1 => ?_⟩
    dsimp only [EqualityCost.Valid]
    set n := V.card
    set M := 2 * n
    have hn1 : 1 ≤ n := hV1
    have hM1 : 1 ≤ M := by unfold M; omega
    have hconst : 6 * (2 * 5 ^ 11 - 2) ≤ 2 ^ 30 := by norm_num
    have hrc_b : st.rigidityCalls + 1 ≤ 2 * n ^ 3 := by
      have h1 : st.rigidityCalls ≤ n * (n * n) := hnb.2.2.2.2.1
      have hn3 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
      have hmul : n * (n * n) = n ^ 3 := by ring
      omega
    have htr_b : st.templateTrials + bd.2.templateTrials ≤ 2 ^ 31 * n ^ 4 := by
      have h1 := hnb.2.2.2.2.2.1
      calc st.templateTrials + bd.2.templateTrials
          ≤ (st.rigidityCalls + 1) * (6 * (2 * 5 ^ 11 - 2) * n) := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add h1 htr_dc
        _ ≤ (2 * n ^ 3) * (2 ^ 30 * n) := Nat.mul_le_mul hrc_b (Nat.mul_le_mul_right n hconst)
        _ = 2 ^ 31 * n ^ 4 := by ring
    have hsw_b : st.switchStates ≤ 7 * n ^ 6 := by
      have h1 : st.switchStates ≤ 1 + n ^ 2 + n ^ 4 + n ^ 6 + n * (1 + n ^ 2) + n ^ 3 :=
        hnb.2.2.2.2.2.2
      have h1n : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n (by omega)
      have h2n : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right hn1 (by omega)
      have h3n : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn1 (by omega)
      have h4n : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn1 (by omega)
      have h1p : n * (1 + n ^ 2) ≤ 2 * n ^ 6 := by
        calc n * (1 + n ^ 2) = n + n ^ 3 := by ring
          _ ≤ n ^ 6 + n ^ 6 := Nat.add_le_add (lePower hn1 (by omega)) h3n
          _ = 2 * n ^ 6 := by ring
      omega
    have hn_le_M : n ≤ M := by unfold M; omega
    have hpow : ∀ a b : ℕ, a ≤ b → n ^ a ≤ M ^ b := fun a b hab =>
      le_trans (Nat.pow_le_pow_right hn1 hab) (Nat.pow_le_pow_left hn_le_M b)
    have hpr_b : (st.rigidityCalls + 1) * (n ^ 3 / 2 + 11 * 6 * (2 * 5 ^ 11 - 2) * n) + st.switchStates * (8 * n ^ 3) ≤
        2 ^ 40 * M ^ 12 := by
      have hpart1 : (st.rigidityCalls + 1) * (n ^ 3 / 2 + 11 * 6 * (2 * 5 ^ 11 - 2) * n) ≤ 2 ^ 36 * M ^ 12 := by
        have hA : n ^ 3 / 2 + 11 * 6 * (2 * 5 ^ 11 - 2) * n ≤ 2 ^ 35 * n ^ 3 := by
          have hn13 : n ≤ n ^ 3 := lePower hn1 (by omega)
          have hc11 : 11 * 6 * (2 * 5 ^ 11 - 2) ≤ 2 ^ 34 := by norm_num
          calc n ^ 3 / 2 + 11 * 6 * (2 * 5 ^ 11 - 2) * n ≤ n ^ 3 + 2 ^ 34 * n ^ 3 := by
                exact Nat.add_le_add (Nat.div_le_self _ _) (Nat.mul_le_mul hc11 hn13)
            _ = (1 + 2 ^ 34) * n ^ 3 := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ 2 ^ 35 * n ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
        calc (st.rigidityCalls + 1) * (n ^ 3 / 2 + 11 * 6 * (2 * 5 ^ 11 - 2) * n)
            ≤ (2 * n ^ 3) * (2 ^ 35 * n ^ 3) := Nat.mul_le_mul hrc_b hA
          _ = 2 ^ 36 * n ^ 6 := by ring
          _ ≤ 2 ^ 36 * M ^ 12 := Nat.mul_le_mul_left _ (hpow 6 12 (by omega))
      have hpart2 : st.switchStates * (8 * n ^ 3) ≤ 56 * M ^ 12 := by
        calc st.switchStates * (8 * n ^ 3) ≤ (7 * n ^ 6) * (8 * n ^ 3) := Nat.mul_le_mul_right _ hsw_b
          _ = 56 * n ^ 9 := by ring
          _ ≤ 56 * M ^ 12 := Nat.mul_le_mul_left _ (hpow 9 12 (by omega))
      apply (Nat.add_le_add hpart1 hpart2).trans
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by norm_num)
    have hsc_b : (st.rigidityCalls + 1) * (2 * n) + st.switchStates * (8 * n ^ 3) ≤ 2 ^ 40 * M ^ 12 := by
      have hpart1 : (st.rigidityCalls + 1) * (2 * n) ≤ 4 * M ^ 12 := by
        calc (st.rigidityCalls + 1) * (2 * n) ≤ (2 * n ^ 3) * (2 * n) := Nat.mul_le_mul_right _ hrc_b
          _ = 4 * n ^ 4 := by ring
          _ ≤ 4 * M ^ 12 := Nat.mul_le_mul_left _ (hpow 4 12 (by omega))
      have hpart2 : st.switchStates * (8 * n ^ 3) ≤ 56 * M ^ 12 := by
        calc st.switchStates * (8 * n ^ 3) ≤ (7 * n ^ 6) * (8 * n ^ 3) := Nat.mul_le_mul_right _ hsw_b
          _ = 56 * n ^ 9 := by ring
          _ ≤ 56 * M ^ 12 := Nat.mul_le_mul_left _ (hpow 9 12 (by omega))
      apply (Nat.add_le_add hpart1 hpart2).trans
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by norm_num)
    have ht : st.templateTrials + bd.2.templateTrials ≤ 2 ^ 42 * M ^ 6 :=
      htr_b.trans (Nat.mul_le_mul (by norm_num) (hpow 4 6 (by omega)))
    have hp := hpr_b.trans (Nat.mul_le_mul_right _ (by norm_num : 2 ^ 40 ≤ 2 ^ 50))
    have hsc := hsc_b.trans (Nat.mul_le_mul_right _ (by norm_num : 2 ^ 40 ≤ 2 ^ 50))
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      hrc_b.trans (Nat.mul_le_mul (by omega) (hpow 3 3 (le_refl 3))), ht,
      le_trans hnb.2.1 hn_le_M, hnb.2.2.1, hnb.2.2.2.1,
      hsw_b.trans (Nat.mul_le_mul (by omega) (hpow 6 7 (by omega))),
      hp, hsc, wordBound hM1 hp hsc ht⟩

/-- **Theorem 9.1 (`KKMS.SpecGate.Theorem9_1_ImbalanceStmt`)**:
Given an equal `r`-coloring of a graph `G` on `Fin n` (`n ≥ 1, r ≥ 3`) with `Θ(G) ≤ 2r`,
`imbalanceSolveOn G Finset.univ r f` deterministically certifies rigidity (`none ↔ IsRigid G r`)
or constructs a near `r`-coloring (`some c'`), within `EqualityCost.Valid n`! -/
theorem theorem9_1_imbalance : KKMS.SpecGate.Theorem9_1_ImbalanceStmt := by
  refine ⟨fun n r G _ f => imbalanceSolveOn G Finset.univ r f, ?_⟩
  intro n r hn hr G _ f hOre heq
  have hOreOn := (KKMS.hasOreOn_univ_iff G (2 * r)).mpr hOre
  have heqOn := (isEqualOn_univ_iff G r f).mpr heq
  have hsp := imbalanceSolveOn_spec G hr hOreOn heqOn
  refine ⟨hsp.1.trans (isRigidOn_univ_iff G r), fun c' hc' =>
    (isNearOn_univ_iff G r c').mp (hsp.2.1 c' hc'), ?_⟩
  simpa using hsp.2.2 (by simpa using hn)

end ImbalanceRegular

end KKMS
