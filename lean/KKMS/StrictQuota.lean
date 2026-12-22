module

public import KKMS.Basic
public import KKMS.StrictCut

@[expose] public section

/-!
# Completing the Two Quotas at a Full Stop (`Section 3`)

Formalizes:
1. **Lemma 3.1 (`lem:slack`)**: initial capacities from the reservation `T` (`eq:initial`),
   maintained side bounds `L_i = m + q_i (f_i - 1)` (`eq:need`), slack identity (`eq:slack`),
   and low-vertex selection preserving both bounds.
2. **Crossing-edge residual bound (`eq:cross`, `eq:residual`)**: once one candidate set `X`
   consists purely of high vertices, every `y ∈ Y` has `d_{X ∪ Y}(y) ≤ k - 1`.
3. **Lemma 3.2 (`lem:independent`)**: deterministic selection `fromIndependent` choosing `r`
   vertices of `X` and `t` vertices of `Y` via Case 1 (`w ≥ m + k - 2`, minimum degree in `Y`)
   and Case 2 (`m ≤ w < m + k - 2`, crossing-edge double counting `d_X(y) ≤ w - m + 1`).
4. **Proposition 3.3 (`prop:quota`)**: deterministic `completeQuotas` returning an independent
   `s`-set `S ⊇ T` with `|S ∩ V_i| = r_i` in at most `s` selection steps.
-/

namespace KKMS

open SimpleGraph Finset

section StrictQuota

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-! ### 1. Crossing-Edge Bound (`eq:cross`, `eq:residual`) -/

/-- Internal degree bound at a full stop (`eq:cross`): if `q₀ + q₁ + 1 = k`, `q₀, q₁ ≥ 1`,
`h ≤ 1` on both sides, and `h(x) + h(y) ≤ 1` on every crossing edge `xy`, then every vertex
on either side has internal degree at most `k - 1`. -/
lemma internal_deg_le_pred_of_fullstop {V V₁ : Finset (Fin N)} {k s : ℕ}
    (hk : 2 ≤ k) (hOre : HasStrictOreOn G V k) (hV₁ : V₁ ⊆ V)
    (hq_sum : (V \ V₁).card / s + V₁.card / s + 1 = k)
    (hq0 : 1 ≤ (V \ V₁).card / s) (hq1 : 1 ≤ V₁.card / s)
    (hh0 : ∀ x ∈ V \ V₁, sideScore G V (V \ V₁) k s x ≤ 1)
    (hh1 : ∀ y ∈ V₁, sideScore G V V₁ k s y ≤ 1)
    (hcross : ∀ x ∈ V \ V₁, ∀ y ∈ V₁, G.Adj x y →
      sideScore G V (V \ V₁) k s x + sideScore G V V₁ k s y ≤ 1) :
    (∀ x ∈ V \ V₁, degIn G (V \ V₁) x ≤ k - 1) ∧
    (∀ y ∈ V₁, degIn G V₁ y ≤ k - 1) := by
  set V₀ := V \ V₁
  change V₀.card / s + V₁.card / s + 1 = k at hq_sum
  change 1 ≤ V₀.card / s at hq0
  constructor
  · intro x hx
    by_cases hnbr : (nbrsIn G V₁ x).Nonempty
    · obtain ⟨y, hy⟩ := hnbr
      rw [mem_nbrsIn] at hy
      have hsc := hcross x hx y hy.1 hy.2
      have hore := hOre x (Finset.sdiff_subset hx) y (hV₁ hy.1) hy.2
      unfold sideScore at hsc
      omega
    · have hdeg1 : degIn G V₁ x = 0 := by
        unfold degIn; rw [Finset.not_nonempty_iff_eq_empty.mp hnbr, Finset.card_empty]
      have hsum : degIn G V₀ x + degIn G V₁ x = degIn G V x := degIn_sdiff G hV₁ x
      have hsc : sideScore G V V₀ k s x ≤ 1 := hh0 x hx
      unfold sideScore at hsc
      omega
  · intro y hy
    by_cases hnbr : (nbrsIn G V₀ y).Nonempty
    · obtain ⟨x, hx⟩ := hnbr
      rw [mem_nbrsIn] at hx
      have hsc := hcross x hx.1 y hy hx.2.symm
      have hore := hOre x (Finset.sdiff_subset hx.1) y (hV₁ hy) hx.2.symm
      unfold sideScore at hsc
      omega
    · have hdeg0 : degIn G V₀ y = 0 := by
        unfold degIn; rw [Finset.not_nonempty_iff_eq_empty.mp hnbr, Finset.card_empty]
      have hsum : degIn G V₀ y + degIn G V₁ y = degIn G V y := degIn_sdiff G hV₁ y
      have hsc : sideScore G V V₁ k s y ≤ 1 := hh1 y hy
      unfold sideScore at hsc
      omega

/-- Residual bound (`eq:residual`): if `X ⊆ V` consists purely of high vertices (`d_V(x) ≥ k`),
`Y ⊆ V` is disjoint from `X`, and every `y ∈ Y` has `d_Y(y) ≤ k - 1`, then every `y ∈ Y`
has `d_{X ∪ Y}(y) ≤ k - 1`. -/
lemma residual_deg_bound {V X Y : Finset (Fin N)} {k : ℕ}
    (hOre : HasStrictOreOn G V k) (hXV : X ⊆ V) (hYV : Y ⊆ V) (hdisj : Disjoint X Y)
    (hXhi : ∀ x ∈ X, k ≤ degIn G V x)
    (hYint : ∀ y ∈ Y, degIn G Y y ≤ k - 1) :
    ∀ y ∈ Y, degIn G (X ∪ Y) y ≤ k - 1 := by
  intro y hy
  by_cases hnbr : (nbrsIn G X y).Nonempty
  · obtain ⟨x, hx⟩ := hnbr
    rw [mem_nbrsIn] at hx
    have hsum := hOre x (hXV hx.1) y (hYV hy) hx.2.symm
    have hxhi := hXhi x hx.1
    have hle := degIn_mono G (Finset.union_subset hXV hYV) y
    omega
  · have hdegX : degIn G X y = 0 := by
      unfold degIn; rw [Finset.not_nonempty_iff_eq_empty.mp hnbr, Finset.card_empty]
    rw [degIn_union_disjoint G hdisj y, hdegX, zero_add]
    exact hYint y hy

/-! ### 2. Lemma 3.2 (`lem:independent`) -/

/-- Case 2 existence lemma (`eq:seek`): under `m ≤ w < m + k - 2`, `w + |Y| ≥ k * m`,
`m ≥ 2`, `HasStrictOreOn G V k`, there exists `y ∈ Y` with `d_X(y) ≤ w - m + 1`. -/
lemma exists_low_cross_deg {V X Y : Finset (Fin N)} {k m : ℕ}
    (hOre : HasStrictOreOn G V k) (hXV : X ⊆ V) (hYV : Y ⊆ V) (_hdisj : Disjoint X Y)
    (hm2 : 2 ≤ m) (hw_ge : m ≤ X.card) (hw_lt : X.card + 2 < m + k)
    (htot : k * m ≤ X.card + Y.card) :
    ∃ y ∈ Y, degIn G X y ≤ X.card - m + 1 := by
  set w := X.card
  set a := w - m + 2
  by_contra hnone
  push Not at hnone
  have ha_ge : 2 ≤ a := by omega
  have ha_lt : a ≤ k - 1 := by omega
  have hY_ge : k * m - w ≤ Y.card := by omega
  -- Lower bound on `e(X, Y)`: every `y ∈ Y` has `degIn G X y ≥ a`
  have hlower : a * Y.card ≤ crossEdges G Y X := by
    calc a * Y.card = ∑ _y ∈ Y, a := by simp [mul_comm]
      _ ≤ ∑ y ∈ Y, degIn G X y := Finset.sum_le_sum (fun y hy => by
          have := hnone y hy; omega)
  -- Upper bound on `e(X, Y)`: every `x ∈ X` has `degIn G Y x ≤ 2 * k - 1 - a`
  have hupper : crossEdges G X Y ≤ w * (2 * k - 1 - a) := by
    calc crossEdges G X Y = ∑ x ∈ X, degIn G Y x := rfl
      _ ≤ ∑ _x ∈ X, (2 * k - 1 - a) := by
          apply Finset.sum_le_sum
          intro x hx
          by_cases h0 : degIn G Y x = 0
          · omega
          · obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
            rw [mem_nbrsIn] at hy
            have hsum := hOre x (hXV hx) y (hYV hy.1) hy.2
            have hdx := degIn_mono G hYV x
            have hdy := degIn_mono G hXV y
            have hya := hnone y hy.1
            omega
      _ = w * (2 * k - 1 - a) := by rw [Finset.sum_const, smul_eq_mul]
  rw [crossEdges_comm G Y X] at hlower
  have hkm_ge_w : w ≤ k * m := by
    have hk2 : 2 ≤ k := by omega
    nlinarith
  have h1 : a * (k * m - w) ≤ w * (2 * k - 1 - a) :=
    le_trans (Nat.mul_le_mul_left a hY_ge) (le_trans hlower hupper)
  have h1z : (a : ℤ) * ((k : ℤ) * (m : ℤ) - (w : ℤ)) ≤
      (w : ℤ) * (2 * (k : ℤ) - 1 - (a : ℤ)) := by
    have ha_le : a ≤ 2 * k - 1 := by omega
    have hmul_sub1 : a * (k * m - w) = a * (k * m) - a * w := Nat.mul_sub_left_distrib a (k * m) w
    have hmul_sub2 : w * (2 * k - 1 - a) = w * (2 * k - 1) - w * a :=
      Nat.mul_sub_left_distrib w (2 * k - 1) a
    have h2 : a * (k * m) ≤ w * (2 * k - 1) := by
      have : a * w = w * a := mul_comm a w
      have : a * w ≤ a * (k * m) := Nat.mul_le_mul_left a hkm_ge_w
      have : w * a ≤ w * (2 * k - 1) := Nat.mul_le_mul_left w ha_le
      omega
    have h2z : (a : ℤ) * ((k : ℤ) * (m : ℤ)) ≤ (w : ℤ) * (2 * (k : ℤ) - 1) := by
      have hk1 : 1 ≤ 2 * k := by omega
      have hcast : ((w * (2 * k - 1) : ℕ) : ℤ) = (w : ℤ) * (2 * (k : ℤ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hk1]; push_cast; ring
      have hcast2 : ((a * (k * m) : ℕ) : ℤ) = (a : ℤ) * ((k : ℤ) * (m : ℤ)) := by push_cast; ring
      have := Nat.cast_le (α := ℤ).mpr h2
      linarith
    linarith
  -- Now `(a : ℤ) * (k : ℤ) * (m : ℤ) ≤ (w : ℤ) * (2 * (k : ℤ) - 1) < 2 * (w : ℤ) * (k : ℤ)`
  -- contradicting `a * m - 2 * w = (m - 2) * (w - m) ≥ 0`!
  have ha_z : (a : ℤ) = (w : ℤ) - (m : ℤ) + 2 := by omega
  have hprod_nn : (0 : ℤ) ≤ ((m : ℤ) - 2) * ((w : ℤ) - (m : ℤ)) := by
    have : (0 : ℤ) ≤ (m : ℤ) - 2 := by omega
    have : (0 : ℤ) ≤ (w : ℤ) - (m : ℤ) := by omega
    nlinarith
  have hw_pos : (1 : ℤ) ≤ (w : ℤ) := by omega
  have hk_pos : (1 : ℤ) ≤ (k : ℤ) := by omega
  nlinarith

/-- Take the first `r` elements of `X` in deterministic sorted order. -/
def takeFirst (X : Finset (Fin N)) (r : ℕ) : Finset (Fin N) :=
  ((X.sort (· ≤ ·)).take r).toFinset

lemma takeFirst_spec (X : Finset (Fin N)) {r : ℕ} (hr : r ≤ X.card) :
    takeFirst X r ⊆ X ∧ (takeFirst X r).card = r := by
  unfold takeFirst
  set L := X.sort (· ≤ ·)
  have hnd : L.Nodup := X.sort_nodup (· ≤ ·)
  have hlen : L.length = X.card := Finset.length_sort _
  refine ⟨?_, ?_⟩
  · intro x hx
    exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  · rw [List.toFinset_card_of_nodup hnd.take, List.length_take, hlen]
    omega

/-- Deterministic selection of `r` vertices from independent `X` and `t` vertices from `Y`
(**Lemma 3.2**, `lem:independent`). Returns `(S, steps)` with `steps = r + t`. -/
def fromIndependent (k : ℕ) (X Y : Finset (Fin N)) (r : ℕ) : ℕ → Finset (Fin N) × ℕ
  | 0 => (takeFirst X r, r)
  | t + 1 =>
    let m := r + (t + 1)
    let w := X.card
    let oy : Option (Fin N) :=
      if hY : Y.Nonempty then
        if m + k - 2 ≤ w then
          some (minDegVertex G Y hY)
        else
          (Y.sort (· ≤ ·)).find? (fun y => decide (degIn G X y ≤ w - m + 1))
      else none
    match oy with
    | none => (∅, 0)
    | some y =>
      let X' := X \ closedNbrsIn G X {y}
      let Y' := Y \ closedNbrsIn G Y {y}
      let (S', st) := fromIndependent k X' Y' r t
      (insert y S', st + 1)

/-- Correctness of `fromIndependent` (**Lemma 3.2**). -/
lemma fromIndependent_spec {V : Finset (Fin N)} {k b : ℕ} (hb1 : 1 ≤ b) (hbk : b < k)
    (hOre : HasStrictOreOn G V k) :
    ∀ (t r : ℕ) (X Y : Finset (Fin N)),
      1 ≤ r →
      X ⊆ V → Y ⊆ V → Disjoint X Y →
      IsIndep G X → HasStrictOreOn G Y b →
      (∀ y ∈ Y, degIn G (X ∪ Y) y ≤ k - 1) →
      r + t ≤ X.card →
      k * (r + t) ≤ X.card + Y.card →
      (t = 0 ∨ b * (t - 1) < Y.card) →
      let (S, st) := fromIndependent G k X Y r t
      S ⊆ X ∪ Y ∧ IsIndep G S ∧
      (S ∩ X).card = r ∧ (S ∩ Y).card = t ∧
      st ≤ r + t := by
  intro t
  induction t with
  | zero =>
    intro r X Y _ _ _ hdisj hXind _ _ hXr _ _
    dsimp only [fromIndependent]
    obtain ⟨hsub, hcard⟩ := takeFirst_spec X (by omega : r ≤ X.card)
    have hinterX : takeFirst X r ∩ X = takeFirst X r := Finset.inter_eq_left.mpr hsub
    have hinterY : takeFirst X r ∩ Y = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hsub hdisj)
    refine ⟨Subset.trans hsub Finset.subset_union_left,
            fun a ha b hb => hXind a (hsub ha) b (hsub hb),
            by rw [hinterX, hcard], by rw [hinterY, Finset.card_empty], by omega⟩
  | succ t ih =>
    intro r X Y hr1 hXV hYV hdisj hXind hOreY hres hXm htot hYcap
    set m := r + (t + 1)
    set w := X.card
    have hYgt : b * t < Y.card := by
      rcases hYcap with h0 | hgt
      · omega
      · simpa using hgt
    have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
    -- Analyze the chosen vertex `y ∈ Y` in both cases
    have hy_exists : ∃ y,
        (if m + k - 2 ≤ w then some (minDegVertex G Y hYne)
         else (Y.sort (· ≤ ·)).find? (fun y => decide (degIn G X y ≤ w - m + 1))) = some y ∧
        y ∈ Y ∧
        m - 1 ≤ (X \ closedNbrsIn G X {y}).card ∧
        (t = 0 ∨ b * (t - 1) < (Y \ closedNbrsIn G Y {y}).card) := by
      by_cases hcase1 : m + k - 2 ≤ w
      · set y := minDegVertex G Y hYne
        have hyY : y ∈ Y := minDegVertex_mem G Y hYne
        obtain ⟨u, huY, hdu⟩ := exists_low_deg_of_strictOre G hb1 hOreY Subset.rfl hYne
        have hdyY : degIn G Y y ≤ b - 1 := le_trans (minDegVertex_le G Y hYne u huY) hdu
        have hdyX : degIn G X y ≤ k - 1 := by
          have h1 := hres y hyY
          rw [degIn_union_disjoint G hdisj y] at h1
          omega
        have hclX_card : (closedNbrsIn G X {y}).card ≤ k - 1 := by
          have hyX : y ∉ X := Finset.disjoint_right.mp hdisj hyY
          have heq : closedNbrsIn G X {y} = nbrsIn G X y := by
            ext z
            simp only [closedNbrsIn, nbrsIn, mem_filter, mem_singleton, exists_eq_left]
            exact ⟨fun ⟨hzX, h1⟩ => ⟨hzX, h1.elim (fun h => absurd (h ▸ hzX) hyX) id⟩,
                   fun ⟨hzX, hadj⟩ => ⟨hzX, Or.inr hadj⟩⟩
          rw [heq]; exact hdyX
        have hclY_card : (closedNbrsIn G Y {y}).card ≤ b := by
          rw [card_closedNbrsIn_singleton_le G hyY]; omega
        have hX'_card : (X \ closedNbrsIn G X {y}).card = w - (closedNbrsIn G X {y}).card :=
          Finset.card_sdiff_of_subset (Finset.filter_subset _ X)
        have hY'_card : (Y \ closedNbrsIn G Y {y}).card = Y.card - (closedNbrsIn G Y {y}).card :=
          Finset.card_sdiff_of_subset (Finset.filter_subset _ Y)
        refine ⟨y, by simp [hcase1, y], hyY, by omega, ?_⟩
        by_cases ht : t = 0
        · exact Or.inl ht
        · right
          have hmul : b * (t - 1) + b = b * t := by
            cases t with
            | zero => contradiction
            | succ t' => simp [Nat.mul_succ]
          omega
      · -- Case 2: `m ≤ w < m + k - 2`
        have hm2 : 2 ≤ m := by omega
        obtain ⟨y0, hy0Y, hdy0⟩ := exists_low_cross_deg G hOre hXV hYV hdisj hm2 hXm (by omega) htot
        have hfind_isSome :
            ((Y.sort (· ≤ ·)).find? (fun y => decide (degIn G X y ≤ w - m + 1))).isSome := by
          rw [List.find?_isSome]
          refine ⟨y0, (Finset.mem_sort (· ≤ ·)).mpr hy0Y, decide_eq_true ?_⟩
          exact hdy0
        obtain ⟨y, hy_eq⟩ := Option.isSome_iff_exists.mp hfind_isSome
        have hy_mem_list : y ∈ Y.sort (· ≤ ·) := List.mem_of_find?_eq_some hy_eq
        have hyY : y ∈ Y := (Finset.mem_sort (· ≤ ·)).mp hy_mem_list
        have hdyX : degIn G X y ≤ w - m + 1 := by
          have := List.find?_some hy_eq
          simpa using this
        have hclX_card : (closedNbrsIn G X {y}).card ≤ w - m + 1 := by
          have hyX : y ∉ X := Finset.disjoint_right.mp hdisj hyY
          have heq : closedNbrsIn G X {y} = nbrsIn G X y := by
            ext z
            simp only [closedNbrsIn, nbrsIn, mem_filter, mem_singleton, exists_eq_left]
            exact ⟨fun ⟨hzX, h1⟩ => ⟨hzX, h1.elim (fun h => absurd (h ▸ hzX) hyX) id⟩,
                   fun ⟨hzX, hadj⟩ => ⟨hzX, Or.inr hadj⟩⟩
          rw [heq]; exact hdyX
        have hclY_card : (closedNbrsIn G Y {y}).card ≤ k := by
          rw [card_closedNbrsIn_singleton_le G hyY]
          have h1 := hres y hyY
          rw [degIn_union_disjoint G hdisj y] at h1
          omega
        have hX'_card : (X \ closedNbrsIn G X {y}).card = w - (closedNbrsIn G X {y}).card :=
          Finset.card_sdiff_of_subset (Finset.filter_subset _ X)
        have hY'_card : (Y \ closedNbrsIn G Y {y}).card = Y.card - (closedNbrsIn G Y {y}).card :=
          Finset.card_sdiff_of_subset (Finset.filter_subset _ Y)
        refine ⟨y, by simp [hcase1, hy_eq], hyY, by omega, ?_⟩
        by_cases ht : t = 0
        · exact Or.inl ht
        · right
          have hmul1 : (k - 1) * (m - 1) + m + k - 1 = k * m := by
            have hk1 : 1 ≤ k := by omega
            have hm1 : 1 ≤ m := by omega
            have h1 : (k - 1) * (m - 1) + (m - 1) = k * (m - 1) := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
            have h2 : k * (m - 1) + k = k * m := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel hm1]
            omega
          have hmul2 : (k - 1) * (m - 2) + (k - 1) = (k - 1) * (m - 1) := by
            rw [← Nat.mul_add_one, show m - 2 + 1 = m - 1 by omega]
          have hb_le : b * (t - 1) ≤ (k - 1) * (m - 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
    obtain ⟨y, hy_opt, hyY, hX'_ge, hY'_cap⟩ := hy_exists
    set X' := X \ closedNbrsIn G X {y}
    set Y' := Y \ closedNbrsIn G Y {y}
    have hX'_sub : X' ⊆ X := Finset.sdiff_subset
    have hY'_sub : Y' ⊆ Y := Finset.sdiff_subset
    -- Total loss is at most `k`
    have htot' : k * (r + t) ≤ X'.card + Y'.card := by
      have hclX_eq : (closedNbrsIn G X {y}).card = degIn G X y := by
        have hyX : y ∉ X := Finset.disjoint_right.mp hdisj hyY
        have heq : closedNbrsIn G X {y} = nbrsIn G X y := by
          ext z
          simp only [closedNbrsIn, nbrsIn, mem_filter, mem_singleton, exists_eq_left]
          exact ⟨fun ⟨hzX, h1⟩ => ⟨hzX, h1.elim (fun h => absurd (h ▸ hzX) hyX) id⟩,
                 fun ⟨hzX, hadj⟩ => ⟨hzX, Or.inr hadj⟩⟩
        rw [heq]; rfl
      have hclY_eq : (closedNbrsIn G Y {y}).card = degIn G Y y + 1 :=
        card_closedNbrsIn_singleton_le G hyY
      have hres_y := hres y hyY
      rw [degIn_union_disjoint G hdisj y] at hres_y
      have hXc : X'.card = X.card - (closedNbrsIn G X {y}).card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset _ X)
      have hYc : Y'.card = Y.card - (closedNbrsIn G Y {y}).card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset _ Y)
      have hkm : k * (r + t) + k = k * m := by
        have : r + t + 1 = m := rfl
        rw [← this, Nat.mul_succ]
      omega
    have hih := ih r X' Y' hr1 (Subset.trans hX'_sub hXV) (Subset.trans hY'_sub hYV)
      (Disjoint.mono hX'_sub hY'_sub hdisj)
      (fun a ha b hb => hXind a (hX'_sub ha) b (hX'_sub hb))
      (hasStrictOreOn_mono G hY'_sub hOreY)
      (fun z hz => le_trans (degIn_mono G (Finset.union_subset_union hX'_sub hY'_sub) z)
        (hres z (hY'_sub hz)))
      (by omega) htot' hY'_cap
    dsimp only [fromIndependent]
    simp only [hYne, ↓reduceDIte, m, w, hy_opt]
    cases hrec : fromIndependent G k X' Y' r t with
    | mk S' st =>
      rw [hrec] at hih
      obtain ⟨hS'sub, hS'ind, hS'X, hS'Y, hst⟩ := hih
      have hy_notX' : y ∉ X' := fun h => Finset.disjoint_right.mp hdisj hyY (hX'_sub h)
      have hy_notY' : y ∉ Y' := fun h =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨hyY, Or.inl (Finset.mem_singleton_self y)⟩)
      have hy_notS' : y ∉ S' := fun h => by
        rcases Finset.mem_union.mp (hS'sub h) with h1 | h2
        · exact hy_notX' h1
        · exact hy_notY' h2
      have hy_nadj : ∀ z ∈ S', ¬ G.Adj y z := by
        intro z hz hadj
        rcases Finset.mem_union.mp (hS'sub hz) with h1 | h2
        · exact (Finset.mem_sdiff.mp h1).2
            (Finset.mem_filter.mpr ⟨hX'_sub h1, Or.inr ⟨y, Finset.mem_singleton_self y, hadj⟩⟩)
        · exact (Finset.mem_sdiff.mp h2).2
            (Finset.mem_filter.mpr ⟨hY'_sub h2, Or.inr ⟨y, Finset.mem_singleton_self y, hadj⟩⟩)
      have hS'X_eq : S' ∩ X = S' ∩ X' := by
        ext z
        simp only [mem_inter]
        constructor
        · rintro ⟨hzS, hzX⟩
          rcases Finset.mem_union.mp (hS'sub hzS) with h1 | h2
          · exact ⟨hzS, h1⟩
          · exact absurd (hY'_sub h2) (Finset.disjoint_left.mp hdisj hzX)
        · rintro ⟨hzS, hzX'⟩; exact ⟨hzS, hX'_sub hzX'⟩
      have hS'Y_eq : S' ∩ Y = S' ∩ Y' := by
        ext z
        simp only [mem_inter]
        constructor
        · rintro ⟨hzS, hzY⟩
          rcases Finset.mem_union.mp (hS'sub hzS) with h1 | h2
          · exact absurd (hX'_sub h1) (Finset.disjoint_right.mp hdisj hzY)
          · exact ⟨hzS, h2⟩
        · rintro ⟨hzS, hzY'⟩; exact ⟨hzS, hY'_sub hzY'⟩
      have hy_notX : y ∉ X := Finset.disjoint_right.mp hdisj hyY
      refine ⟨Finset.insert_subset (Finset.mem_union_right X hyY)
                (Subset.trans hS'sub (Finset.union_subset_union hX'_sub hY'_sub)),
              ?_, ?_, ?_, by omega⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact G.loopless.irrefl _ hab
        · exact hy_nadj b hb' hab
        · exact hy_nadj a ha' hab.symm
        · exact hS'ind a ha' b hb' hab
      · have hinter : insert y S' ∩ X = S' ∩ X := by
          ext z; simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨h1, hzX⟩ => ⟨h1.elim (fun h => absurd (h ▸ hzX) hy_notX) id, hzX⟩,
                 fun ⟨hzS, hzX⟩ => ⟨Or.inr hzS, hzX⟩⟩
        rw [hinter, hS'X_eq, hS'X]
      · have hinter : insert y S' ∩ Y = insert y (S' ∩ Y) := by
          ext z; simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨h1, hzY⟩ => h1.elim Or.inl (fun h2 => Or.inr ⟨h2, hzY⟩),
                 fun h => h.elim (fun h1 => ⟨Or.inl h1, h1 ▸ hyY⟩) (fun ⟨h2, h3⟩ => ⟨Or.inr h2, h3⟩)⟩
        rw [hinter, Finset.card_insert_of_notMem (fun h => hy_notS' (Finset.mem_inter.mp h).1),
            hS'Y_eq, hS'Y]

/-! ### 3. Lemma 3.1 (`lem:slack`) & Proposition 3.3 (`prop:quota`) -/

/-- Quota lower bound `L_i = m + q_i * (f_i - 1)` (`eq:need`). -/
def quotaNeed (q f m : ℕ) : ℕ :=
  m + q * (f - 1)

/-- Main quota completion recursion on remaining total demand `f₀ + f₁`:
follows Lemma 3.1 while both demands are positive and the low side has a low vertex;
switches to `greedyIndep` when one demand vanishes, and to `fromIndependent` when the
chosen side consists purely of high vertices. -/
def quotaLoop (V : Finset (Fin N)) (k q₀ q₁ : ℕ)
    (X₀ X₁ : Finset (Fin N)) (f₀ f₁ : ℕ) : ℕ → Finset (Fin N) × ℕ
  | 0 => (∅, 0)
  | fuel + 1 =>
    if f₀ = 0 ∧ f₁ = 0 then (∅, 0)
    else if f₁ = 0 then
      (greedyIndep G X₀ f₀, f₀)
    else if f₀ = 0 then
      (greedyIndep G X₁ f₁, f₁)
    else
      let m := f₀ + f₁
      let L₀ := quotaNeed q₀ f₀ m
      -- Side `j` has slack `≥ k - 2`; try a low vertex on `1 - j`.
      if L₀ + k - 2 ≤ X₀.card then
        match (X₁.sort (· ≤ ·)).find? (fun x => decide (degIn G V x < k)) with
        | some x =>
          let X₀' := X₀ \ closedNbrsIn G X₀ {x}
          let X₁' := X₁ \ closedNbrsIn G X₁ {x}
          let (S', st) := quotaLoop V k q₀ q₁ X₀' X₁' f₀ (f₁ - 1) fuel
          (insert x S', st + 1)
        | none =>
          fromIndependent G k X₁ X₀ f₁ f₀
      else
        match (X₀.sort (· ≤ ·)).find? (fun x => decide (degIn G V x < k)) with
        | some x =>
          let X₀' := X₀ \ closedNbrsIn G X₀ {x}
          let X₁' := X₁ \ closedNbrsIn G X₁ {x}
          let (S', st) := quotaLoop V k q₀ q₁ X₀' X₁' (f₀ - 1) f₁ fuel
          (insert x S', st + 1)
        | none =>
          fromIndependent G k X₀ X₁ f₀ f₁

/-- Correctness of `quotaLoop` (**Lemma 3.1 + Proposition 3.3**). -/
lemma quotaLoop_spec {V : Finset (Fin N)} {k q₀ q₁ : ℕ}
    (hk : 2 ≤ k) (hq0 : 1 ≤ q₀) (hq1 : 1 ≤ q₁) (hq_sum : q₀ + q₁ + 1 = k)
    (hOre : HasStrictOreOn G V k) :
    ∀ (fuel : ℕ) (X₀ X₁ : Finset (Fin N)) (f₀ f₁ : ℕ),
      f₀ + f₁ ≤ fuel →
      X₀ ⊆ V → X₁ ⊆ V → Disjoint X₀ X₁ →
      HasStrictOreOn G X₀ q₀ → HasStrictOreOn G X₁ q₁ →
      (∀ x ∈ X₀, degIn G V x < k → degIn G X₀ x + 1 ≤ q₀) →
      (∀ x ∈ X₁, degIn G V x < k → degIn G X₁ x + 1 ≤ q₁) →
      (∀ x ∈ X₀, degIn G X₀ x ≤ k - 1) →
      (∀ x ∈ X₁, degIn G X₁ x ≤ k - 1) →
      k * (f₀ + f₁) ≤ X₀.card + X₁.card →
      (0 < f₀ → quotaNeed q₀ f₀ (f₀ + f₁) ≤ X₀.card) →
      (0 < f₁ → quotaNeed q₁ f₁ (f₀ + f₁) ≤ X₁.card) →
      let (S, st) := quotaLoop G V k q₀ q₁ X₀ X₁ f₀ f₁ fuel
      S ⊆ X₀ ∪ X₁ ∧ IsIndep G S ∧
      (S ∩ X₀).card = f₀ ∧ (S ∩ X₁).card = f₁ ∧
      st ≤ f₀ + f₁ := by
  intro fuel
  induction fuel with
  | zero =>
    intro X₀ X₁ f₀ f₁ hle _ _ _ _ _ _ _ _ _ _ _ _
    have hf0 : f₀ = 0 := by omega
    have hf1 : f₁ = 0 := by omega
    subst hf0; subst hf1
    simp [quotaLoop, IsIndep]
  | succ fuel ih =>
    intro X₀ X₁ f₀ f₁ hle hX0V hX1V hdisj hOre0 hOre1 hlow0 hlow1 hint0 hint1 htot hneed0 hneed1
    dsimp only [quotaLoop]
    by_cases h00 : f₀ = 0 ∧ f₁ = 0
    · rcases h00 with ⟨rfl, rfl⟩
      simp [IsIndep]
    · simp only [h00, ↓reduceIte]
      by_cases hf1 : f₁ = 0
      · subst hf1
        simp only [↓reduceIte]
        have hf0_pos : 0 < f₀ := by omega
        have hgt : q₀ * (f₀ - 1) < X₀.card := by
          have := hneed0 hf0_pos; unfold quotaNeed at this; omega
        obtain ⟨hsub, hcard, hind⟩ := greedyIndep_spec G hq0 hOre0 f₀ X₀ Subset.rfl (Or.inr hgt)
        have hinter0 : greedyIndep G X₀ f₀ ∩ X₀ = greedyIndep G X₀ f₀ :=
          Finset.inter_eq_left.mpr hsub
        have hinter1 : greedyIndep G X₀ f₀ ∩ X₁ = ∅ :=
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hsub hdisj)
        exact ⟨Subset.trans hsub Finset.subset_union_left, hind,
               by rw [hinter0, hcard], by rw [hinter1, Finset.card_empty], by omega⟩
      · simp only [hf1, ↓reduceIte]
        by_cases hf0 : f₀ = 0
        · subst hf0
          simp only [↓reduceIte]
          have hf1_pos : 0 < f₁ := by omega
          have hgt : q₁ * (f₁ - 1) < X₁.card := by
            have := hneed1 hf1_pos; unfold quotaNeed at this; omega
          obtain ⟨hsub, hcard, hind⟩ := greedyIndep_spec G hq1 hOre1 f₁ X₁ Subset.rfl (Or.inr hgt)
          have hinter1 : greedyIndep G X₁ f₁ ∩ X₁ = greedyIndep G X₁ f₁ :=
            Finset.inter_eq_left.mpr hsub
          have hinter0 : greedyIndep G X₁ f₁ ∩ X₀ = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hsub hdisj.symm)
          exact ⟨Subset.trans hsub Finset.subset_union_right, hind,
                 by rw [hinter0, Finset.card_empty], by rw [hinter1, hcard], by omega⟩
        · simp only [hf0, ↓reduceIte]
          have hf0_pos : 0 < f₀ := by omega
          have hf1_pos : 0 < f₁ := by omega
          set m := f₀ + f₁
          set L₀ := quotaNeed q₀ f₀ m
          set L₁ := quotaNeed q₁ f₁ m
          -- Slack identity `eq:slack`: `k*m - L₀ - L₁ - 2*(k-2) = (q₁-1)*(f₀-1) + (q₀-1)*(f₁-1) ≥ 0`
          have hslack : L₀ + L₁ + 2 * (k - 2) ≤ k * m := by
            have h0z : (L₀ : ℤ) = (m : ℤ) + (q₀ : ℤ) * ((f₀ : ℤ) - 1) := by
              unfold L₀ quotaNeed
              have : ((f₀ - 1 : ℕ) : ℤ) = (f₀ : ℤ) - 1 := by omega
              push_cast; rw [this]
            have h1z : (L₁ : ℤ) = (m : ℤ) + (q₁ : ℤ) * ((f₁ : ℤ) - 1) := by
              unfold L₁ quotaNeed
              have : ((f₁ - 1 : ℕ) : ℤ) = (f₁ : ℤ) - 1 := by omega
              push_cast; rw [this]
            have hid : (k : ℤ) * (m : ℤ) - (L₀ : ℤ) - (L₁ : ℤ) - 2 * ((k : ℤ) - 2) =
                ((q₁ : ℤ) - 1) * ((f₀ : ℤ) - 1) + ((q₀ : ℤ) - 1) * ((f₁ : ℤ) - 1) := by
              have hkz : (k : ℤ) = (q₀ : ℤ) + (q₁ : ℤ) + 1 := by omega
              have hmz : (m : ℤ) = (f₀ : ℤ) + (f₁ : ℤ) := by omega
              rw [h0z, h1z, hkz, hmz]; ring
            have hnn1 : (0 : ℤ) ≤ ((q₁ : ℤ) - 1) * ((f₀ : ℤ) - 1) := by
              have : (0 : ℤ) ≤ (q₁ : ℤ) - 1 := by omega
              have : (0 : ℤ) ≤ (f₀ : ℤ) - 1 := by omega
              nlinarith
            have hnn2 : (0 : ℤ) ≤ ((q₀ : ℤ) - 1) * ((f₁ : ℤ) - 1) := by
              have : (0 : ℤ) ≤ (q₀ : ℤ) - 1 := by omega
              have : (0 : ℤ) ≤ (f₁ : ℤ) - 1 := by omega
              nlinarith
            have hkz : (L₀ : ℤ) + (L₁ : ℤ) + 2 * ((k : ℤ) - 2) ≤ (k : ℤ) * (m : ℤ) := by linarith
            have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
            omega
          by_cases hs0 : L₀ + k - 2 ≤ X₀.card
          · simp only [hs0, ↓reduceIte]
            cases hfind : (X₁.sort (· ≤ ·)).find? (fun x => decide (degIn G V x < k)) with
            | some x =>
              have hxX1 : x ∈ X₁ := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hfind)
              have hxlow : degIn G V x < k := by simpa using List.find?_some hfind
              have hx_notX0 : x ∉ X₀ := Finset.disjoint_right.mp hdisj hxX1
              set X₀' := X₀ \ closedNbrsIn G X₀ {x}
              set X₁' := X₁ \ closedNbrsIn G X₁ {x}
              have hX0'sub : X₀' ⊆ X₀ := Finset.sdiff_subset
              have hX1'sub : X₁' ⊆ X₁ := Finset.sdiff_subset
              have hcl0_eq : (closedNbrsIn G X₀ {x}).card = degIn G X₀ x := by
                have heq : closedNbrsIn G X₀ {x} = nbrsIn G X₀ x := by
                  ext z
                  simp only [closedNbrsIn, nbrsIn, mem_filter, mem_singleton, exists_eq_left]
                  exact ⟨fun ⟨hz, h1⟩ => ⟨hz, h1.elim (fun h => absurd (h ▸ hz) hx_notX0) id⟩,
                         fun ⟨hz, h2⟩ => ⟨hz, Or.inr h2⟩⟩
                rw [heq]; rfl
              have hcl1_eq : (closedNbrsIn G X₁ {x}).card = degIn G X₁ x + 1 :=
                card_closedNbrsIn_singleton_le G hxX1
              have hdeg_tot : degIn G X₀ x + degIn G X₁ x ≤ k - 1 := by
                have h1 := degIn_mono G (Finset.union_subset hX0V hX1V) x
                rw [degIn_union_disjoint G hdisj x] at h1
                omega
              have hdeg1_le : degIn G X₁ x + 1 ≤ q₁ := hlow1 x hxX1 hxlow
              have hX0'card : X₀'.card = X₀.card - (closedNbrsIn G X₀ {x}).card :=
                Finset.card_sdiff_of_subset (Finset.filter_subset _ X₀)
              have hX1'card : X₁'.card = X₁.card - (closedNbrsIn G X₁ {x}).card :=
                Finset.card_sdiff_of_subset (Finset.filter_subset _ X₁)
              have htot' : k * (f₀ + (f₁ - 1)) ≤ X₀'.card + X₁'.card := by
                have hkm : k * (f₀ + (f₁ - 1)) + k = k * m := by
                  have : f₀ + (f₁ - 1) + 1 = m := by omega
                  rw [← this, Nat.mul_succ]
                omega
              have hneed0' : 0 < f₀ → quotaNeed q₀ f₀ (f₀ + (f₁ - 1)) ≤ X₀'.card := by
                intro _; unfold quotaNeed; unfold L₀ quotaNeed at hs0; omega
              have hneed1' : 0 < f₁ - 1 → quotaNeed q₁ (f₁ - 1) (f₀ + (f₁ - 1)) ≤ X₁'.card := by
                intro hpos
                have hn1 := hneed1 hf1_pos
                unfold L₁ quotaNeed at hn1
                unfold quotaNeed
                have hmul : q₁ * (f₁ - 1 - 1) + q₁ = q₁ * (f₁ - 1) := by
                  rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos]
                omega
              have hih := ih X₀' X₁' f₀ (f₁ - 1) (by omega)
                (Subset.trans hX0'sub hX0V) (Subset.trans hX1'sub hX1V)
                (Disjoint.mono hX0'sub hX1'sub hdisj)
                (hasStrictOreOn_mono G hX0'sub hOre0)
                (hasStrictOreOn_mono G hX1'sub hOre1)
                (fun z hz hzl => le_trans (Nat.add_le_add_right (degIn_mono G hX0'sub z) 1)
                  (hlow0 z (hX0'sub hz) hzl))
                (fun z hz hzl => le_trans (Nat.add_le_add_right (degIn_mono G hX1'sub z) 1)
                  (hlow1 z (hX1'sub hz) hzl))
                (fun z hz => le_trans (degIn_mono G hX0'sub z) (hint0 z (hX0'sub hz)))
                (fun z hz => le_trans (degIn_mono G hX1'sub z) (hint1 z (hX1'sub hz)))
                htot' hneed0' hneed1'
              cases hrec : quotaLoop G V k q₀ q₁ X₀' X₁' f₀ (f₁ - 1) fuel with
              | mk S' st =>
                rw [hrec] at hih
                have hrec' : quotaLoop G V k q₀ q₁
                    (X₀ \ closedNbrsIn G X₀ {x}) (X₁ \ closedNbrsIn G X₁ {x}) f₀ (f₁ - 1) fuel = (S', st) := hrec
                dsimp only
                rw [hrec']
                dsimp only
                obtain ⟨hS'sub, hS'ind, hS'0, hS'1, hst⟩ := hih
                have hx_notS' : x ∉ S' := fun h => by
                  rcases Finset.mem_union.mp (hS'sub h) with h1 | h2
                  · exact hx_notX0 (hX0'sub h1)
                  · exact (Finset.mem_sdiff.mp h2).2
                      (Finset.mem_filter.mpr ⟨hxX1, Or.inl (Finset.mem_singleton_self x)⟩)
                have hx_nadj : ∀ z ∈ S', ¬ G.Adj x z := fun z hz hadj => by
                  rcases Finset.mem_union.mp (hS'sub hz) with h1 | h2
                  · exact (Finset.mem_sdiff.mp h1).2
                      (Finset.mem_filter.mpr ⟨hX0'sub h1, Or.inr ⟨x, Finset.mem_singleton_self x, hadj⟩⟩)
                  · exact (Finset.mem_sdiff.mp h2).2
                      (Finset.mem_filter.mpr ⟨hX1'sub h2, Or.inr ⟨x, Finset.mem_singleton_self x, hadj⟩⟩)
                have hS'0_eq : S' ∩ X₀ = S' ∩ X₀' := by
                  ext z; simp only [mem_inter]
                  exact ⟨fun ⟨hzS, hz0⟩ => ⟨hzS, (Finset.mem_union.mp (hS'sub hzS)).elim id
                    (fun h => absurd (hX1'sub h) (Finset.disjoint_left.mp hdisj hz0))⟩,
                    fun ⟨hzS, hz0'⟩ => ⟨hzS, hX0'sub hz0'⟩⟩
                have hS'1_eq : S' ∩ X₁ = S' ∩ X₁' := by
                  ext z; simp only [mem_inter]
                  exact ⟨fun ⟨hzS, hz1⟩ => ⟨hzS, (Finset.mem_union.mp (hS'sub hzS)).elim
                    (fun h => absurd (hX0'sub h) (Finset.disjoint_right.mp hdisj hz1)) id⟩,
                    fun ⟨hzS, hz1'⟩ => ⟨hzS, hX1'sub hz1'⟩⟩
                refine ⟨Finset.insert_subset (Finset.mem_union_right X₀ hxX1)
                          (Subset.trans hS'sub (Finset.union_subset_union hX0'sub hX1'sub)),
                        ?_, ?_, ?_, by omega⟩
                · intro a ha b hb hab
                  rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                    rcases Finset.mem_insert.mp hb with rfl | hb'
                  · exact G.loopless.irrefl _ hab
                  · exact hx_nadj b hb' hab
                  · exact hx_nadj a ha' hab.symm
                  · exact hS'ind a ha' b hb' hab
                · have hinter : insert x S' ∩ X₀ = S' ∩ X₀ := by
                    ext z; simp only [mem_inter, mem_insert]
                    exact ⟨fun ⟨h1, hz0⟩ => ⟨h1.elim (fun h => absurd (h ▸ hz0) hx_notX0) id, hz0⟩,
                           fun ⟨hzS, hz0⟩ => ⟨Or.inr hzS, hz0⟩⟩
                  rw [hinter, hS'0_eq, hS'0]
                · have hinter : insert x S' ∩ X₁ = insert x (S' ∩ X₁) := by
                    ext z; simp only [mem_inter, mem_insert]
                    exact ⟨fun ⟨h1, hz1⟩ => h1.elim Or.inl (fun h2 => Or.inr ⟨h2, hz1⟩),
                           fun h => h.elim (fun h1 => ⟨Or.inl h1, h1 ▸ hxX1⟩)
                             (fun ⟨h2, h3⟩ => ⟨Or.inr h2, h3⟩)⟩
                  rw [hinter, Finset.card_insert_of_notMem (fun h => hx_notS' (Finset.mem_inter.mp h).1),
                      hS'1_eq, hS'1]; omega
            | none =>
              -- Every vertex of `X₁` is high! Apply `fromIndependent_spec` with `(X, Y, r, t, b) = (X₁, X₀, f₁, f₀, q₀)`!
              have hX1_hi : ∀ x ∈ X₁, k ≤ degIn G V x := by
                intro x hx
                have hnone := List.find?_eq_none.mp hfind x ((Finset.mem_sort (· ≤ ·)).mpr hx)
                simpa using hnone
              have hX1_ind : IsIndep G X₁ := fun a ha b hb hab => by
                have := hOre a (hX1V ha) b (hX1V hb) hab
                have := hX1_hi a ha; have := hX1_hi b hb; omega
              have hres0 := residual_deg_bound G hOre hX1V hX0V hdisj.symm hX1_hi hint0
              have hfi := fromIndependent_spec G hq0 (by omega : q₀ < k) hOre f₀ f₁ X₁ X₀
                hf1_pos hX1V hX0V hdisj.symm hX1_ind hOre0 hres0
                (by have := hneed1 hf1_pos; unfold L₁ quotaNeed at this; omega)
                (by rw [add_comm f₁ f₀, add_comm X₁.card X₀.card]; exact htot)
                (Or.inr (by have := hneed0 hf0_pos; unfold L₀ quotaNeed at this; omega))
              cases hres_fi : fromIndependent G k X₁ X₀ f₁ f₀ with
              | mk S st =>
                rw [hres_fi] at hfi
                dsimp only
                obtain ⟨hsub, hind, h1, h0, hst⟩ := hfi
                exact ⟨by rwa [Finset.union_comm] at hsub, hind, h0, h1, by omega⟩
          · -- Symmetrically `X₁` has slack `L₁ + k - 2 ≤ X₁.card`!
            simp only [hs0, ↓reduceIte]
            have hs1 : L₁ + k - 2 ≤ X₁.card := by omega
            cases hfind : (X₀.sort (· ≤ ·)).find? (fun x => decide (degIn G V x < k)) with
            | some x =>
              have hxX0 : x ∈ X₀ := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hfind)
              have hxlow : degIn G V x < k := by simpa using List.find?_some hfind
              have hx_notX1 : x ∉ X₁ := Finset.disjoint_left.mp hdisj hxX0
              set X₀' := X₀ \ closedNbrsIn G X₀ {x}
              set X₁' := X₁ \ closedNbrsIn G X₁ {x}
              have hX0'sub : X₀' ⊆ X₀ := Finset.sdiff_subset
              have hX1'sub : X₁' ⊆ X₁ := Finset.sdiff_subset
              have hcl1_eq : (closedNbrsIn G X₁ {x}).card = degIn G X₁ x := by
                have heq : closedNbrsIn G X₁ {x} = nbrsIn G X₁ x := by
                  ext z
                  simp only [closedNbrsIn, nbrsIn, mem_filter, mem_singleton, exists_eq_left]
                  exact ⟨fun ⟨hz, h1⟩ => ⟨hz, h1.elim (fun h => absurd (h ▸ hz) hx_notX1) id⟩,
                         fun ⟨hz, h2⟩ => ⟨hz, Or.inr h2⟩⟩
                rw [heq]; rfl
              have hcl0_eq : (closedNbrsIn G X₀ {x}).card = degIn G X₀ x + 1 :=
                card_closedNbrsIn_singleton_le G hxX0
              have hdeg_tot : degIn G X₀ x + degIn G X₁ x ≤ k - 1 := by
                have h1 := degIn_mono G (Finset.union_subset hX0V hX1V) x
                rw [degIn_union_disjoint G hdisj x] at h1
                omega
              have hdeg0_le : degIn G X₀ x + 1 ≤ q₀ := hlow0 x hxX0 hxlow
              have hX0'card : X₀'.card = X₀.card - (closedNbrsIn G X₀ {x}).card :=
                Finset.card_sdiff_of_subset (Finset.filter_subset _ X₀)
              have hX1'card : X₁'.card = X₁.card - (closedNbrsIn G X₁ {x}).card :=
                Finset.card_sdiff_of_subset (Finset.filter_subset _ X₁)
              have htot' : k * ((f₀ - 1) + f₁) ≤ X₀'.card + X₁'.card := by
                have hkm : k * ((f₀ - 1) + f₁) + k = k * m := by
                  have : (f₀ - 1) + f₁ + 1 = m := by omega
                  rw [← this, Nat.mul_succ]
                omega
              have hneed1' : 0 < f₁ → quotaNeed q₁ f₁ ((f₀ - 1) + f₁) ≤ X₁'.card := by
                intro _; unfold quotaNeed; unfold L₁ quotaNeed at hs1; omega
              have hneed0' : 0 < f₀ - 1 → quotaNeed q₀ (f₀ - 1) ((f₀ - 1) + f₁) ≤ X₀'.card := by
                intro hpos
                have hn0 := hneed0 hf0_pos
                unfold L₀ quotaNeed at hn0
                unfold quotaNeed
                have hmul : q₀ * (f₀ - 1 - 1) + q₀ = q₀ * (f₀ - 1) := by
                  rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos]
                omega
              have hih := ih X₀' X₁' (f₀ - 1) f₁ (by omega)
                (Subset.trans hX0'sub hX0V) (Subset.trans hX1'sub hX1V)
                (Disjoint.mono hX0'sub hX1'sub hdisj)
                (hasStrictOreOn_mono G hX0'sub hOre0)
                (hasStrictOreOn_mono G hX1'sub hOre1)
                (fun z hz hzl => le_trans (Nat.add_le_add_right (degIn_mono G hX0'sub z) 1)
                  (hlow0 z (hX0'sub hz) hzl))
                (fun z hz hzl => le_trans (Nat.add_le_add_right (degIn_mono G hX1'sub z) 1)
                  (hlow1 z (hX1'sub hz) hzl))
                (fun z hz => le_trans (degIn_mono G hX0'sub z) (hint0 z (hX0'sub hz)))
                (fun z hz => le_trans (degIn_mono G hX1'sub z) (hint1 z (hX1'sub hz)))
                htot' hneed0' hneed1'
              cases hrec : quotaLoop G V k q₀ q₁ X₀' X₁' (f₀ - 1) f₁ fuel with
              | mk S' st =>
                rw [hrec] at hih
                have hrec' : quotaLoop G V k q₀ q₁
                    (X₀ \ closedNbrsIn G X₀ {x}) (X₁ \ closedNbrsIn G X₁ {x}) (f₀ - 1) f₁ fuel = (S', st) := hrec
                dsimp only
                rw [hrec']
                dsimp only
                obtain ⟨hS'sub, hS'ind, hS'0, hS'1, hst⟩ := hih
                have hx_notS' : x ∉ S' := fun h => by
                  rcases Finset.mem_union.mp (hS'sub h) with h1 | h2
                  · exact (Finset.mem_sdiff.mp h1).2
                      (Finset.mem_filter.mpr ⟨hxX0, Or.inl (Finset.mem_singleton_self x)⟩)
                  · exact hx_notX1 (hX1'sub h2)
                have hx_nadj : ∀ z ∈ S', ¬ G.Adj x z := fun z hz hadj => by
                  rcases Finset.mem_union.mp (hS'sub hz) with h1 | h2
                  · exact (Finset.mem_sdiff.mp h1).2
                      (Finset.mem_filter.mpr ⟨hX0'sub h1, Or.inr ⟨x, Finset.mem_singleton_self x, hadj⟩⟩)
                  · exact (Finset.mem_sdiff.mp h2).2
                      (Finset.mem_filter.mpr ⟨hX1'sub h2, Or.inr ⟨x, Finset.mem_singleton_self x, hadj⟩⟩)
                have hS'0_eq : S' ∩ X₀ = S' ∩ X₀' := by
                  ext z; simp only [mem_inter]
                  exact ⟨fun ⟨hzS, hz0⟩ => ⟨hzS, (Finset.mem_union.mp (hS'sub hzS)).elim id
                    (fun h => absurd (hX1'sub h) (Finset.disjoint_left.mp hdisj hz0))⟩,
                    fun ⟨hzS, hz0'⟩ => ⟨hzS, hX0'sub hz0'⟩⟩
                have hS'1_eq : S' ∩ X₁ = S' ∩ X₁' := by
                  ext z; simp only [mem_inter]
                  exact ⟨fun ⟨hzS, hz1⟩ => ⟨hzS, (Finset.mem_union.mp (hS'sub hzS)).elim
                    (fun h => absurd (hX0'sub h) (Finset.disjoint_right.mp hdisj hz1)) id⟩,
                    fun ⟨hzS, hz1'⟩ => ⟨hzS, hX1'sub hz1'⟩⟩
                refine ⟨Finset.insert_subset (Finset.mem_union_left X₁ hxX0)
                          (Subset.trans hS'sub (Finset.union_subset_union hX0'sub hX1'sub)),
                        ?_, ?_, ?_, by omega⟩
                · intro a ha b hb hab
                  rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                    rcases Finset.mem_insert.mp hb with rfl | hb'
                  · exact G.loopless.irrefl _ hab
                  · exact hx_nadj b hb' hab
                  · exact hx_nadj a ha' hab.symm
                  · exact hS'ind a ha' b hb' hab
                · have hinter : insert x S' ∩ X₀ = insert x (S' ∩ X₀) := by
                    ext z; simp only [mem_inter, mem_insert]
                    exact ⟨fun ⟨h1, hz0⟩ => h1.elim Or.inl (fun h2 => Or.inr ⟨h2, hz0⟩),
                           fun h => h.elim (fun h1 => ⟨Or.inl h1, h1 ▸ hxX0⟩)
                             (fun ⟨h2, h3⟩ => ⟨Or.inr h2, h3⟩)⟩
                  rw [hinter, Finset.card_insert_of_notMem (fun h => hx_notS' (Finset.mem_inter.mp h).1),
                      hS'0_eq, hS'0]; omega
                · have hinter : insert x S' ∩ X₁ = S' ∩ X₁ := by
                    ext z; simp only [mem_inter, mem_insert]
                    exact ⟨fun ⟨h1, hz1⟩ => ⟨h1.elim (fun h => absurd (h ▸ hz1) hx_notX1) id, hz1⟩,
                           fun ⟨hzS, hz1⟩ => ⟨Or.inr hzS, hz1⟩⟩
                  rw [hinter, hS'1_eq, hS'1]
            | none =>
              have hX0_hi : ∀ x ∈ X₀, k ≤ degIn G V x := by
                intro x hx
                have hnone := List.find?_eq_none.mp hfind x ((Finset.mem_sort (· ≤ ·)).mpr hx)
                simpa using hnone
              have hX0_ind : IsIndep G X₀ := fun a ha b hb hab => by
                have := hOre a (hX0V ha) b (hX0V hb) hab
                have := hX0_hi a ha; have := hX0_hi b hb; omega
              have hres1 := residual_deg_bound G hOre hX0V hX1V hdisj hX0_hi hint1
              exact fromIndependent_spec G hq1 (by omega : q₁ < k) hOre f₁ f₀ X₀ X₁
                hf0_pos hX0V hX1V hdisj hX0_ind hOre1 hres1
                (by have := hneed0 hf0_pos; unfold L₀ quotaNeed at this; omega)
                htot
                (Or.inr (by have := hneed1 hf1_pos; unfold L₁ quotaNeed at this; omega))

/-- Deterministic quota completion at a full stop with nonzero remainders (**Proposition 3.3**).
Returns `(S, steps)` with `T ⊆ S`, `|S ∩ V₀| = r₀`, `|S ∩ V₁| = r₁`, and `steps ≤ s`. -/
def completeQuotas (V V₁ T : Finset (Fin N)) (k s : ℕ) : Finset (Fin N) × ℕ :=
  let V₀ := V \ V₁
  let r₀ := V₀.card % s
  let r₁ := V₁.card % s
  let q₀ := V₀.card / s
  let q₁ := V₁.card / s
  let X₀ := V₀ \ closedNbrsIn G V T
  let X₁ := V₁ \ closedNbrsIn G V T
  let f₀ := r₀ - (T ∩ V₀).card
  let f₁ := r₁ - (T ∩ V₁).card
  let (S', st) := quotaLoop G V k q₀ q₁ X₀ X₁ f₀ f₁ (f₀ + f₁)
  (T ∪ S', st)

/-- Proof of **Proposition 3.3 (`prop:quota`)**. -/
lemma completeQuotas_spec {V V₁ T : Finset (Fin N)} {k s : ℕ}
    (hk : 2 ≤ k) (hs : 2 ≤ s) (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k)
    (hV₁ : V₁ ⊆ V) (hfull0 : s ≤ (V \ V₁).card) (hfull1 : s ≤ V₁.card)
    (hrem : (V \ V₁).card % s + V₁.card % s = s)
    (hTsub : T ⊆ V) (hTind : IsIndep G T)
    (hTlow : ∀ x ∈ T, degIn G V x < k)
    (hTdeg0 : ∀ x ∈ T, degIn G (V \ V₁) x ≤ (V \ V₁).card / s)
    (hTdeg1 : ∀ x ∈ T, degIn G V₁ x ≤ V₁.card / s)
    (hTcap0 : (T ∩ (V \ V₁)).card ≤ (V \ V₁).card % s)
    (hTcap1 : (T ∩ V₁).card ≤ V₁.card % s)
    (hOre0 : HasStrictOreOn G ((V \ V₁) \ T) ((V \ V₁).card / s))
    (hOre1 : HasStrictOreOn G (V₁ \ T) (V₁.card / s))
    (hlow0 : ∀ x ∈ (V \ V₁) \ T, degIn G V x < k →
      degIn G ((V \ V₁) \ T) x + 1 ≤ (V \ V₁).card / s)
    (hlow1 : ∀ x ∈ V₁ \ T, degIn G V x < k →
      degIn G (V₁ \ T) x + 1 ≤ V₁.card / s)
    (hh0 : ∀ x ∈ V \ V₁, sideScore G V (V \ V₁) k s x ≤ 1)
    (hh1 : ∀ y ∈ V₁, sideScore G V V₁ k s y ≤ 1)
    (hcross : ∀ x ∈ V \ V₁, ∀ y ∈ V₁, G.Adj x y →
      sideScore G V (V \ V₁) k s x + sideScore G V V₁ k s y ≤ 1) :
    let V₀ := V \ V₁
    let (S, st) := completeQuotas G V V₁ T k s
    T ⊆ S ∧ S ⊆ V ∧ IsIndep G S ∧ S.card = s ∧
    (S ∩ V₀).card = V₀.card % s ∧ (S ∩ V₁).card = V₁.card % s ∧
    (V₀ \ S).card = s * (V₀.card / s) ∧ (V₁ \ S).card = s * (V₁.card / s) ∧
    HasStrictOreOn G (V₀ \ S) (V₀.card / s) ∧ HasStrictOreOn G (V₁ \ S) (V₁.card / s) ∧
    st ≤ s := by
  dsimp only [completeQuotas]
  set V₀ := V \ V₁
  set r₀ := V₀.card % s
  set r₁ := V₁.card % s
  set q₀ := V₀.card / s
  set q₁ := V₁.card / s
  set X₀ := V₀ \ closedNbrsIn G V T
  set X₁ := V₁ \ closedNbrsIn G V T
  set f₀ := r₀ - (T ∩ V₀).card
  set f₁ := r₁ - (T ∩ V₁).card
  have hq0_pos : 1 ≤ q₀ := Nat.div_pos hfull0 (by omega)
  have hq1_pos : 1 ≤ q₁ := Nat.div_pos hfull1 (by omega)
  have hcard_sum : V₀.card + V₁.card = k * s := by
    rw [Finset.card_sdiff_of_subset hV₁, hVcard]
    have : V₁.card ≤ k * s := by rw [← hVcard]; exact Finset.card_le_card hV₁
    omega
  have hdiv0 : s * q₀ + r₀ = V₀.card := Nat.div_add_mod V₀.card s
  have hdiv1 : s * q₁ + r₁ = V₁.card := Nat.div_add_mod V₁.card s
  have hq_sum : q₀ + q₁ + 1 = k := by nlinarith
  have hT_split : (T ∩ V₀).card + (T ∩ V₁).card = T.card := by
    have hdisjT : Disjoint (T ∩ V₀) (T ∩ V₁) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right Finset.sdiff_disjoint
    have hunionT : (T ∩ V₀) ∪ (T ∩ V₁) = T := by
      ext x; simp only [mem_union, mem_inter, V₀, mem_sdiff]
      exact ⟨fun h => h.elim And.left And.left,
             fun hx => if h1 : x ∈ V₁ then Or.inr ⟨hx, h1⟩ else Or.inl ⟨hx, hTsub hx, h1⟩⟩
    rw [← Finset.card_union_of_disjoint hdisjT, hunionT]
  have hm_eq : f₀ + f₁ = s - T.card := by omega
  have hTle_s : T.card ≤ s := by omega
  -- Initial capacity bounds `eq:initial`:
  -- `|V₀ ∩ cl(T)| ≤ q₀ * |T| + |T ∩ V₀|`, `|V₁ ∩ cl(T)| ≤ q₁ * |T| + |T ∩ V₁|`, `|cl(T)| ≤ k * |T|`
  have hcl_tot : (closedNbrsIn G V T).card ≤ k * T.card := by
    calc (closedNbrsIn G V T).card
        ≤ ∑ x ∈ T, (degIn G V x + 1) := card_closedNbrsIn_le_sum G hTsub
      _ ≤ ∑ _x ∈ T, k := Finset.sum_le_sum (fun x hx => by have := hTlow x hx; omega)
      _ = k * T.card := by simp [mul_comm]
  have hcl_side : ∀ (side : Finset (Fin N)) (q : ℕ),
      side ⊆ V → (∀ t ∈ T, degIn G side t ≤ q) →
      (side ∩ closedNbrsIn G V T).card ≤ q * T.card + (T ∩ side).card := by
    intro side q _ hdeg
    have hsub : side ∩ closedNbrsIn G V T ⊆
        (T ∩ side) ∪ T.biUnion (fun t => nbrsIn G side t) := by
      intro y hy
      rw [Finset.mem_inter] at hy
      have hy_cl := (Finset.mem_filter.mp hy.2).2
      rw [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion]
      rcases hy_cl with hyT | ⟨t, htT, hty⟩
      · exact Or.inl ⟨hyT, hy.1⟩
      · exact Or.inr ⟨t, htT, (mem_nbrsIn G).mpr ⟨hy.1, hty⟩⟩
    calc (side ∩ closedNbrsIn G V T).card
        ≤ ((T ∩ side) ∪ T.biUnion (fun t => nbrsIn G side t)).card := Finset.card_le_card hsub
      _ ≤ (T ∩ side).card + (T.biUnion (fun t => nbrsIn G side t)).card := Finset.card_union_le _ _
      _ ≤ (T ∩ side).card + ∑ t ∈ T, (nbrsIn G side t).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (T ∩ side).card + ∑ _t ∈ T, q :=
          Nat.add_le_add_left (Finset.sum_le_sum (fun t ht => hdeg t ht)) _
      _ = q * T.card + (T ∩ side).card := by simp [mul_comm, add_comm]
  have hX0_ge : q₀ * (f₀ + f₁) + f₀ ≤ X₀.card := by
    have h1 := hcl_side V₀ q₀ Finset.sdiff_subset hTdeg0
    have hX0c : X₀.card = V₀.card - (V₀ ∩ closedNbrsIn G V T).card := by
      have : V₀ \ closedNbrsIn G V T = V₀ \ (V₀ ∩ closedNbrsIn G V T) := by
        ext z; simp only [mem_sdiff, mem_inter]; tauto
      rw [show X₀ = V₀ \ closedNbrsIn G V T from rfl, this,
          Finset.card_sdiff_of_subset Finset.inter_subset_left]
    have hmul : q₀ * (s - T.card) + q₀ * T.card = q₀ * s := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hTle_s]
    have : s * q₀ = q₀ * s := mul_comm s q₀
    rw [hm_eq]; omega
  have hX1_ge : q₁ * (f₀ + f₁) + f₁ ≤ X₁.card := by
    have h1 := hcl_side V₁ q₁ hV₁ hTdeg1
    have hX1c : X₁.card = V₁.card - (V₁ ∩ closedNbrsIn G V T).card := by
      have : V₁ \ closedNbrsIn G V T = V₁ \ (V₁ ∩ closedNbrsIn G V T) := by
        ext z; simp only [mem_sdiff, mem_inter]; tauto
      rw [show X₁ = V₁ \ closedNbrsIn G V T from rfl, this,
          Finset.card_sdiff_of_subset Finset.inter_subset_left]
    have hmul : q₁ * (s - T.card) + q₁ * T.card = q₁ * s := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hTle_s]
    have : s * q₁ = q₁ * s := mul_comm s q₁
    rw [hm_eq]; omega
  have htot_ge : k * (f₀ + f₁) ≤ X₀.card + X₁.card := by
    have hdisjX : Disjoint X₀ X₁ :=
      Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset Finset.sdiff_disjoint
    have hunionX : X₀ ∪ X₁ = V \ closedNbrsIn G V T := by
      ext z; simp only [X₀, X₁, V₀, mem_union, mem_sdiff]
      exact ⟨fun h => h.elim (fun ⟨⟨hzV, _⟩, hnc⟩ => ⟨hzV, hnc⟩) (fun ⟨hz1, hnc⟩ => ⟨hV₁ hz1, hnc⟩),
             fun ⟨hzV, hnc⟩ => if h1 : z ∈ V₁ then Or.inr ⟨h1, hnc⟩ else Or.inl ⟨⟨hzV, h1⟩, hnc⟩⟩
    have hcl_sub : closedNbrsIn G V T ⊆ V := Finset.filter_subset _ V
    rw [← Finset.card_union_of_disjoint hdisjX, hunionX,
        Finset.card_sdiff_of_subset hcl_sub, hVcard, hm_eq]
    have hmul : k * (s - T.card) + k * T.card = k * s := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hTle_s]
    omega
  have hneed0 : 0 < f₀ → quotaNeed q₀ f₀ (f₀ + f₁) ≤ X₀.card := by
    intro hf0_pos
    unfold quotaNeed
    have hmul : q₀ * (f₀ + f₁) = q₀ * (f₀ - 1) + q₀ + q₀ * f₁ := by
      have h1 : q₀ * (f₀ - 1) + q₀ = q₀ * f₀ := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hf0_pos]
      rw [Nat.mul_add]; omega
    have hle1 : f₁ ≤ q₀ * f₁ := Nat.le_mul_of_pos_left f₁ hq0_pos
    omega
  have hneed1 : 0 < f₁ → quotaNeed q₁ f₁ (f₀ + f₁) ≤ X₁.card := by
    intro hf1_pos
    unfold quotaNeed
    have hmul : q₁ * (f₀ + f₁) = q₁ * f₀ + (q₁ * (f₁ - 1) + q₁) := by
      have h1 : q₁ * (f₁ - 1) + q₁ = q₁ * f₁ := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hf1_pos]
      rw [Nat.mul_add]; omega
    have hle1 : f₀ ≤ q₁ * f₀ := Nat.le_mul_of_pos_left f₀ hq1_pos
    omega
  have hX0_sub_diff : X₀ ⊆ V₀ \ T := by
    intro z hz
    rw [Finset.mem_sdiff] at hz ⊢
    exact ⟨hz.1, fun hzT => hz.2 (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hz.1, Or.inl hzT⟩)⟩
  have hX1_sub_diff : X₁ ⊆ V₁ \ T := by
    intro z hz
    rw [Finset.mem_sdiff] at hz ⊢
    exact ⟨hz.1, fun hzT => hz.2 (Finset.mem_filter.mpr ⟨hV₁ hz.1, Or.inl hzT⟩)⟩
  obtain ⟨hintV0, hintV1⟩ := internal_deg_le_pred_of_fullstop G hk hOre hV₁ hq_sum hq0_pos hq1_pos
    hh0 hh1 hcross
  have hloop := quotaLoop_spec G hk hq0_pos hq1_pos hq_sum hOre (f₀ + f₁) X₀ X₁ f₀ f₁ le_rfl
    (Subset.trans Finset.sdiff_subset Finset.sdiff_subset)
    (Subset.trans Finset.sdiff_subset hV₁)
    (Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset Finset.sdiff_disjoint)
    (hasStrictOreOn_mono G hX0_sub_diff hOre0)
    (hasStrictOreOn_mono G hX1_sub_diff hOre1)
    (fun z hz hzl => le_trans (Nat.add_le_add_right (degIn_mono G hX0_sub_diff z) 1)
      (hlow0 z (hX0_sub_diff hz) hzl))
    (fun z hz hzl => le_trans (Nat.add_le_add_right (degIn_mono G hX1_sub_diff z) 1)
      (hlow1 z (hX1_sub_diff hz) hzl))
    (fun z hz => le_trans (degIn_mono G Finset.sdiff_subset z) (hintV0 z (Finset.sdiff_subset hz)))
    (fun z hz => le_trans (degIn_mono G Finset.sdiff_subset z) (hintV1 z (Finset.sdiff_subset hz)))
    htot_ge hneed0 hneed1
  cases hres : quotaLoop G V k q₀ q₁ X₀ X₁ f₀ f₁ (f₀ + f₁) with
  | mk S' st =>
    rw [hres] at hloop
    obtain ⟨hS'sub, hS'ind, hS'0, hS'1, hst⟩ := hloop
    have hS'_not_cl : ∀ z ∈ S', z ∉ closedNbrsIn G V T := fun z hz =>
      (Finset.mem_union.mp (hS'sub hz)).elim (fun h => (Finset.mem_sdiff.mp h).2)
        (fun h => (Finset.mem_sdiff.mp h).2)
    have hdisj_TS' : Disjoint T S' := Finset.disjoint_left.mpr fun t ht hS =>
      hS'_not_cl t hS (Finset.mem_filter.mpr ⟨hTsub ht, Or.inl ht⟩)
    have hno_TS' : ∀ t ∈ T, ∀ z ∈ S', ¬ G.Adj t z := fun t ht z hz hadj => by
      have hzV : z ∈ V := (Finset.mem_union.mp (hS'sub hz)).elim
        (fun h => Finset.sdiff_subset (Finset.sdiff_subset h))
        (fun h => hV₁ (Finset.sdiff_subset h))
      exact hS'_not_cl z hz (Finset.mem_filter.mpr ⟨hzV, Or.inr ⟨t, ht, hadj⟩⟩)
    have hS'V0 : S' ∩ V₀ = S' ∩ X₀ := by
      ext z; simp only [mem_inter, X₀, mem_sdiff]
      exact ⟨fun ⟨hzS, hz0⟩ => ⟨hzS, hz0, hS'_not_cl z hzS⟩, fun ⟨hzS, hz0, _⟩ => ⟨hzS, hz0⟩⟩
    have hS'V1 : S' ∩ V₁ = S' ∩ X₁ := by
      ext z; simp only [mem_inter, X₁, mem_sdiff]
      exact ⟨fun ⟨hzS, hz1⟩ => ⟨hzS, hz1, hS'_not_cl z hzS⟩, fun ⟨hzS, hz1, _⟩ => ⟨hzS, hz1⟩⟩
    have hS_V0 : ((T ∪ S') ∩ V₀).card = r₀ := by
      rw [Finset.union_inter_distrib_right,
          Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj_TS'),
          hS'V0, hS'0]
      omega
    have hS_V1 : ((T ∪ S') ∩ V₁).card = r₁ := by
      rw [Finset.union_inter_distrib_right,
          Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj_TS'),
          hS'V1, hS'1]
      omega
    have hSsub : T ∪ S' ⊆ V := Finset.union_subset hTsub
      (Subset.trans hS'sub (Finset.union_subset (Subset.trans Finset.sdiff_subset Finset.sdiff_subset)
        (Subset.trans Finset.sdiff_subset hV₁)))
    have hScard : (T ∪ S').card = s := by
      have hdisjS : Disjoint ((T ∪ S') ∩ V₀) ((T ∪ S') ∩ V₁) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right Finset.sdiff_disjoint
      have hunionS : ((T ∪ S') ∩ V₀) ∪ ((T ∪ S') ∩ V₁) = T ∪ S' := by
        ext z; simp only [mem_union, mem_inter, V₀, mem_sdiff]
        exact ⟨fun h => h.elim And.left And.left,
               fun hz => if h1 : z ∈ V₁ then Or.inr ⟨hz, h1⟩ else Or.inl ⟨hz, hSsub (Finset.mem_union.mpr hz), h1⟩⟩
      rw [← hunionS, Finset.card_union_of_disjoint hdisjS, hS_V0, hS_V1, hrem]
    have hV0_rem : (V₀ \ (T ∪ S')).card = s * q₀ := by
      have h1 : V₀ \ (T ∪ S') = V₀ \ ((T ∪ S') ∩ V₀) := by ext z; simp only [mem_sdiff, mem_inter]; tauto
      rw [h1, Finset.card_sdiff_of_subset Finset.inter_subset_right, hS_V0]
      omega
    have hV1_rem : (V₁ \ (T ∪ S')).card = s * q₁ := by
      have h1 : V₁ \ (T ∪ S') = V₁ \ ((T ∪ S') ∩ V₁) := by ext z; simp only [mem_sdiff, mem_inter]; tauto
      rw [h1, Finset.card_sdiff_of_subset Finset.inter_subset_right, hS_V1]
      omega
    refine ⟨Finset.subset_union_left, hSsub, ?_, hScard, hS_V0, hS_V1, hV0_rem, hV1_rem,
            hasStrictOreOn_mono G (Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left) hOre0,
            hasStrictOreOn_mono G (Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left) hOre1,
            by omega⟩
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with haT | haS <;>
      rcases Finset.mem_union.mp hb with hbT | hbS
    · exact hTind a haT b hbT hab
    · exact hno_TS' a haT b hbS hab
    · exact hno_TS' b hbT a haS hab.symm
    · exact hS'ind a haS b hbS hab

end StrictQuota

end KKMS
