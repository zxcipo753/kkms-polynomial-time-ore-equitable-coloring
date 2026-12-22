module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases

/-!
# Convex Cost Functions and Exact Rational Polynomial Bounds (Sections 8, 10, 11.2, 12.1, 12.3)

Proves all exact rational cost properties and polynomial inequalities used in the exchange
comparison (eq. (12)–(13) of `main.tex`), including:
- `stdCost`, `modCost` (modified `b = 2, k = 3` increments `0, 1/8, 1/5`), `costFn`, `lamFn`, `muFn`
- Nonnegativity, monotonicity, zero-through-`(b + 1)` property, convexity (`lamFn ≤ muFn`)
- Full-run lower bound `P_val ≥ d - 2b` (strict for `d > 2b`), eq. (13)
- Proposition 11.2 / Lemma 12.1 deficient-run bound (`k = 3, ρ = 2, d ≤ 2b + 1`):
  loss `≤ 1/5` per site for `b = 2` (modified), `≤ 4/9` per site for `b ≥ 3`
- Proposition 12.3 deficient-run bound (`k = 2, ρ = 1, d ≤ 2b + 1`):
  strict loss `< 1` per site for all `b ≥ 2`
-/

@[expose] public section

namespace KKOre.Poly

/-- Cost threshold `ℓ`: `3` for `b = 2`, and `b + 2` for `b ≥ 3`. -/
def threshold (b : ℕ) : ℕ :=
  if b = 2 then 3 else b + 2

/-- Denominator `L(k)`: `3k + 4` for `b = 2`, and `(b - 1)(2k + b)` for `b ≥ 3`. -/
def denomL (b k : ℕ) : ℚ :=
  if b = 2 then 3 * (k : ℚ) + 4 else ((b : ℚ) - 1) * (2 * (k : ℚ) + (b : ℚ))

lemma denomL_pos {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) : 0 < denomL b k := by
  unfold denomL
  split_ifs with h
  · have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  · have hb3 : (3 : ℚ) ≤ (b : ℚ) := by
      have : 3 ≤ b := by omega
      exact_mod_cast this
    have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    nlinarith

/-- Standard convex cost `f_x(D) = C((D - ℓ)_+ + 1, 2) / L(k)` for `k ≥ 2`, `0` for `k ≤ 1`. -/
def stdCost (b k D : ℕ) : ℚ :=
  if k ≤ 1 then 0
  else
    let t : ℕ := D - threshold b
    ((t * (t + 1) : ℕ) : ℚ) / (2 * denomL b k)

/-- Modified convex cost for `b = 2, k = 3` (Proposition 11.2 and Lemma 12.1):
increments `0` on `1..3`, `1/8` at `4`, and `1/5` on `D ≥ 5`. -/
def modCost (D : ℕ) : ℚ :=
  if D ≤ 3 then 0
  else if D = 4 then 1 / 8
  else 1 / 8 + ((D - 4 : ℕ) : ℚ) / 5

/-- Unified cost function: uses `modCost` when `useMod = true ∧ b = 2 ∧ k = 3`, else `stdCost`. -/
def costFn (useMod : Bool) (b k D : ℕ) : ℚ :=
  if useMod && b == 2 && k == 3 then modCost D else stdCost b k D

/-- Downward saving `λ_x(d) = f_x(d) - f_x(d - 1)` (with `f_x(-1) = 0`, so `λ_x(0) = 0`). -/
def lamFn (useMod : Bool) (b k d : ℕ) : ℚ :=
  if d = 0 then 0 else costFn useMod b k d - costFn useMod b k (d - 1)

/-- Upward gain cost `μ_x(d) = f_x(d + 1) - f_x(d)`. -/
def muFn (useMod : Bool) (b k d : ℕ) : ℚ :=
  costFn useMod b k (d + 1) - costFn useMod b k d

/-- Closed form of standard `lamFn` for `k ≥ 2`. -/
lemma stdCost_sub_pred {b k d : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (hd : 0 < d) :
    stdCost b k d - stdCost b k (d - 1) = ((d - threshold b : ℕ) : ℚ) / denomL b k := by
  have hk1 : ¬ k ≤ 1 := by omega
  have hL : denomL b k ≠ 0 := ne_of_gt (denomL_pos hb hk)
  simp only [stdCost, hk1, ↓reduceIte]
  by_cases hle : d ≤ threshold b
  · have h1 : d - threshold b = 0 := Nat.sub_eq_zero_of_le hle
    have h2 : d - 1 - threshold b = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [h1, h2]
  · have hlt : threshold b < d := Nat.lt_of_not_ge hle
    set t := d - threshold b
    have ht_pos : 1 ≤ t := by omega
    have hpred : d - 1 - threshold b = t - 1 := by omega
    rw [hpred]
    have hnat : t * (t + 1) = (t - 1) * ((t - 1) + 1) + 2 * t := by
      have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel ht_pos
      rw [ht1]
      have hmul : (t - 1) * t + t = t * t := by
        calc (t - 1) * t + t = ((t - 1) + 1) * t := by ring
          _ = t * t := by rw [ht1]
      nlinarith
    have hq : ((t * (t + 1) : ℕ) : ℚ) - (((t - 1) * ((t - 1) + 1) : ℕ) : ℚ) = 2 * (t : ℚ) := by
      have : ((t * (t + 1) : ℕ) : ℚ) = (((t - 1) * ((t - 1) + 1) : ℕ) : ℚ) + 2 * (t : ℚ) := by
        exact_mod_cast hnat
      linarith
    field_simp [hL]
    linarith

lemma stdCost_succ_sub {b k d : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) :
    stdCost b k (d + 1) - stdCost b k d = ((d + 1 - threshold b : ℕ) : ℚ) / denomL b k := by
  simpa using stdCost_sub_pred hb hk (Nat.succ_pos d)

lemma modCost_sub_pred (d : ℕ) (hd : 0 < d) :
    modCost d - modCost (d - 1) =
      if d ≤ 3 then 0 else if d = 4 then 1 / 8 else 1 / 5 := by
  unfold modCost
  by_cases h3 : d ≤ 3
  · have h3' : d - 1 ≤ 3 := by omega
    simp [h3, h3']
  · by_cases h4 : d = 4
    · subst h4; norm_num
    · have hgt4 : 5 ≤ d := by omega
      by_cases h5 : d = 5
      · subst h5; norm_num
      · have hgt5 : 6 ≤ d := by omega
        have hnot3 : ¬ d ≤ 3 := by omega
        have hnot4 : d ≠ 4 := by omega
        have hp_not3 : ¬ d - 1 ≤ 3 := by omega
        have hp_not4 : d - 1 ≠ 4 := by omega
        simp only [hnot3, hnot4, hp_not3, hp_not4, ↓reduceIte]
        have hsub : (d - 4 : ℕ) = (d - 1 - 4 : ℕ) + 1 := by omega
        rw [hsub]
        push_cast
        ring

lemma modCost_succ_sub (d : ℕ) :
    modCost (d + 1) - modCost d =
      if d ≤ 2 then 0 else if d = 3 then 1 / 8 else 1 / 5 := by
  have h := modCost_sub_pred (d + 1) (Nat.succ_pos d)
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  split_ifs <;> first | rfl | omega

lemma costFn_nonneg (useMod : Bool) {b k : ℕ} (hb : 2 ≤ b) (D : ℕ) :
    0 ≤ costFn useMod b k D := by
  unfold costFn
  split_ifs with h
  · unfold modCost
    split_ifs
    · norm_num
    · norm_num
    · have h1 : (0 : ℚ) ≤ ((D - 4 : ℕ) : ℚ) / 5 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
      linarith
  · unfold stdCost
    split_ifs with hk
    · norm_num
    · have hk2 : 2 ≤ k := by omega
      have hL : 0 < denomL b k := denomL_pos hb hk2
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)

lemma costFn_eq_zero_of_le_b_add_one (useMod : Bool) {b k D : ℕ} (_hb : 2 ≤ b) (hD : D ≤ b + 1) :
    costFn useMod b k D = 0 := by
  unfold costFn
  split_ifs with h
  · have hb2 : b = 2 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.2
    unfold modCost
    have hD3 : D ≤ 3 := by omega
    simp [hD3]
  · unfold stdCost
    split_ifs with hk
    · rfl
    · have hle : D ≤ threshold b := by
        unfold threshold
        split_ifs <;> omega
      have hsub : D - threshold b = 0 := Nat.sub_eq_zero_of_le hle
      simp [hsub]

lemma lamFn_nonneg (useMod : Bool) {b k : ℕ} (hb : 2 ≤ b) (d : ℕ) :
    0 ≤ lamFn useMod b k d := by
  unfold lamFn
  split_ifs with hd0
  · exact le_rfl
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    unfold costFn
    split_ifs with h
    · rw [modCost_sub_pred d hd]
      split_ifs <;> norm_num
    · by_cases hk : k ≤ 1
      · simp [stdCost, hk]
      · rw [stdCost_sub_pred hb (by omega) hd]
        have hL : 0 < denomL b k := denomL_pos hb (by omega)
        exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hL)

lemma muFn_nonneg (useMod : Bool) {b k : ℕ} (hb : 2 ≤ b) (d : ℕ) :
    0 ≤ muFn useMod b k d := by
  have h := lamFn_nonneg useMod hb (k := k) (d + 1)
  simpa [lamFn, muFn] using h

lemma costFn_mono (useMod : Bool) {b k : ℕ} (hb : 2 ≤ b) :
    Monotone (costFn useMod b k) := by
  refine monotone_nat_of_le_succ (fun d => ?_)
  have h := muFn_nonneg useMod hb (k := k) d
  unfold muFn at h
  linarith

lemma lamFn_le_muFn (useMod : Bool) {b k : ℕ} (hb : 2 ≤ b) (d : ℕ) :
    lamFn useMod b k d ≤ muFn useMod b k d := by
  by_cases hd0 : d = 0
  · subst hd0
    simpa [lamFn] using muFn_nonneg useMod hb (k := k) 0
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    unfold lamFn muFn costFn
    simp only [hd0, ↓reduceIte]
    split_ifs with h
    · rw [modCost_sub_pred d hd, modCost_succ_sub d]
      split_ifs <;> first | omega | norm_num
    · by_cases hk : k ≤ 1
      · simp [stdCost, hk]
      · rw [stdCost_sub_pred hb (by omega) hd, stdCost_succ_sub hb (by omega)]
        have hL : 0 < denomL b k := denomL_pos hb (by omega)
        have hle : d - threshold b ≤ d + 1 - threshold b := by omega
        have hq : ((d - threshold b : ℕ) : ℚ) ≤ ((d + 1 - threshold b : ℕ) : ℚ) := by exact_mod_cast hle
        exact div_le_div_of_nonneg_right hq (le_of_lt hL)

lemma lamFn_eq_zero_of_le_threshold (useMod : Bool) {b k d : ℕ} (hb : 2 ≤ b) (hd : d ≤ threshold b) :
    lamFn useMod b k d = 0 := by
  by_cases hd0 : d = 0
  · simp [lamFn, hd0]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    unfold lamFn costFn
    simp only [hd0, ↓reduceIte]
    split_ifs with h
    · have hb2 : b = 2 := by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2
      rw [modCost_sub_pred d hdpos]
      have hd3 : d ≤ 3 := by unfold threshold at hd; simp [hb2] at hd; omega
      simp [hd3]
    · by_cases hk : k ≤ 1
      · simp [stdCost, hk]
      · rw [stdCost_sub_pred hb (by omega) hdpos]
        have hsub : d - threshold b = 0 := Nat.sub_eq_zero_of_le hd
        simp [hsub]

lemma muFn_eq_zero_of_lt_threshold (useMod : Bool) {b k d : ℕ} (hb : 2 ≤ b) (hd : d + 1 ≤ threshold b) :
    muFn useMod b k d = 0 := by
  have h := lamFn_eq_zero_of_le_threshold useMod hb (k := k) hd
  simpa [lamFn, muFn] using h

lemma lamFn_eq_zero_of_le_one (useMod : Bool) {b k : ℕ} (hk : k ≤ 1) (d : ℕ) :
    lamFn useMod b k d = 0 := by
  have hk3 : (k == 3) = false := by simp; omega
  unfold lamFn costFn
  simp [hk3, stdCost, hk]

lemma muFn_eq_zero_of_le_one (useMod : Bool) {b k : ℕ} (hk : k ≤ 1) (d : ℕ) :
    muFn useMod b k d = 0 := by
  have hk3 : (k == 3) = false := by simp; omega
  unfold muFn costFn
  simp [hk3, stdCost, hk]

/-- Comparison polynomial `P_x(ρ) = ρ * d * λ_x(d) - b * (2b + k - d) * μ_x(d)`. -/
def P_val (useMod : Bool) (b k ρ d : ℕ) : ℚ :=
  (ρ : ℚ) * (d : ℚ) * lamFn useMod b k d -
    (b : ℚ) * ((2 * b + k : ℚ) - (d : ℚ)) * muFn useMod b k d

/-- Exact algebraic identity (eq. (13)) for standard costs when `d ≥ threshold b` and `k ≥ 2`. -/
theorem denomL_mul_P_val_std {b k d : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (hd : threshold b ≤ d) :
    denomL b k * P_val false b k k d =
      if b = 2 then
        (3 * (k : ℚ) + 4) * ((d : ℚ) - 4) + ((k : ℚ) + 2) * ((d : ℚ) - 4) ^ 2
      else
        (b : ℚ) * (k : ℚ) * ((b : ℚ) - 3) +
          ((b : ℚ) - 1) * (2 * (k : ℚ) + (b : ℚ)) * ((d : ℚ) - 2 * (b : ℚ)) +
          ((k : ℚ) + (b : ℚ)) * ((d : ℚ) - 2 * (b : ℚ)) ^ 2 := by
  have hd_pos : 0 < d := by unfold threshold at hd; split_ifs at hd <;> omega
  have hL_ne : denomL b k ≠ 0 := ne_of_gt (denomL_pos hb hk)
  have hlam : lamFn false b k d = ((d - threshold b : ℕ) : ℚ) / denomL b k := by
    unfold lamFn costFn
    simp only [Nat.ne_of_gt hd_pos, ↓reduceIte, Bool.false_and]
    exact stdCost_sub_pred hb hk hd_pos
  have hmu : muFn false b k d = ((d + 1 - threshold b : ℕ) : ℚ) / denomL b k := by
    unfold muFn costFn
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact stdCost_succ_sub hb hk
  unfold P_val
  rw [hlam, hmu]
  have hsub1 : ((d - threshold b : ℕ) : ℚ) = (d : ℚ) - (threshold b : ℚ) := by
    rw [Nat.cast_sub hd]
  have hsub2 : ((d + 1 - threshold b : ℕ) : ℚ) = (d : ℚ) + 1 - (threshold b : ℚ) := by
    have hd1 : threshold b ≤ d + 1 := by omega
    rw [Nat.cast_sub hd1]; push_cast; ring
  rw [hsub1, hsub2]
  have hmul : denomL b k * ((k : ℚ) * (d : ℚ) * (((d : ℚ) - (threshold b : ℚ)) / denomL b k) -
      (b : ℚ) * (2 * (b : ℚ) + (k : ℚ) - (d : ℚ)) * (((d : ℚ) + 1 - (threshold b : ℚ)) / denomL b k)) =
      (k : ℚ) * (d : ℚ) * ((d : ℚ) - (threshold b : ℚ)) -
      (b : ℚ) * (2 * (b : ℚ) + (k : ℚ) - (d : ℚ)) * ((d : ℚ) + 1 - (threshold b : ℚ)) := by
    field_simp [hL_ne]
  rw [hmul]
  split_ifs with hb2
  · subst hb2
    unfold threshold
    norm_num
    ring
  · unfold threshold
    simp only [hb2, ↓reduceIte]
    push_cast
    ring

/-- Eq. (13) consequence: for standard costs (`k ≥ 2, b ≥ 2`), `P_val false b k k d ≥ d - 2b`,
with strict inequality whenever `2b < d`. -/
theorem P_val_std_ge {b k d : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) :
    (d : ℚ) - 2 * (b : ℚ) ≤ P_val false b k k d := by
  by_cases hd : threshold b ≤ d
  · have hL_pos : 0 < denomL b k := denomL_pos hb hk
    have hid := denomL_mul_P_val_std hb hk hd
    suffices denomL b k * ((d : ℚ) - 2 * (b : ℚ)) ≤ denomL b k * P_val false b k k d by
      exact le_of_mul_le_mul_left this hL_pos
    rw [hid]
    unfold denomL
    split_ifs with hb2
    · subst hb2
      have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      have hsq : 0 ≤ ((d : ℚ) - 4) ^ 2 := sq_nonneg _
      have hterm : 0 ≤ ((k : ℚ) + 2) * ((d : ℚ) - 4) ^ 2 := mul_nonneg (by linarith) hsq
      push_cast
      linarith
    · have hb3 : (3 : ℚ) ≤ (b : ℚ) := by
        have : 3 ≤ b := by omega
        exact_mod_cast this
      have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      have h1 : 0 ≤ (b : ℚ) * (k : ℚ) * ((b : ℚ) - 3) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have h2 : 0 ≤ ((k : ℚ) + (b : ℚ)) * ((d : ℚ) - 2 * (b : ℚ)) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
  · have hlt : d + 1 ≤ threshold b := by omega
    have hlam0 := lamFn_eq_zero_of_le_threshold false hb (k := k) (by omega : d ≤ threshold b)
    have hmu0 := muFn_eq_zero_of_lt_threshold false hb (k := k) hlt
    have hP0 : P_val false b k k d = 0 := by simp [P_val, hlam0, hmu0]
    rw [hP0]
    have hd_lt_2b : d ≤ 2 * b := by unfold threshold at hd; split_ifs at hd <;> omega
    have hq : (d : ℚ) ≤ 2 * (b : ℚ) := by exact_mod_cast hd_lt_2b
    linarith

theorem P_val_std_gt_of_gt {b k d : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (hgt : 2 * b < d) :
    (d : ℚ) - 2 * (b : ℚ) < P_val false b k k d := by
  have hd : threshold b ≤ d := by unfold threshold; split_ifs <;> omega
  have hL_pos : 0 < denomL b k := denomL_pos hb hk
  have hid := denomL_mul_P_val_std hb hk hd
  suffices denomL b k * ((d : ℚ) - 2 * (b : ℚ)) < denomL b k * P_val false b k k d by
    exact lt_of_mul_lt_mul_left this (le_of_lt hL_pos)
  rw [hid]
  unfold denomL
  have hgtq : (2 * (b : ℚ)) < (d : ℚ) := by exact_mod_cast hgt
  split_ifs with hb2
  · subst hb2
    have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hgt4 : (4 : ℚ) < (d : ℚ) := by push_cast at hgtq; linarith
    have hpos : 0 < ((d : ℚ) - 4) ^ 2 := by nlinarith
    have hterm : 0 < ((k : ℚ) + 2) * ((d : ℚ) - 4) ^ 2 := mul_pos (by linarith) hpos
    push_cast
    linarith
  · have hb3 : (3 : ℚ) ≤ (b : ℚ) := by
      have : 3 ≤ b := by omega
      exact_mod_cast this
    have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have h1 : 0 ≤ (b : ℚ) * (k : ℚ) * ((b : ℚ) - 3) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hpos : 0 < ((d : ℚ) - 2 * (b : ℚ)) ^ 2 := by nlinarith
    have h2 : 0 < ((k : ℚ) + (b : ℚ)) * ((d : ℚ) - 2 * (b : ℚ)) ^ 2 := mul_pos (by linarith) hpos
    linarith

/-- Modified `b = 2, k = 3` table (Proposition 11.2 and Lemma 12.1):
for ALL `d : ℕ`, `P_val true 2 3 3 d ≥ d - 4`! -/
theorem P_val_mod_ge (d : ℕ) : (d : ℚ) - 4 ≤ P_val true 2 3 3 d := by
  unfold P_val lamFn muFn costFn
  simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]
  by_cases h5 : d < 5
  · interval_cases d
    · simp [modCost]
    · simp [modCost]
    · simp [modCost]; norm_num
    · rw [modCost_sub_pred 3 (by omega), modCost_succ_sub 3]; norm_num
    · rw [modCost_sub_pred 4 (by omega), modCost_succ_sub 4]; norm_num
  · have hd5 : 5 ≤ d := by omega
    have hd0 : d ≠ 0 := by omega
    have h1 : ¬ d ≤ 3 := by omega
    have h2 : d ≠ 4 := by omega
    have h3 : ¬ d ≤ 2 := by omega
    have h4 : d ≠ 3 := by omega
    simp only [hd0, ↓reduceIte]
    rw [modCost_sub_pred d (by omega), modCost_succ_sub d]
    simp only [h1, h2, h3, h4, ↓reduceIte]
    have hdq : (5 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd5
    push_cast
    linarith

/-- Modified `b = 2, k = 3` deficient bound (`ρ = 2, d ≤ 5`):
`P_val true 2 3 2 d ≥ (d - 4) - 1/5` (table row 2 in Proposition 11.2)! -/
theorem P_val_mod_deficient (d : ℕ) (hd : d ≤ 5) :
    (d : ℚ) - 4 - 1 / 5 ≤ P_val true 2 3 2 d := by
  unfold P_val lamFn muFn costFn
  simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]
  interval_cases d
  · simp [modCost]; norm_num
  · simp [modCost]; norm_num
  · simp [modCost]; norm_num
  · rw [modCost_sub_pred 3 (by omega), modCost_succ_sub 3]; norm_num
  · rw [modCost_sub_pred 4 (by omega), modCost_succ_sub 4]; norm_num
  · rw [modCost_sub_pred 5 (by omega), modCost_succ_sub 5]; norm_num

/-- Standard `b ≥ 3, k = 3` deficient bound (`ρ = 2, d ≤ 2b + 1`):
`P_val false b 3 2 d ≥ (d - 2b) - 4/9` (Proposition 11.2)! -/
theorem P_val_std_k3_deficient {b d : ℕ} (hb : 3 ≤ b) (hd : d ≤ 2 * b + 1) :
    (d : ℚ) - 2 * (b : ℚ) - 4 / 9 ≤ P_val false b 3 2 d := by
  have hb2 : 2 ≤ b := by omega
  have hb_ne2 : b ≠ 2 := by omega
  by_cases hth : threshold b ≤ d
  · have hd_pos : 0 < d := by unfold threshold at hth; simp [hb_ne2] at hth; omega
    have hL_pos : 0 < denomL b 3 := denomL_pos hb2 (by omega)
    have hL_ne : denomL b 3 ≠ 0 := ne_of_gt hL_pos
    suffices denomL b 3 * ((d : ℚ) - 2 * (b : ℚ) - 4 / 9) ≤ denomL b 3 * P_val false b 3 2 d by
      exact le_of_mul_le_mul_left this hL_pos
    have hlam : lamFn false b 3 d = ((d - threshold b : ℕ) : ℚ) / denomL b 3 := by
      unfold lamFn costFn
      simp only [Nat.ne_of_gt hd_pos, ↓reduceIte, Bool.false_and]
      exact stdCost_sub_pred (k := 3) hb2 (by omega) hd_pos
    have hmu : muFn false b 3 d = ((d + 1 - threshold b : ℕ) : ℚ) / denomL b 3 := by
      unfold muFn costFn
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact stdCost_succ_sub (k := 3) hb2 (by omega)
    have hsub1 : ((d - threshold b : ℕ) : ℚ) = (d : ℚ) - (threshold b : ℚ) := Nat.cast_sub hth
    have hsub2 : ((d + 1 - threshold b : ℕ) : ℚ) = (d : ℚ) + 1 - (threshold b : ℚ) := by
      rw [Nat.cast_sub (by omega : threshold b ≤ d + 1)]; push_cast; ring
    have hLHS : denomL b 3 * P_val false b 3 2 d - denomL b 3 * ((d : ℚ) - 2 * (b : ℚ)) =
        (b : ℚ) * ((b : ℚ) - 5) + (2 - 3 * (b : ℚ)) * ((d : ℚ) - 2 * (b : ℚ)) +
          ((b : ℚ) + 2) * ((d : ℚ) - 2 * (b : ℚ)) ^ 2 := by
      unfold P_val
      rw [hlam, hmu, hsub1, hsub2]
      push_cast
      have hmul : denomL b 3 * (2 * (d : ℚ) * (((d : ℚ) - (threshold b : ℚ)) / denomL b 3) -
          (b : ℚ) * (2 * (b : ℚ) + 3 - (d : ℚ)) * (((d : ℚ) + 1 - (threshold b : ℚ)) / denomL b 3)) =
          2 * (d : ℚ) * ((d : ℚ) - (threshold b : ℚ)) -
          (b : ℚ) * (2 * (b : ℚ) + 3 - (d : ℚ)) * ((d : ℚ) + 1 - (threshold b : ℚ)) := by
        field_simp [hL_ne]
      rw [hmul]
      unfold denomL threshold
      simp only [hb_ne2, ↓reduceIte]
      push_cast
      ring
    have hL_ge : (18 : ℚ) ≤ denomL b 3 := by
      unfold denomL
      simp only [hb_ne2, ↓reduceIte]
      have hbq : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
      push_cast
      nlinarith
    have hbq : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
    -- Need `denomL b 3 * P_val - denomL b 3 * (d - 2b) ≥ -(4/9) * denomL b 3`.
    -- Since `denomL b 3 ≥ 18`, `-(4/9) * denomL b 3 ≤ -8`, so showing LHS ≥ -8 suffices!
    have hge_neg8 : (-8 : ℚ) ≤ denomL b 3 * P_val false b 3 2 d - denomL b 3 * ((d : ℚ) - 2 * (b : ℚ)) := by
      rw [hLHS]
      by_cases hdu : d ≤ 2 * b
      · have hu_le : (d : ℚ) - 2 * (b : ℚ) ≤ 0 := by
          have : (d : ℚ) ≤ 2 * (b : ℚ) := by exact_mod_cast hdu
          linarith
        have h1 : (0 : ℚ) ≤ (2 - 3 * (b : ℚ)) * ((d : ℚ) - 2 * (b : ℚ)) := by nlinarith
        have h2 : (0 : ℚ) ≤ ((b : ℚ) + 2) * ((d : ℚ) - 2 * (b : ℚ)) ^ 2 := by positivity
        -- `b * (b - 5) ≥ -6` for all integers `b ≥ 3` (actually `b^2 - 5b = (b - 5/2)^2 - 25/4 ≥ -6.25 > -8`)!
        nlinarith [sq_nonneg ((b : ℚ) - 5 / 2)]
      · have hd_eq : d = 2 * b + 1 := by omega
        subst hd_eq
        push_cast
        have hsimp : (b : ℚ) * ((b : ℚ) - 5) + (2 - 3 * (b : ℚ)) * (2 * (b : ℚ) + 1 - 2 * (b : ℚ)) +
            ((b : ℚ) + 2) * (2 * (b : ℚ) + 1 - 2 * (b : ℚ)) ^ 2 = (b : ℚ) ^ 2 - 7 * (b : ℚ) + 4 := by ring
        rw [hsimp]
        -- For integers `b ≥ 3`: `(b - 7/2)^2 - 33/4`: at `b = 3` it is `-8`, at `b = 4` it is `-8`, at `b ≥ 5` it is `≥ -6`!
        have hb_cases : b = 3 ∨ b = 4 ∨ 5 ≤ b := by omega
        rcases hb_cases with rfl | rfl | hb5
        · norm_num
        · norm_num
        · have hb5q : (5 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb5
          nlinarith
    linarith
  · have hlt : d + 1 ≤ threshold b := by omega
    have hlam0 := lamFn_eq_zero_of_le_threshold false hb2 (k := 3) (by omega : d ≤ threshold b)
    have hmu0 := muFn_eq_zero_of_lt_threshold false hb2 (k := 3) hlt
    have hP0 : P_val false b 3 2 d = 0 := by simp [P_val, hlam0, hmu0]
    rw [hP0]
    have hd_lt_2b : d ≤ 2 * b := by unfold threshold at hth; simp [hb_ne2] at hth; omega
    have hq : (d : ℚ) ≤ 2 * (b : ℚ) := by exact_mod_cast hd_lt_2b
    linarith

/-- Standard `k = 2` deficient bound (`ρ = 1, d ≤ 2b + 1`, Proposition 12.3 `paired`):
STRICT inequality `(d - 2b) - 1 < P_val false b 2 1 d` for all `b ≥ 2`! -/
theorem P_val_std_k2_deficient_gt {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 2 * b + 1) :
    (d : ℚ) - 2 * (b : ℚ) - 1 < P_val false b 2 1 d := by
  by_cases hth : threshold b ≤ d
  · have hd_pos : 0 < d := by unfold threshold at hth; split_ifs at hth <;> omega
    have hL_pos : 0 < denomL b 2 := denomL_pos hb (by omega)
    have hL_ne : denomL b 2 ≠ 0 := ne_of_gt hL_pos
    suffices denomL b 2 * ((d : ℚ) - 2 * (b : ℚ) - 1) < denomL b 2 * P_val false b 2 1 d by
      exact lt_of_mul_lt_mul_left this (le_of_lt hL_pos)
    have hlam : lamFn false b 2 d = ((d - threshold b : ℕ) : ℚ) / denomL b 2 := by
      unfold lamFn costFn
      simp only [Nat.ne_of_gt hd_pos, ↓reduceIte, Bool.false_and]
      exact stdCost_sub_pred (k := 2) hb (by omega) hd_pos
    have hmu : muFn false b 2 d = ((d + 1 - threshold b : ℕ) : ℚ) / denomL b 2 := by
      unfold muFn costFn
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact stdCost_succ_sub (k := 2) hb (by omega)
    have hsub1 : ((d - threshold b : ℕ) : ℚ) = (d : ℚ) - (threshold b : ℚ) := Nat.cast_sub hth
    have hsub2 : ((d + 1 - threshold b : ℕ) : ℚ) = (d : ℚ) + 1 - (threshold b : ℚ) := by
      rw [Nat.cast_sub (by omega : threshold b ≤ d + 1)]; push_cast; ring
    have hmul : denomL b 2 * P_val false b 2 1 d =
        (d : ℚ) * ((d : ℚ) - (threshold b : ℚ)) -
        (b : ℚ) * (2 * (b : ℚ) + 2 - (d : ℚ)) * ((d : ℚ) + 1 - (threshold b : ℚ)) := by
      unfold P_val
      rw [hlam, hmu, hsub1, hsub2]
      field_simp [hL_ne]
      ring
    rw [hmul]
    by_cases hb2 : b = 2
    · subst hb2
      unfold denomL threshold
      simp only [↓reduceIte]
      have hd_cases : d = 3 ∨ d = 4 ∨ d = 5 := by unfold threshold at hth; simp at hth; omega
      rcases hd_cases with rfl | rfl | rfl <;> norm_num
    · have hb3 : 3 ≤ b := by omega
      have hb3q : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb3
      unfold denomL threshold
      simp only [hb2, ↓reduceIte]
      push_cast
      have hid : (d : ℚ) * ((d : ℚ) - ((b : ℚ) + 2)) -
          (b : ℚ) * (2 * (b : ℚ) + 2 - (d : ℚ)) * ((d : ℚ) + 1 - ((b : ℚ) + 2)) -
          ((b : ℚ) - 1) * (2 * 2 + (b : ℚ)) * ((d : ℚ) - 2 * (b : ℚ)) =
          -2 * (b : ℚ) + (2 - 3 * (b : ℚ)) * ((d : ℚ) - 2 * (b : ℚ)) +
            ((b : ℚ) + 1) * ((d : ℚ) - 2 * (b : ℚ)) ^ 2 := by ring
      have hgt_negL : -(((b : ℚ) - 1) * (2 * 2 + (b : ℚ))) <
          -2 * (b : ℚ) + (2 - 3 * (b : ℚ)) * ((d : ℚ) - 2 * (b : ℚ)) +
            ((b : ℚ) + 1) * ((d : ℚ) - 2 * (b : ℚ)) ^ 2 := by
        by_cases hdu : d ≤ 2 * b
        · have hu_le : (d : ℚ) - 2 * (b : ℚ) ≤ 0 := by
            have : (d : ℚ) ≤ 2 * (b : ℚ) := by exact_mod_cast hdu
            linarith
          have h1 : 0 ≤ (2 - 3 * (b : ℚ)) * ((d : ℚ) - 2 * (b : ℚ)) := by nlinarith
          have h2 : 0 ≤ ((b : ℚ) + 1) * ((d : ℚ) - 2 * (b : ℚ)) ^ 2 := by positivity
          nlinarith
        · have hd_eq : d = 2 * b + 1 := by omega
          subst hd_eq
          push_cast
          nlinarith
      linarith
  · have hlt : d + 1 ≤ threshold b := by omega
    have hlam0 := lamFn_eq_zero_of_le_threshold false hb (k := 2) (by omega : d ≤ threshold b)
    have hmu0 := muFn_eq_zero_of_lt_threshold false hb (k := 2) hlt
    have hP0 : P_val false b 2 1 d = 0 := by simp [P_val, hlam0, hmu0]
    rw [hP0]
    have hd_lt_2b : d ≤ 2 * b := by unfold threshold at hth; split_ifs at hth <;> omega
    have hq : (d : ℚ) ≤ 2 * (b : ℚ) := by exact_mod_cast hd_lt_2b
    linarith

/-- For any `b ≥ 2`, `k ≥ 2`, and `d ≤ 2 * b`, omitting a single root costs strictly less than `1/2`:
`(k : ℚ) * lamFn false b k d < 1 / 2`. -/
theorem k_mul_lamFn_lt_half {b k d : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (hd : d ≤ 2 * b) :
    (k : ℚ) * lamFn false b k d < 1 / 2 := by
  by_cases hth : threshold b < d
  · have hd_pos : 0 < d := by omega
    have hL_pos : 0 < denomL b k := denomL_pos hb hk
    have hL_ne : denomL b k ≠ 0 := ne_of_gt hL_pos
    have hlam : lamFn false b k d = ((d - threshold b : ℕ) : ℚ) / denomL b k := by
      unfold lamFn costFn
      simp only [Nat.ne_of_gt hd_pos, ↓reduceIte, Bool.false_and]
      exact stdCost_sub_pred hb hk hd_pos
    rw [hlam]
    suffices 2 * ((k : ℚ) * ((d - threshold b : ℕ) : ℚ)) < denomL b k by
      rw [mul_div_assoc', div_lt_div_iff₀ hL_pos (by norm_num : (0 : ℚ) < 2)]
      linarith
    by_cases hb2 : b = 2
    · subst hb2
      have hth_eq : threshold 2 = 3 := by unfold threshold; simp
      have hd_eq : d = 4 := by omega
      subst hd_eq
      rw [hth_eq]; unfold denomL; simp only [↓reduceIte]; push_cast; linarith
    · have hb3 : 3 ≤ b := by omega
      have hth_eq : threshold b = b + 2 := by unfold threshold; simp [hb2]
      have hdiff_le : d - threshold b ≤ b - 2 := by omega
      have hdiff_q : ((d - threshold b : ℕ) : ℚ) ≤ (b : ℚ) - 2 := by
        have h1 : ((d - threshold b : ℕ) : ℚ) ≤ ((b - 2 : ℕ) : ℚ) := by exact_mod_cast hdiff_le
        rw [Nat.cast_sub (by omega : 2 ≤ b)] at h1; push_cast at h1; exact h1
      have hbq : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb3
      have hkq : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      unfold denomL; simp only [hb2, ↓reduceIte]
      nlinarith
  · have hlam0 : lamFn false b k d = 0 := lamFn_eq_zero_of_le_threshold false hb (by omega)
    rw [hlam0, mul_zero]; norm_num

end KKOre.Poly
