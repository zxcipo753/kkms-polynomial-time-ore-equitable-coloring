module

public import KKMS.LeafRouting

@[expose] public section

/-! The counting arguments of Section 9. Multiplying all payments by two
keeps half-units exact. The signed differences for the convex potential
are integers since some of the initial degrees can be less than 2b. -/

namespace KKMS.FixedCounting

open Finset SimpleGraph

variable {n : ℕ}

/-- A queue with positive deficiency cannot exhaust if every center has
the capacity supplied by the unique nonleaf target. -/
theorem queue_impossible {h u c δ : ℕ} (hh : 1 ≤ h) (hd : 0 < δ)
    (hu : c + δ ≤ u) (he : 2 * (h + 1) * u ≤ (h + 3) * c) : False := by
  have hl : h + 3 ≤ 2 * (h + 1) := by omega
  have hc := he.trans (Nat.mul_le_mul_right c hl)
  exact (Nat.not_lt.mpr hc) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

/-- All payers meet C. A solo pays both half-units at its unique neighbor,
and every other payer has at least two incidences available. -/
lemma payments (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P C : Finset (Fin n))
    (h : ∀ y ∈ P, 1 ≤ degIn G C y) :
    2 * P.card ≤ crossEdges G C P + crossEdges G C (P.filter (fun y => degIn G C y = 1)) := by
  rw [crossEdges_comm G C P, crossEdges_comm G C (P.filter _)]
  unfold crossEdges
  rw [sum_filter, ← sum_add_distrib]
  calc 2 * P.card = ∑ _y ∈ P, (2 : ℕ) := by simp [Nat.mul_comm]
       _ ≤ _ := by
         apply sum_le_sum
         intro y hy
         have := h y hy
         split <;> omega

/-- Exhaustion on the remaining centers. U and M are the unmarked and
marked centers, and d is the original payer degree of each marked center. -/
theorem certificate (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P C U M : Finset (Fin n)) (d : Fin n → ℕ) (b : ℕ) (hb : 1 ≤ b)
    (hC : C = U ∪ M) (hd : Disjoint U M)
    (hp : ∀ y ∈ P, 1 ≤ degIn G C y)
    (hu : ∀ x ∈ U, degIn G P x ≤ b + 1)
    (hs : ∀ x ∈ U, degIn G (P.filter (fun y => degIn G C y = 1)) x ≤ b - 1)
    (hm : ∀ x ∈ M, degIn G P x ≤ d x ∧ degIn G (P.filter (fun y => degIn G C y = 1)) x = 0) :
    2 * P.card ≤ 2 * b * U.card + ∑ x ∈ M, d x := by
  let T := P.filter (fun y => degIn G C y = 1)
  have hU : crossEdges G U P + crossEdges G U T ≤ 2 * b * U.card := by
    unfold crossEdges
    rw [← sum_add_distrib]
    calc _ ≤ ∑ _x ∈ U, 2 * b := by
            apply sum_le_sum
            intro x hx
            have h1 := hu x hx
            have h2 : degIn G T x ≤ b - 1 := hs x hx
            omega
         _ = _ := by simp [Nat.mul_comm]
  have hM : crossEdges G M P + crossEdges G M T ≤ ∑ x ∈ M, d x := by
    unfold crossEdges
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have h0 : degIn G T x = 0 := (hm x hx).2
    rw [h0, add_zero]
    exact (hm x hx).1
  have hpay : 2 * P.card ≤ crossEdges G C P + crossEdges G C T := payments G P C hp
  rw [hC, crossEdges_union_left G hd, crossEdges_union_left G hd] at hpay
  omega

/-- Each deletion contributes exactly b payers and one unmarked center.
At a full class the deletion count cancels. -/
theorem pressure {b s m p u : ℕ} (M : Finset (Fin n)) (d : Fin n → ℕ)
    (hp : p + b * m = b * s + 1) (hc : u + M.card + m = s)
    (hcert : 2 * p ≤ 2 * b * u + ∑ x ∈ M, d x) :
    2 * b * M.card + 2 ≤ ∑ x ∈ M, d x := by
  subst s
  simp only [Nat.mul_add] at hp
  rw [Nat.mul_assoc] at hcert ⊢
  omega

def potential (X : Finset (Fin n)) (d : Fin n → ℕ) (b : ℕ) : ℕ :=
  ∑ x ∈ X, (d x - b - 1) * (d x - b - 2) / 2

lemma potential_bound (X : Finset (Fin n)) (d : Fin n → ℕ) (b : ℕ)
    (hd : ∀ x ∈ X, d x ≤ n) : potential X d b ≤ n ^ 3 := by
  have hc : X.card ≤ n := by simpa using card_le_univ X
  calc potential X d b ≤ ∑ _x ∈ X, n * n := by
         apply sum_le_sum
         intro x hx
         have h := hd x hx
         exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul (by omega) (by omega))
       _ = X.card * (n * n) := by simp
       _ ≤ n * (n * n) := Nat.mul_le_mul_right _ hc
       _ = _ := by ring

lemma weight_identity (b k u : ℤ) :
    k * (2 * b + u) * (2 * b + u - b - 2) -
      b * (2 * b + k - (2 * b + u)) * (2 * b + u - b - 1) =
      b * k * (b - 3) + (2 * k + b) * (b - 1) * u + (k + b) * u ^ 2 := by
  ring

/-- The strict contradiction in the summation of the descent trials.
The premise is the excess supplied by the pressure inequality. -/
theorem strict_descent (F : Finset (Fin n)) (d : Fin n → ℤ) (b k : ℤ)
    (hb : 3 ≤ b) (hk : 2 ≤ k) (h : 2 ≤ ∑ x ∈ F, (d x - 2 * b)) :
    (∑ x ∈ F, b * (2 * b + k - d x) * (d x - b - 1)) <
    ∑ x ∈ F, k * d x * (d x - b - 2) := by
  let a := (2 * k + b) * (b - 1)
  have ha : 0 < a := mul_pos (by omega) (by omega)
  rw [← sub_pos, ← sum_sub_distrib]
  calc 0 < a * (∑ x ∈ F, (d x - 2 * b)) := mul_pos ha (by omega)
       _ ≤ _ := by
         rw [mul_sum]
         apply sum_le_sum
         intro x _
         have hu := weight_identity b k (d x - 2 * b)
         rw [show 2 * b + (d x - 2 * b) = d x by ring] at hu
         rw [hu]
         have h0 : 0 ≤ b * k * (b - 3) :=
           mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
         have h1 : 0 ≤ (k + b) * (d x - 2 * b) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
         unfold a
         omega

/-- A bounded, strictly increasing index for replay adoptions. -/
def replayIndex (N m y : ℕ) := m * (N + 1) + (N - y)

theorem replay_progress {N m m' y y' : ℕ} (hm : m' ≤ N) (hy : y ≤ N)
    (h : m < m' ∨ (m = m' ∧ y' < y)) :
    replayIndex N m y < replayIndex N m' y' ∧ replayIndex N m' y' < (N + 1) ^ 2 := by
  unfold replayIndex
  constructor
  · rcases h with h | ⟨rfl, h⟩
    · have := Nat.mul_le_mul_right (N + 1) (show m + 1 ≤ m' from h)
      rw [Nat.succ_mul] at this
      omega
    · omega
  · have := Nat.mul_le_mul_right (N + 1) hm
    rw [pow_two, Nat.succ_mul (N : ℕ) (N + 1)]
    omega

/-- A half-unit can be transferred from a path neighbor to each deficient
end. The first inequality accounts for received and outgoing half-units
at each vertex. Transfers cancel after summing over the same vertex set. -/
theorem payment_sum (T : Finset (Fin n)) (k credit : Fin n → ℕ)
    (transfer : Fin n → Fin n → ℕ)
    (h : ∀ t ∈ T, 2 * k t + (∑ u ∈ T, transfer t u) ≤
      credit t + ∑ u ∈ T, transfer u t) :
    2 * (∑ t ∈ T, k t) ≤ ∑ t ∈ T, credit t := by
  have hsum := sum_le_sum h
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  have he : (∑ t ∈ T, ∑ u ∈ T, transfer t u) =
      ∑ t ∈ T, ∑ u ∈ T, transfer u t := sum_comm
  omega

theorem two_helpers (T : Finset (Fin n)) (k credit : Fin n → ℕ)
    (transfer : Fin n → Fin n → ℕ) (q z y bad : ℕ) (hy : y = q + z + 1)
    (hagg : 4 * y + (∑ t ∈ T, credit t) + 4 ≤ 4 * q + 2 * bad)
    (hdem : bad + 2 ≤ 2 * z + ∑ t ∈ T, k t)
    (hpay : ∀ t ∈ T, 2 * k t + (∑ u ∈ T, transfer t u) ≤
      credit t + ∑ u ∈ T, transfer u t) : False := by
  have := payment_sum T k credit transfer hpay
  omega

theorem many_helpers {q h z y t bad isolated credits : ℕ} (hh : 3 ≤ h)
    (hy : y = q + z + 1) (ht : t + z = q) (hb : bad ≤ isolated)
    (hc : t + isolated ≤ y + credits) (hagg : h * y + credits + 2 ≤ h * q + bad) :
    False := by
  have hz := Nat.mul_le_mul_right z hh
  rw [hy, Nat.mul_add, Nat.mul_add, Nat.mul_one] at hagg
  omega

end KKMS.FixedCounting
