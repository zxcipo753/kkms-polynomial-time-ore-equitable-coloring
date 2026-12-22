module

public import KKMS.ImbalanceRegular

@[expose] public section

/-! Section 7. A switch may be discarded if neither endpoint contributes to
the final test. When it is kept, the entire neighborhoods of its endpoints
are needed to certify both arrows at the time of the switch. -/

namespace KKMS.SwitchRadius

open SimpleGraph Finset Imbalance ImbalanceRegular

variable {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (v : Fin n)

def ball : ℕ → Finset (Fin n)
  | 0 => {v}
  | a + 1 => closedNbrsIn G V (ball a)

lemma inside (hv : v ∈ V) (a : ℕ) : ball G V v a ⊆ V := by
  cases a with
  | zero => exact singleton_subset_iff.mpr hv
  | succ a => exact filter_subset _ _

lemma grow (hv : v ∈ V) (a : ℕ) : ball G V v a ⊆ ball G V v (a + 1) :=
  fun _ h => mem_filter.mpr ⟨inside G V v hv a h, Or.inl h⟩

lemma step {x y : Fin n} {a : ℕ} (hx : x ∈ ball G V v a)
    (hy : y ∈ V) (he : G.Adj x y) : y ∈ ball G V v (a + 1) :=
  mem_filter.mpr ⟨hy, Or.inr ⟨x, hx, he⟩⟩

lemma card_ball (hv : v ∈ V) (hd : ∀ x ∈ V, degIn G V x ≤ 5) (a : ℕ) :
    (ball G V v a).card ≤ 6 ^ a := by
  induction a with
  | zero => simp [ball]
  | succ a ih =>
    rw [ball, pow_succ]
    refine (card_closedNbrsIn_le_sum G (inside G V v hv a)).trans ?_
    calc ∑ x ∈ ball G V v a, (degIn G V x + 1)
        ≤ ∑ _x ∈ ball G V v a, (6 : ℕ) :=
          sum_le_sum (fun x hx => Nat.succ_le_succ (hd x (inside G V v hv a hx)))
      _ = (ball G V v a).card * 6 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ih

lemma arrow {x y : Fin n} {a : ℕ} {f g : Fin n → Fin r}
    (hx : x ∈ ball G V v a)
    (h : ∀ z ∈ ball G V v (a + 1), g z = f z)
    (hp : PointsTo G V f x y) : PointsTo G V g x y := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
  intro w hw he
  have hw' := (mem_nbrsIn G).mp hw
  rw [h w (step G V v hx hw'.1 hw'.2), h y (step G V v hx hp.2.1 hp.2.2.1)] at he
  exact hp.2.2.2 w hw he

/-- The endpoints must be in W. Mutuality is always checked against V. -/
inductive Trace (W : Finset (Fin n)) (f : Fin n → Fin r) :
    ℕ → (Fin n → Fin r) → Prop
  | start : Trace W f 0 f
  | next {d : ℕ} {g : Fin n → Fin r} {x y : Fin n} :
      Trace W f d g → x ∈ W → y ∈ W → IsMutualPair G V g x y →
      Trace W f (d + 1) (swapColors g x y)

variable {V v}

set_option maxHeartbeats 600000 in
theorem replay (hv : v ∈ V) {f g : Fin n → Fin r} {d : ℕ}
    (t : Trace G V V f d g) (a : ℕ) (W : Finset (Fin n))
    (hw : ∀ b, b + 1 ≤ a + 2 * d → ball G V v b ⊆ W) :
    ∃ e ≤ d, ∃ g', Trace G V W f e g' ∧ ∀ z ∈ ball G V v a, g' z = g z := by
  induction t generalizing a with
  | start => exact ⟨0, le_rfl, f, .start, fun _ _ => rfl⟩
  | @next d g x y _ hx hy hp ih =>
    obtain ⟨e, he, g', ht, hag⟩ := ih (a + 2) (fun b hb => hw b (by omega))
    have hm := grow G V v hv a
    have hn := grow G V v hv (a + 1)
    have hs : ∀ z ∈ ball G V v a, g' z = g z := fun z hz => hag z (hn (hm hz))
    by_cases h : x ∈ ball G V v a ∨ y ∈ ball G V v a
    · have hxy : x ∈ ball G V v (a + 1) ∧ y ∈ ball G V v (a + 1) := by
        rcases h with h | h
        · exact ⟨hm h, step G V v h hy hp.1.2.2.1⟩
        · exact ⟨step G V v h hx hp.2.2.2.1, hm h⟩
      have hp' : IsMutualPair G V g' x y :=
        ⟨arrow G V v hxy.1 hag hp.1, arrow G V v hxy.2 hag hp.2⟩
      have hsub := hw (a + 1) (by omega)
      refine ⟨e + 1, by omega, swapColors g' x y,
        .next ht (hsub hxy.1) (hsub hxy.2) hp', ?_⟩
      intro z hz
      unfold swapColors
      rw [hag x (hn hxy.1), hag y (hn hxy.2)]
      by_cases hzy : z = y
      · subst z
        rw [Function.update_self, Function.update_self]
      rw [Function.update_of_ne hzy, Function.update_of_ne hzy]
      by_cases hzx : z = x
      · subst z
        rw [Function.update_self, Function.update_self]
      rw [Function.update_of_ne hzx, Function.update_of_ne hzx, hs z hz]
    · refine ⟨e, by omega, g', ht, ?_⟩
      intro z hz
      have hzx : z ≠ x := fun eq => h (Or.inl (eq ▸ hz))
      have hzy : z ≠ y := fun eq => h (Or.inr (eq ▸ hz))
      rw [swapColors, Function.update_of_ne hzy, Function.update_of_ne hzx, hs z hz]

/-- The two possible terminal tests in Lemma 7.1. -/
def MoveAt (V : Finset (Fin n)) (v : Fin n) (f : Fin n → Fin r) : Prop :=
  (∃ i, i ≠ f v ∧ ∀ y ∈ nbrsIn G V v, f y ≠ i) ∨
  ∃ x y, PointsTo G V f x v ∧ PointsTo G V f y v ∧ x ≠ y ∧ ¬ G.Adj x y ∧
    ∃ i, (i = f x ∨ i = f y) ∧ ∀ w ∈ nbrsIn G V v, f w = i → w = x ∨ w = y

lemma move_transfer (hv : v ∈ V) {f g : Fin n → Fin r}
    (h : ∀ z ∈ ball G V v 2, g z = f z) (hm : MoveAt G V v f) :
    MoveAt G V v g := by
  have h0 : v ∈ ball G V v 0 := mem_singleton_self _
  have h1 : ∀ y ∈ nbrsIn G V v, y ∈ ball G V v 1 := fun y hy =>
    step G V v h0 ((mem_nbrsIn G).mp hy).1 ((mem_nbrsIn G).mp hy).2
  have hag : ∀ y ∈ ball G V v 1, g y = f y := fun y hy => h y (grow G V v hv 1 hy)
  rcases hm with ⟨i, hi, hh⟩ | ⟨x, y, hx, hy, hne, he, i, hi, hh⟩
  · exact Or.inl ⟨i, by rw [hag v (grow G V v hv 0 h0)]; exact hi,
      fun y hy => by rw [hag y (h1 y hy)]; exact hh y hy⟩
  · have hx' := step G V v h0 hx.1 hx.2.2.1.symm
    have hy' := step G V v h0 hy.1 hy.2.2.1.symm
    exact Or.inr ⟨x, y, arrow G V v hx' h hx, arrow G V v hy' h hy, hne, he, i,
      by rw [hag x hx', hag y hy']; exact hi,
      fun w hw => by rw [hag w (h1 w hw)]; exact hh w hw⟩

theorem radius (hv : v ∈ V) {f g : Fin n → Fin r} {d : ℕ}
    (t : Trace G V V f d g) (hm : MoveAt G V v g) :
    ∃ e ≤ d, ∃ g', Trace G V (ball G V v (2 * d + 1)) f e g' ∧ MoveAt G V v g' := by
  have hmono : Monotone (ball G V v) := monotone_nat_of_le_succ (grow G V v hv)
  obtain ⟨e, he, g', ht, hag⟩ := replay G hv t 2 (ball G V v (2 * d + 1))
    (fun b hb => hmono (by omega : b ≤ 2 * d + 1))
  exact ⟨e, he, g', ht, move_transfer G hv hag hm⟩

/-- Size of the ordered-pair search tree, counting the empty sequence.
This allows failed pairs as well as all shorter prefixes. -/
def nodes (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => 1 + m ^ 2 * nodes m d

lemma nodes_bound (m d : ℕ) : nodes m d ≤ (1 + m ^ 2) ^ d := by
  induction d with
  | zero => simp [nodes]
  | succ d ih =>
    rw [nodes, pow_succ (1 + m ^ 2) d, mul_comm ((1 + m ^ 2) ^ d), add_mul, one_mul]
    exact Nat.add_le_add (Nat.one_le_pow d (1 + m ^ 2) (by omega)) (Nat.mul_le_mul_left _ ih)

theorem search_size (hd : ∀ x ∈ V, degIn G V x ≤ 5) {d : ℕ} (hd' : d ≤ 3) :
    (∑ x ∈ V, nodes (ball G V x (2 * d + 1)).card d) ≤
      V.card * (1 + (6 ^ 7) ^ 2) ^ 3 := by
  calc _ ≤ ∑ _x ∈ V, (1 + (6 ^ 7) ^ 2 : ℕ) ^ 3 := by
          apply sum_le_sum
          intro x hx
          have hb := (card_ball G V x hx hd (2 * d + 1)).trans
            (Nat.pow_le_pow_right (by decide : 1 ≤ 6) (by omega : 2 * d + 1 ≤ 7))
          exact (nodes_bound _ _).trans ((Nat.pow_le_pow_left
            (Nat.add_le_add_left (Nat.pow_le_pow_left hb 2) 1) d).trans
              (Nat.pow_le_pow_right (by decide) hd'))
       _ = _ := by simp

end KKMS.SwitchRadius
