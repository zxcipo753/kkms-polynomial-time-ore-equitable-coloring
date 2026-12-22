module

public import KKMS.SwitchRadius

@[expose] public section

/-! Executable search for Lemma 7.4. Each test ranges over one row and
its neighbors. Only a successful center requires constructing a final
coloring. The previous whole-graph search is used in the proof of the
failure criterion, never as a subroutine of the new search. -/

namespace KKMS.SwitchRadius

open Finset SimpleGraph Imbalance ImbalanceRegular

variable {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n))

def test (v : Fin n) (f : Fin n → Fin r) : Bool :=
  decide ((∃ i, i ≠ f v ∧ ∀ y ∈ nbrsIn G V v, f y ≠ i) ∨
    ∃ x ∈ inNbrsDf G V f v, ∃ y ∈ inNbrsDf G V f v,
      x ≠ y ∧ ¬ G.Adj x y ∧
      ∃ i, (i = f x ∨ i = f y) ∧ ∀ w ∈ nbrsIn G V v, f w = i → w = x ∨ w = y)

lemma points_mem {v x : Fin n} {f : Fin n → Fin r} (h : PointsTo G V f x v) :
    x ∈ inNbrsDf G V f v :=
  mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨h.1, h.2.2.1.symm⟩, h⟩

lemma test_spec (v : Fin n) (f : Fin n → Fin r) :
    test G V v f = true ↔ MoveAt G V v f := by
  rw [test, decide_eq_true_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨x, y, (mem_filter.mp hx).2, (mem_filter.mp hy).2, h⟩
  · rintro ⟨x, y, hx, hy, h⟩
    exact ⟨x, points_mem G V hx, y, points_mem G V hy, h⟩

lemma no_move {v : Fin n} {f : Fin n → Fin r} (hv : v ∈ V) (hr : 3 ≤ r)
    (ho : HasOreOn G V (2 * r)) (he : IsEqualOn G V r f)
    (hn : tryLocalMoves G V r f = none) : ¬ MoveAt G V v f := by
  have h := tryLocalMoves_none_spec G hr ho he.1 hn
  rintro (⟨i, hi, hm⟩ | ⟨x, y, hx, hy, hne, hna, _⟩)
  · obtain ⟨y, hy, hcol⟩ := h.1 v hv i hi
    exact hm y hy hcol
  · exact hna (h.2.2.2 v hv x (points_mem G V hx) y (points_mem G V hy) hne)

lemma move_of_success {f g : Fin n → Fin r} (h : tryLocalMoves G V r f = some g) :
    ∃ v ∈ V, MoveAt G V v f := by
  unfold tryLocalMoves at h
  cases ha : tryLocalMoveA G V r f with
  | some c =>
    unfold tryLocalMoveA at ha
    obtain ⟨x, hx, hs⟩ := List.exists_of_findSome?_eq_some ha
    refine ⟨x, (Finset.mem_sort (· ≤ ·)).mp hx, Or.inl ?_⟩
    cases hi : (List.finRange r).find? (fun i => decide
        (i ≠ f x ∧ ∀ y ∈ nbrsIn G V x, f y ≠ i)) with
    | none => rw [hi] at hs; cases hs
    | some i => exact ⟨i, of_decide_eq_true (List.find?_some (p := fun i => decide (i ≠ f x ∧ ∀ y ∈ nbrsIn G V x, f y ≠ i)) hi)⟩
  | none =>
    rw [ha] at h
    unfold tryLocalMoveB at h
    obtain ⟨v, hv, hv'⟩ := List.exists_of_findSome?_eq_some h
    unfold atCenter at hv'
    obtain ⟨x, hx, hx'⟩ := List.exists_of_findSome?_eq_some hv'
    obtain ⟨y, hy, hy'⟩ := List.exists_of_findSome?_eq_some hx'
    have hxp : PointsTo G V f x v := (mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)).2
    have hyp : PointsTo G V f y v := (mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hy)).2
    dsimp only at hy'
    by_cases hit : x < y ∧ ¬ G.Adj x y
    · refine ⟨v, (Finset.mem_sort (· ≤ ·)).mp hv,
        Or.inr ⟨x, y, hxp, hyp, ne_of_lt hit.1, hit.2, ?_⟩⟩
      by_cases h1 : ∀ w ∈ nbrsIn G V v, f w = f x → w = x ∨ w = y
      · exact ⟨f x, Or.inl rfl, h1⟩
      by_cases h2 : ∀ w ∈ nbrsIn G V v, f w = f y → w = x ∨ w = y
      · exact ⟨f y, Or.inr rfl, h2⟩
      simp [hit, h1, h2] at hy'
    · rw [ite_eq_right hit] at hy'
      cases hy'

def seek (v : Fin n) (W : Finset (Fin n)) :
    ℕ → (Fin n → Fin r) → Option (Fin n → Fin r)
  | 0, f => if test G V v f then tryLocalMoves G V r f else none
  | d + 1, f =>
    if test G V v f then tryLocalMoves G V r f else
      (W.sort (· ≤ ·)).findSome? fun x =>
        (W.sort (· ≤ ·)).findSome? fun y =>
          if IsMutualPair G V f x y then seek v W d (swapColors f x y)
          else none

def search (d : ℕ) (f : Fin n → Fin r) : Option (Fin n → Fin r) :=
  (V.sort (· ≤ ·)).findSome? fun v => seek G V v (ball G V v (2 * d + 1)) d f

lemma seek_sound {s : ℕ} (hr : 1 ≤ r) (hc : V.card = r * s)
    (v : Fin n) (W : Finset (Fin n)) (d : ℕ) (f g : Fin n → Fin r)
    (he : IsEqualOn G V r f) (hs : seek G V v W d f = some g) : IsNearOn G V r g := by
  induction d generalizing f with
  | zero =>
    rw [seek] at hs
    split at hs
    · exact tryLocalMoves_sound G hr hc he hs
    · cases hs
  | succ d ih =>
    rw [seek] at hs
    split at hs
    · exact tryLocalMoves_sound G hr hc he hs
    · obtain ⟨x, _, hx⟩ := List.exists_of_findSome?_eq_some hs
      obtain ⟨y, _, hy⟩ := List.exists_of_findSome?_eq_some hx
      by_cases h : IsMutualPair G V f x y
      · rw [ite_eq_left h] at hy
        exact ih _ (swapColors_mutual_equal G he h).1 hy
      rw [ite_eq_right h] at hy
      cases hy

lemma seek_inherits_failure (v : Fin n) (W : Finset (Fin n)) (d : ℕ) (f : Fin n → Fin r)
    (hn : trialSwaps G V r d f = none) : seek G V v W d f = none := by
  induction d generalizing f with
  | zero =>
    have hl := trialSwaps_none_local G hn
    rw [seek]
    split
    · exact hl
    · rfl
  | succ d ih =>
    rw [seek]
    split
    · exact trialSwaps_none_local G hn
    apply List.findSome?_eq_none_iff.mpr
    intro x _
    apply List.findSome?_eq_none_iff.mpr
    intro y _
    by_cases h : IsMutualPair G V f x y
    · rw [ite_eq_left h]
      exact ih _ (trialSwaps_none_step G hn h)
    rw [ite_eq_right h]

lemma trace_failure {v : Fin n} {W : Finset (Fin n)} {f g : Fin n → Fin r} {d : ℕ}
    (hv : v ∈ V) (hr : 3 ≤ r) (ho : HasOreOn G V (2 * r))
    (he : IsEqualOn G V r f) (ht : Trace G V W f d g) (k : ℕ)
    (hn : seek G V v W (k + d) f = none) :
    IsEqualOn G V r g ∧ seek G V v W k g = none := by
  induction ht generalizing k with
  | start => exact ⟨he, hn⟩
  | @next d g x y _ hx hy hp ih =>
    rw [show k + (d + 1) = k + 1 + d by omega] at hn
    obtain ⟨heq, hmiss⟩ := ih (k + 1) hn
    refine ⟨(swapColors_mutual_equal G heq hp).1, ?_⟩
    rw [seek] at hmiss
    by_cases hh : test G V v g = true
    · rw [ite_eq_left hh] at hmiss
      exact (no_move G V hv hr ho heq hmiss ((test_spec G V v g).mp hh)).elim
    rw [ite_eq_right hh] at hmiss
    have hx' := List.findSome?_eq_none_iff.mp hmiss x ((Finset.mem_sort (· ≤ ·)).mpr hx)
    have hy' := List.findSome?_eq_none_iff.mp hx' y ((Finset.mem_sort (· ≤ ·)).mpr hy)
    rw [ite_eq_left hp] at hy'
    exact hy'

lemma trace_of_success {f g c : Fin n → Fin r} {k : ℕ}
    (hpre : Trace G V V f k g) (d : ℕ) (hs : trialSwaps G V r d g = some c) :
    ∃ e ≤ k + d, ∃ g', Trace G V V f e g' ∧ ∃ v ∈ V, MoveAt G V v g' := by
  induction d generalizing k g with
  | zero =>
    rw [trialSwaps] at hs
    exact ⟨k, le_rfl, g, hpre, move_of_success G V hs⟩
  | succ d ih =>
    rw [trialSwaps] at hs
    cases hl : tryLocalMoves G V r g with
    | some c' => exact ⟨k, by omega, g, hpre, move_of_success G V hl⟩
    | none =>
      rw [hl] at hs
      obtain ⟨x, _, hx⟩ := List.exists_of_findSome?_eq_some hs
      obtain ⟨y, _, hy⟩ := List.exists_of_findSome?_eq_some hx
      by_cases hp : x < y ∧ IsMutualPair G V g x y
      · rw [ite_eq_left hp] at hy
        have ht := Trace.next hpre hp.2.1.1 hp.2.2.1 hp.2
        obtain ⟨e, he, hg⟩ := ih ht hy
        exact ⟨e, by omega, hg⟩
      rw [ite_eq_right hp] at hy
      cases hy

set_option maxHeartbeats 700000 in
theorem search_spec {s : ℕ} (hr : 3 ≤ r) (hc : V.card = r * s)
    (ho : HasOreOn G V (2 * r)) (f : Fin n → Fin r) (he : IsEqualOn G V r f) (d : ℕ) :
    (search G V d f = none ↔ trialSwaps G V r d f = none) ∧
    ∀ c, search G V d f = some c → IsNearOn G V r c := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hn
    cases hs : trialSwaps G V r d f with
    | none => rfl
    | some c =>
      obtain ⟨e, he', g, ht, v, hv, hm⟩ := trace_of_success G V .start d hs
      have hmono : Monotone (ball G V v) := monotone_nat_of_le_succ (grow G V v hv)
      let W := ball G V v (2 * d + 1)
      obtain ⟨l, hl, g', ht', ha⟩ := replay G hv ht 2 W
        (fun b hb => hmono (by omega : b ≤ 2 * d + 1))
      have hm' := move_transfer G hv ha hm
      have h0 : seek G V v W d f = none :=
        List.findSome?_eq_none_iff.mp hn v ((Finset.mem_sort (· ≤ ·)).mpr hv)
      have htst := (test_spec G V v g').mpr hm'
      obtain ⟨heq, hfail⟩ := trace_failure G V hv hr ho he ht' (d - l)
        (by rw [Nat.sub_add_cancel (by omega : l ≤ d)]; exact h0)
      have hlc : tryLocalMoves G V r g' = none := by
        cases hk : d - l <;> rw [hk, seek, ite_eq_left htst] at hfail <;> exact hfail
      exact (no_move G V hv hr ho heq hlc hm').elim
  · intro hn
    exact List.findSome?_eq_none_iff.mpr (fun v _ => seek_inherits_failure G V v _ d f hn)
  · intro c hs
    obtain ⟨v, _, hv⟩ := List.exists_of_findSome?_eq_some hs
    exact seek_sound G V (by omega) hc v _ d f c he hv

end KKMS.SwitchRadius
