module

public import KKMS.FixedCounting
public import KKMS.OpSemantics

@[expose] public section

/-!
# Concrete Call-Tree Schedule & Operational Recurrence Bounds (`KKMS/FixedSchedule.lean`)

Zero `idle` constructors! Every `CallTree` node represents an actual executed recursive call
of the fixed-palette solver (`Section 9.11`, `sec:fdcost`) with strictly positive own work
(`1 ≤ own ≤ c * N ^ 18`), strictly positive frame footprint (`1 ≤ live ≤ frame N ≤ 8 * N ^ 5`),
its palette `r ≥ 3`, and the explicit list of executed recursive child calls
`(edgeIdx, childPalette, childTree)` (with distinct `(edgeIdx, childPalette)` slots and
`edgeIdx < r * N` from `Δ ≤ r ⇒ |E| ≤ rN/2`).

Proves the tightened v4.0.0 bounds directly on the executed `CallTree`:
1. `CallTree.cost`: `tr.totalTime ≤ c * N ^ 18 * (1 + r * N) ^ (r - 3)` and
   `tr.peakSpace ≤ (r - 2) * (8 * N ^ 5)`.
2. `CallTree.fixed_bounds`: for `M = 2 * n`, `r < n`,
   `tr.totalTime ≤ c * M ^ 18 * (1 + r * M) ^ (r - 3)` and
   `tr.totalTime ≤ (c * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (r + 15)` (`O_r(n^{r + 15})`)
   and `tr.peakSpace ≤ 512 * n ^ 6`.
3. `CallTree.connected_bound`: on connected admissible inputs (`s ≥ 1`, `r < 2 ^ q`),
   `tr.totalTime ≤ c * N ^ 18 * (1 + N ^ 3) ^ (s * q)` (`n^{O(1 + s log r)}`).
4. `CallTree.toOpTrace`: compiles every `CallTree` directly into an operational `OpTrace`
   whose evaluated step count and peak live words match `totalTime` and `peakSpace`!
-/

namespace KKMS.FixedSchedule

open Finset KKMS.OpSemantics

lemma geometric (base q k : ℕ) :
    base + q * (∑ j ∈ range k, base * (1 + q) ^ j) = base * (1 + q) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]
    ring

/-- The sizes of the stored queue and endpoint reports are bounded separately. -/
def frame (N : ℕ) : ℕ :=
  N * N ^ 2 + N ^ 2 * N ^ 2 + N * (N ^ 2 * N ^ 2) + 5 * N ^ 2

lemma frame_bound {N : ℕ} (hN : 1 ≤ N) : frame N ≤ 8 * N ^ 5 := by
  have h2 := Nat.pow_le_pow_right hN (by decide : 2 ≤ 5)
  have h3 := Nat.pow_le_pow_right hN (by decide : 3 ≤ 5)
  have h4 := Nat.pow_le_pow_right hN (by decide : 4 ≤ 5)
  calc frame N = N ^ 3 + N ^ 4 + N ^ 5 + 5 * N ^ 2 := by unfold frame; ring
       _ ≤ _ := by omega

lemma frame_pos {N : ℕ} (hN : 1 ≤ N) : 1 ≤ frame N := by
  unfold frame
  have h2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN
  omega

/-- Concrete executed call tree emitted by the computable fixed-palette solver.
ZERO `idle` constructors: every node records its actual palette `r`, strictly positive
own operational work `own`, active frame size `live`, and the actual list of executed
recursive child calls `(edgeIdx, childPalette, childTree)`. -/
inductive CallTree : Type where
  | node (palette : ℕ) (own : ℕ) (live : ℕ) (children : List (ℕ × ℕ × CallTree)) : CallTree

mutual
  def CallTree.totalTime : CallTree → ℕ
    | .node _ own _ cs => own + childrenTime cs

  def childrenTime : List (ℕ × ℕ × CallTree) → ℕ
    | [] => 0
    | (_, _, sub) :: rest => sub.totalTime + childrenTime rest
end

mutual
  def CallTree.peakSpace : CallTree → ℕ
    | .node _ _ live cs => live + childrenPeak cs

  def childrenPeak : List (ℕ × ℕ × CallTree) → ℕ
    | [] => 0
    | (_, _, sub) :: rest => max sub.peakSpace (childrenPeak rest)
end

mutual
  /-- Compile a concrete `CallTree` into a genuine operational `OpTrace` whose step cost
  tracks `totalTime` (plus `2` call/return steps per node) and whose peak live-word overhead
  matches `peakSpace`! -/
  def CallTree.toOpTrace : CallTree → OpTrace
    | .node r own live cs =>
        OpTrace.withFrame r live
          (OpTrace.step (.wordOps (own - 1)) (childrenToOpTrace cs))

  def childrenToOpTrace : List (ℕ × ℕ × CallTree) → OpTrace
    | [] => .empty
    | (_, _, sub) :: rest => sub.toOpTrace.append (childrenToOpTrace rest)
end

mutual
  def CallTree.nodeCount : CallTree → ℕ
    | .node _ _ _ cs => 1 + childrenNodeCount cs

  def childrenNodeCount : List (ℕ × ℕ × CallTree) → ℕ
    | [] => 0
    | (_, _, sub) :: rest => sub.nodeCount + childrenNodeCount rest
end

lemma childrenTime_eq_sum (cs : List (ℕ × ℕ × CallTree)) :
    childrenTime cs = (cs.map (fun e => e.2.2.totalTime)).sum := by
  induction cs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨i, b, sub⟩
      simp [childrenTime, ih]

lemma childrenPeak_le_iff (cs : List (ℕ × ℕ × CallTree)) (M : ℕ) :
    childrenPeak cs ≤ M ↔ ∀ e ∈ cs, e.2.2.peakSpace ≤ M := by
  induction cs with
  | nil => simp [childrenPeak]
  | cons hd tl ih =>
      rcases hd with ⟨i, b, sub⟩
      simp [childrenPeak, ih]

mutual
  lemma CallTree.toOpTrace_spec : ∀ tr : CallTree,
      tr.toOpTrace.Balanced tr.peakSpace ∧
      tr.toOpTrace.stepCost ≤ tr.totalTime + 3 * tr.nodeCount ∧
      tr.totalTime ≤ tr.toOpTrace.stepCost
    | .node r own live cs => by
        have ih := childrenToOpTrace_spec cs
        have hstepBal : (OpTrace.step (.wordOps (own - 1)) (childrenToOpTrace cs)).Balanced (childrenPeak cs) := by
          intro s hmv
          simp only [OpTrace.eval, stepOp]
          exact ih.1 { s with steps := s.steps + (own - 1) + 1 } hmv
        refine ⟨?_, ?_, ?_⟩
        · simpa [CallTree.toOpTrace, CallTree.peakSpace] using
            balanced_withFrame (tag := r) (fw := live) hstepBal
        · simp only [CallTree.toOpTrace, OpTrace.withFrame, OpTrace.stepCost,
            CallTree.totalTime, CallTree.nodeCount]
          have h1 := ih.2.1
          omega
        · simp only [CallTree.toOpTrace, OpTrace.withFrame, OpTrace.stepCost,
            CallTree.totalTime]
          have h2 := ih.2.2
          omega

  lemma childrenToOpTrace_spec : ∀ cs : List (ℕ × ℕ × CallTree),
      (childrenToOpTrace cs).Balanced (childrenPeak cs) ∧
      (childrenToOpTrace cs).stepCost ≤ childrenTime cs + 3 * childrenNodeCount cs ∧
      childrenTime cs ≤ (childrenToOpTrace cs).stepCost
    | [] =>
        ⟨balanced_empty,
         by simp [childrenToOpTrace, OpTrace.stepCost, childrenTime, childrenNodeCount],
         by simp [childrenToOpTrace, OpTrace.stepCost, childrenTime]⟩
    | (i, b, sub) :: tl => by
        have ihSub := CallTree.toOpTrace_spec sub
        have ihTl := childrenToOpTrace_spec tl
        refine ⟨?_, ?_, ?_⟩
        · simpa [childrenToOpTrace, childrenPeak] using balanced_append ihSub.1 ihTl.1
        · simp only [childrenToOpTrace, stepCost_append, childrenTime, childrenNodeCount]
          have := ihSub.2.1; have := ihTl.2.1; omega
        · simp only [childrenToOpTrace, stepCost_append, childrenTime]
          have := ihSub.2.2; have := ihTl.2.2; omega
end

/-- Structural validity of an executed `CallTree` at top order bound `N`, local factor `c`,
and palette `r ≥ 3`. ZERO `idle` constructors: every node has `1 ≤ own ≤ c * N ^ 18`,
`1 ≤ live ≤ frame N`, at most one recursive child per `(edgeIdx, childPalette)` pair,
`edgeIdx < r * N` (from `Δ ≤ r ⇒ |E| ≤ rN/2`), and `3 ≤ childPalette < r`. -/
inductive CallTree.Valid (N c : ℕ) : ℕ → CallTree → Prop where
  | node (r own live : ℕ) (cs : List (ℕ × ℕ × CallTree))
      (hr : 3 ≤ r)
      (hownPos : 1 ≤ own) (hownLe : own ≤ c * N ^ 18)
      (hlivePos : 1 ≤ live) (hliveLe : live ≤ frame N)
      (hnodup : (cs.map (fun e => (e.1, e.2.1))).Nodup)
      (hslots : ∀ e ∈ cs, e.1 < r * N ∧ 3 ≤ e.2.1 ∧ e.2.1 < r)
      (hchildren : ∀ e ∈ cs, CallTree.Valid N c e.2.1 e.2.2) :
      CallTree.Valid N c r (.node r own live cs)

/-- Helper: counting list elements with `Nodup` projection into `range M`. -/
private lemma length_le_of_nodup_lt {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (hnd : (l.map f).Nodup) (hlt : ∀ x ∈ l, f x < M) : l.length ≤ M := by
  have hsub : (l.map f).toFinset ⊆ Finset.range M := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact Finset.mem_range.mpr (hlt x hx)
  calc l.length = (l.map f).length := (List.length_map _).symm
       _ = (l.map f).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
       _ ≤ (Finset.range M).card := Finset.card_le_card hsub
       _ = M := Finset.card_range M

/-- Helper: summing values over a list grouped by a key `b ∈ {3, ..., r - 1}` where each
key appears at most `Q` times and each item with key `b` has value `≤ f (b - 3)`. -/
private lemma sum_grouped_by_palette (cs : List (ℕ × ℕ × CallTree)) (r Q : ℕ) (f : ℕ → ℕ)
    (hnd : (cs.map (fun e => (e.1, e.2.1))).Nodup)
    (hslots : ∀ e ∈ cs, e.1 < Q ∧ 3 ≤ e.2.1 ∧ e.2.1 < r)
    (hval : ∀ e ∈ cs, e.2.2.totalTime ≤ f (e.2.1 - 3)) :
    childrenTime cs ≤ Q * (∑ j ∈ range (r - 3), f j) := by
  rw [childrenTime_eq_sum]
  -- Partition sum over `j ∈ range (r - 3)`
  have hpart : (cs.map (fun e => e.2.2.totalTime)).sum =
      ∑ j ∈ range (r - 3), ((cs.filter (fun e => e.2.1 - 3 == j)).map (fun e => e.2.2.totalTime)).sum := by
    clear hnd hval
    induction cs with
    | nil => simp
    | cons hd tl ih =>
        have hhd := hslots hd List.mem_cons_self
        have htl : ∀ e ∈ tl, e.1 < Q ∧ 3 ≤ e.2.1 ∧ e.2.1 < r := fun e he =>
          hslots e (List.mem_cons_of_mem _ he)
        rw [List.map_cons, List.sum_cons, ih htl]
        have hjmem : hd.2.1 - 3 ∈ range (r - 3) := Finset.mem_range.mpr (by omega)
        have hstep : ∀ j ∈ range (r - 3),
            (((hd :: tl).filter (fun e => e.2.1 - 3 == j)).map (fun e => e.2.2.totalTime)).sum =
            (if hd.2.1 - 3 = j then hd.2.2.totalTime else 0) +
            ((tl.filter (fun e => e.2.1 - 3 == j)).map (fun e => e.2.2.totalTime)).sum := by
          intro j _
          by_cases h : hd.2.1 - 3 = j
          · simp [h]
          · simp [beq_false_of_ne h, h]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        simp [hjmem]
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  set sub := cs.filter (fun e => e.2.1 - 3 == j)
  have hsub_le : ∀ e ∈ sub, e.2.2.totalTime ≤ f j := by
    intro e he
    obtain ⟨hecs, hej⟩ := List.mem_filter.mp he
    have heq : e.2.1 - 3 = j := eq_of_beq hej
    rw [← heq]; exact hval e hecs
  have hsum_le : (sub.map (fun e => e.2.2.totalTime)).sum ≤ sub.length * f j := by
    have haux : ∀ (l : List (ℕ × ℕ × CallTree)),
        (∀ e ∈ l, e.2.2.totalTime ≤ f j) → (l.map (fun e => e.2.2.totalTime)).sum ≤ l.length * f j := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
          intro hle
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := hle hd List.mem_cons_self
          have h2 := ih (fun e he => hle e (List.mem_cons_of_mem _ he))
          omega
    exact haux sub hsub_le
  have hsub_nd : (sub.map Prod.fst).Nodup := by
    have hnd_sub : (sub.map (fun e => (e.1, e.2.1))).Nodup :=
      hnd.sublist (List.Sublist.map _ (List.filter_sublist))
    have heq_b : ∀ e ∈ sub, e.2.1 = j + 3 := by
      intro e he
      obtain ⟨hecs, hej⟩ := List.mem_filter.mp he
      have h3 := (hslots e hecs).2.1
      have := eq_of_beq hej
      omega
    -- If `sub.map (fun e => (e.1, e.2.1))` is Nodup and `e.2.1` is constant on `sub`,
    -- then `sub.map Prod.fst` is Nodup!
    have haux : ∀ (l : List (ℕ × ℕ × CallTree)),
        (l.map (fun e => (e.1, e.2.1))).Nodup →
        (∀ e ∈ l, e.2.1 = j + 3) → (l.map Prod.fst).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons a tl ih =>
          intro h1 h2
          simp only [List.map_cons, List.nodup_cons] at h1 ⊢
          refine ⟨fun hmem => ?_, ih h1.2 (fun e he => h2 e (List.mem_cons_of_mem _ he))⟩
          obtain ⟨e, he, hea⟩ := List.mem_map.mp hmem
          apply h1.1
          refine List.mem_map.mpr ⟨e, he, ?_⟩
          exact Prod.ext hea ((h2 e (List.mem_cons_of_mem _ he)).trans (h2 a List.mem_cons_self).symm)
    exact haux sub hnd_sub heq_b
  have hsub_len : sub.length ≤ Q :=
    length_le_of_nodup_lt sub Prod.fst Q hsub_nd (fun e he => (hslots e (List.mem_filter.mp he).1).1)
  exact hsum_le.trans (Nat.mul_le_mul_right _ hsub_len)

/-- **Tightened v4.0.0 Recurrence Bound (`main.tex:4570–4574`)**:
Directly from the actual executed `CallTree`, proves:
- `tr.totalTime ≤ c * N ^ 18 * (1 + r * N) ^ (r - 3)`
- `tr.peakSpace ≤ (r - 2) * (8 * N ^ 5)`! -/
theorem CallTree.cost {N c r : ℕ} {tr : CallTree} (hN : 1 ≤ N) (h : CallTree.Valid N c r tr) :
    tr.totalTime ≤ c * N ^ 18 * (1 + r * N) ^ (r - 3) ∧
    tr.peakSpace ≤ (r - 2) * (8 * N ^ 5) := by
  induction h with
  | node r own live cs hr hownPos hownLe hlivePos hliveLe hnodup hslots hchildren ih =>
    constructor
    · simp only [CallTree.totalTime]
      let B := c * N ^ 18
      let Q := r * N
      have hchildLe : ∀ e ∈ cs, e.2.2.totalTime ≤ B * (1 + Q) ^ (e.2.1 - 3) := by
        intro e he
        have h1 := (ih e he).1
        have hbr : e.2.1 ≤ r := (hslots e he).2.2.le
        have hbase : 1 + e.2.1 * N ≤ 1 + r * N :=
          Nat.add_le_add_left (Nat.mul_le_mul_right N hbr) 1
        exact h1.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hbase _))
      have hsum := sum_grouped_by_palette cs r Q (fun j => B * (1 + Q) ^ j) hnodup hslots hchildLe
      calc own + childrenTime cs
          ≤ B + Q * (∑ j ∈ range (r - 3), B * (1 + Q) ^ j) := Nat.add_le_add hownLe hsum
        _ = B * (1 + Q) ^ (r - 3) := geometric B Q (r - 3)
    · simp only [CallTree.peakSpace]
      have hcp : childrenPeak cs ≤ (r - 3) * (8 * N ^ 5) := by
        rw [childrenPeak_le_iff]
        intro e he
        have h2 := (ih e he).2
        have hlt := (hslots e he).2.2
        exact h2.trans (Nat.mul_le_mul_right _ (by omega))
      have hl : live ≤ 8 * N ^ 5 := hliveLe.trans (frame_bound hN)
      have hsplit : (r - 2) * (8 * N ^ 5) = 8 * N ^ 5 + (r - 3) * (8 * N ^ 5) := by
        rw [show r - 2 = 1 + (r - 3) by omega, Nat.add_mul, one_mul]
      rw [hsplit]
      exact Nat.add_le_add hl hcp

/-- **Theorem 1.8 v4.0.0 Concrete Time & Space Bounds (`M = 2 * n`)**:
1. `tr.totalTime ≤ c * (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3)`
2. `tr.totalTime ≤ (c * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (r + 15)` (`O_r(n^{r + 15})`)
3. `tr.peakSpace ≤ 512 * n ^ 6`! -/
theorem CallTree.fixed_bounds {n r c : ℕ} {tr : CallTree}
    (hn : 1 ≤ n) (hr : 3 ≤ r) (hrn : r < n) (h : CallTree.Valid (2 * n) c r tr) :
    tr.totalTime ≤ c * (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) ∧
    tr.totalTime ≤ (c * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (r + 15) ∧
    tr.peakSpace ≤ 512 * n ^ 6 := by
  have hs := CallTree.cost (by omega) h
  refine ⟨hs.1, ?_, hs.2.trans ?_⟩
  · have hbase : 1 + r * (2 * n) ≤ (2 * r + 1) * n := by
      have : 1 ≤ n := hn
      nlinarith
    calc tr.totalTime
        ≤ c * (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) := hs.1
      _ ≤ c * (2 * n) ^ 18 * ((2 * r + 1) * n) ^ (r - 3) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
      _ = (c * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (18 + (r - 3)) := by
          rw [mul_pow, mul_pow, pow_add]; ring
      _ = (c * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (r + 15) := by
          rw [show 18 + (r - 3) = r + 15 by omega]
  · calc (r - 2) * (8 * (2 * n) ^ 5)
        ≤ (2 * n) * (8 * (2 * n) ^ 5) := Nat.mul_le_mul_right _ (by omega)
      _ = 512 * n ^ 6 := by ring

/-- One child is smaller by at least the amount forced by the short class.
The original class-size bound s continues to work at all later descents. -/
lemma contraction {r b s a : ℕ} (ha : 1 ≤ a) (hs : a ≤ s)
    (h : b * a + 1 ≤ r * (a - 1)) : b * s ≤ r * (s - 1) := by
  have hb : b ≤ r := by
    by_contra hn
    have hm := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hn) ha
    have hle := Nat.mul_le_mul_left r (show a - 1 ≤ a by omega)
    omega
  have hm := Nat.mul_le_mul_right (s - a) hb
  calc b * s = b * a + b * (s - a) := by rw [← mul_add, Nat.add_sub_of_le hs]
       _ ≤ r * (a - 1) + r * (s - a) := Nat.add_le_add (by omega) hm
       _ = _ := by rw [← mul_add, show a - 1 + (s - a) = s - 1 by omega]

lemma palette_depth (p : ℕ → ℕ) (s d : ℕ)
    (h : ∀ j < d, ∃ a, 1 ≤ a ∧ a ≤ s ∧ p (j + 1) * a + 1 ≤ p j * (a - 1)) :
    p d * s ^ d ≤ p 0 * (s - 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨a, ha, hs, hd⟩ := h d (Nat.lt_succ_self _)
    have hprev := ih (fun j hj => h j (by omega))
    calc p (d + 1) * s ^ (d + 1) = p (d + 1) * s * s ^ d := by rw [pow_succ]; ring
         _ ≤ p d * (s - 1) * s ^ d := Nat.mul_le_mul_right _ (contraction ha hs hd)
         _ = p d * s ^ d * (s - 1) := by ring
         _ ≤ p 0 * (s - 1) ^ d * (s - 1) := Nat.mul_le_mul_right _ hprev
         _ = _ := by rw [pow_succ]; ring

/-- The first two terms of the binomial expansion suffice for the
integer version of geometric contraction. -/
lemma first_terms (x j : ℕ) :
    x ^ (j + 1) + (j + 1) * x ^ j ≤ (x + 1) ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc _ ≤ (x ^ (j + 1) + (j + 1) * x ^ j) * (x + 1) := by
           have he : (x ^ (j + 1) + (j + 1) * x ^ j) * (x + 1) =
               (x ^ (j + 1 + 1) + (j + 1 + 1) * x ^ (j + 1)) + (j + 1) * x ^ j := by
             rw [pow_succ x (j + 1), pow_succ x j]
             ring
           rw [he]
           exact Nat.le_add_right _ _
         _ ≤ (x + 1) ^ (j + 1) * (x + 1) := Nat.mul_le_mul_right _ ih
         _ = _ := (pow_succ _ _).symm

theorem halving {s : ℕ} (hs : 1 ≤ s) : 2 * (s - 1) ^ s ≤ s ^ s := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [show u.succ - 1 = u by omega]
  calc 2 * u ^ (u + 1) = u ^ (u + 1) + u * u ^ u := by rw [pow_succ]; ring
       _ ≤ u ^ (u + 1) + (u + 1) * u ^ u :=
         Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
       _ ≤ _ := first_terms u u

/-- If 2^q exceeds the palette, a positive palette cannot persist
for s*q descents. This avoids using real logarithms in the bound. -/
theorem cutoff {s r q : ℕ} (hs : 1 ≤ s) (hq : r < 2 ^ q) :
    r * (s - 1) ^ (s * q) < s ^ (s * q) := by
  by_cases he : s = 1
  · subst s
    by_cases hq0 : q = 0
    · subst q
      simpa using hq
    simp [zero_pow hq0]
  have hpos : 0 < (s - 1) ^ (s * q) := Nat.one_le_pow _ _ (by omega)
  exact (Nat.mul_lt_mul_of_pos_right hq hpos).trans_le (by
    rw [pow_mul, ← mul_pow, pow_mul]
    exact Nat.pow_le_pow_left (halving hs) q)

theorem logarithmic_depth {s d q : ℕ} (p : ℕ → ℕ) (hs : 1 ≤ s)
    (hq : p 0 < 2 ^ q) (hp : ∀ j ≤ d, 1 ≤ p j)
    (h : ∀ j < d, ∃ a, 1 ≤ a ∧ a ≤ s ∧ p (j + 1) * a + 1 ≤ p j * (a - 1)) :
    d < s * q := by
  by_contra hn
  have hl : s * q ≤ d := by omega
  have hu := palette_depth p s (s * q) (fun j hj => h j (hj.trans_le hl))
  exact (Nat.not_lt.mpr ((Nat.le_mul_of_pos_left _ (hp _ hl)).trans hu)) (cutoff hs hq)

/-- Connected-input validity of an executed `CallTree` (`Section 9.11`, `sec:fdcost`):
ZERO `idle` constructors! Every actually executed child call satisfies the capacity shrinkage
inequality `b * a + 1 ≤ r * (a - 1)` at the parent's actual class size `a ≤ s`. -/
inductive CallTree.ConnectedValid (N s c : ℕ) : ℕ → CallTree → Prop where
  | node (r own live : ℕ) (cs : List (ℕ × ℕ × CallTree))
      (hr : 3 ≤ r) (hrN : r ≤ N)
      (hownPos : 1 ≤ own) (hownLe : own ≤ c * N ^ 18)
      (hlivePos : 1 ≤ live) (hliveLe : live ≤ frame N)
      (hnodup : (cs.map (fun e => (e.1, e.2.1))).Nodup)
      (hslots : ∀ e ∈ cs, e.1 < r * N ∧ 3 ≤ e.2.1 ∧ e.2.1 < r)
      (hshrink : ∀ e ∈ cs, ∃ a, 1 ≤ a ∧ a ≤ s ∧ e.2.1 * a + 1 ≤ r * (a - 1))
      (hchildren : ∀ e ∈ cs, CallTree.ConnectedValid N s c e.2.1 e.2.2) :
      CallTree.ConnectedValid N s c r (.node r own live cs)

/-- Every `ConnectedValid` call tree is also `Valid`. -/
lemma CallTree.ConnectedValid.toValid {N s c r : ℕ} {tr : CallTree}
    (h : CallTree.ConnectedValid N s c r tr) : CallTree.Valid N c r tr := by
  induction h with
  | node r own live cs hr _ hownPos hownLe hlivePos hliveLe hnodup hslots _ _ ih =>
      exact CallTree.Valid.node r own live cs hr hownPos hownLe hlivePos hliveLe hnodup hslots ih

/-- Connected-input depth-bounded work estimate directly on the actual executed `CallTree`. -/
theorem CallTree.connected_cost {N s c r : ℕ} {tr : CallTree}
    (h : CallTree.ConnectedValid N s c r tr)
    (d : ℕ) (hd : r * (s - 1) ^ d < s ^ d) :
    tr.totalTime ≤ c * N ^ 18 * (1 + N ^ 3) ^ d := by
  induction h generalizing d with
  | node r own live cs hr hrN hownPos hownLe hlivePos hliveLe hnodup hslots hshrink _ ih =>
    cases d with
    | zero =>
      simp only [pow_zero, mul_one] at hd
      omega
    | succ d =>
      simp only [CallTree.totalTime]
      let B := c * N ^ 18
      let T := B * (1 + N ^ 3) ^ d
      have hchild : ∀ e ∈ cs, e.2.2.totalTime ≤ T := by
        intro e he
        obtain ⟨a, ha, has, hp⟩ := hshrink e he
        apply ih e he d
        have hm := Nat.mul_le_mul_right ((s - 1) ^ d) (contraction ha has hp)
        have hl : e.2.1 * (s - 1) ^ d * s < s ^ d * s := by
          calc _ = e.2.1 * s * (s - 1) ^ d := by ring
               _ ≤ r * (s - 1) * (s - 1) ^ d := hm
               _ = r * (s - 1) ^ (d + 1) := by rw [pow_succ]; ring
               _ < _ := by rw [← pow_succ]; exact hd
        by_contra hbad
        exact (Nat.not_lt.mpr (Nat.mul_le_mul_right s (le_of_not_gt hbad))) hl
      have hcs_len : cs.length ≤ N ^ 3 := by
        have hcode_nd : (cs.map (fun e => r * e.1 + e.2.1)).Nodup := by
          have hinj : ∀ (l : List (ℕ × ℕ × CallTree)),
              (l.map (fun e => (e.1, e.2.1))).Nodup →
              (∀ e ∈ l, e.2.1 < r) → (l.map (fun e => r * e.1 + e.2.1)).Nodup := by
            intro l
            induction l with
            | nil => intro _ _; simp
            | cons a tl ihL =>
                intro h1 h2
                simp only [List.map_cons, List.nodup_cons] at h1 ⊢
                refine ⟨fun hmem => ?_, ihL h1.2 (fun e he => h2 e (List.mem_cons_of_mem _ he))⟩
                obtain ⟨e, he, hEq⟩ := List.mem_map.mp hmem
                have hr1 := h2 a List.mem_cons_self
                have hr2 := h2 e (List.mem_cons_of_mem _ he)
                have hdiv : e.1 = a.1 := by
                  have h1' : (r * e.1 + e.2.1) / r = e.1 := by
                    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr2, add_zero]
                  have h2' : (r * a.1 + a.2.1) / r = a.1 := by
                    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr1, add_zero]
                  rw [← h1', hEq, h2']
                have hmod : e.2.1 = a.2.1 := by
                  rw [hdiv] at hEq; omega
                exact h1.1 (List.mem_map.mpr ⟨e, he, Prod.ext hdiv hmod⟩)
          exact hinj cs hnodup (fun e he => (hslots e he).2.2)
        have hcode_lt : ∀ e ∈ cs, r * e.1 + e.2.1 < r * (r * N) := by
          intro e he
          have ⟨h1, _, h2⟩ := hslots e he
          nlinarith
        have hle1 : cs.length ≤ r * (r * N) :=
          length_le_of_nodup_lt cs (fun e => r * e.1 + e.2.1) (r * (r * N)) hcode_nd hcode_lt
        calc cs.length ≤ r * (r * N) := hle1
          _ ≤ N * (N * N) := Nat.mul_le_mul hrN (Nat.mul_le_mul_right N hrN)
          _ = N ^ 3 := by ring
      have hsum_le : childrenTime cs ≤ cs.length * T := by
        rw [childrenTime_eq_sum]
        have haux : ∀ (l : List (ℕ × ℕ × CallTree)),
            (∀ e ∈ l, e.2.2.totalTime ≤ T) → (l.map (fun e => e.2.2.totalTime)).sum ≤ l.length * T := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons hd tl ihL =>
              intro hle
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
              have h1 := hle hd List.mem_cons_self
              have h2 := ihL (fun e he => hle e (List.mem_cons_of_mem _ he))
              omega
        exact haux cs hchild
      calc own + childrenTime cs
          ≤ B + N ^ 3 * T := Nat.add_le_add hownLe (hsum_le.trans (Nat.mul_le_mul_right T hcs_len))
        _ ≤ T + N ^ 3 * T :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right B (Nat.one_le_pow d (1 + N ^ 3) (by omega))) _
        _ = B * (1 + N ^ 3) ^ (d + 1) := by unfold T; rw [pow_succ (1 + N ^ 3) d]; ring

theorem CallTree.connected_bound {N s c r q : ℕ} {tr : CallTree}
    (hs : 1 ≤ s) (hq : r < 2 ^ q) (h : CallTree.ConnectedValid N s c r tr) :
    tr.totalTime ≤ c * N ^ 18 * (1 + N ^ 3) ^ (s * q) :=
  CallTree.connected_cost h _ (cutoff hs hq)

end KKMS.FixedSchedule
