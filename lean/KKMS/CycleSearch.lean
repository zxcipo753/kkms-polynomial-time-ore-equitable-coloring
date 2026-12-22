module

public import KKMS.LocalSearch
public import KKMS.PathIndex

@[expose] public section

/-! Three colors. The rotation trials use the radius-three search.
A trace prepends each vertex and reverses just once. The orientation of
the second cycle and all matching-shift tests are unchanged. -/

namespace KKMS.CycleSearch

open Finset SimpleGraph Imbalance ImbalanceRegular

variable {n s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n))

def trace (f : Fin n → Fin 3) (first : Fin n) :
    ℕ → Fin n → List (Fin n) → List (Fin n) × ℕ
  | 0, _, acc => (acc.reverse, 0)
  | fuel + 1, u, acc =>
    let v := succDf G V f u
    if v = first then ((u :: acc).reverse, 1)
    else
      let out := trace f first fuel v (u :: acc)
      (out.1, out.2 + 1)

theorem trace_spec (f : Fin n → Fin 3) (first : Fin n) (fuel : ℕ)
    (u : Fin n) (acc : List (Fin n)) :
    let out := trace G V f first fuel u acc
    out.1 = traceDfCycle G V f first fuel u acc.reverse ∧
      out.1.length = acc.length + out.2 ∧ out.2 ≤ fuel := by
  induction fuel generalizing u acc with
  | zero => simp [trace, traceDfCycle]
  | succ fuel ih =>
    rw [trace, traceDfCycle]
    by_cases he : succDf G V f u = first
    · simp [he]
    · have h := ih (succDf G V f u) (u :: acc)
      rw [ite_eq_right he, ite_eq_right he]
      dsimp only at h ⊢
      rw [List.reverse_cons, List.length_cons] at h
      exact ⟨h.1, by omega, by omega⟩

def turn (f : Fin n → Fin 3) (u : Fin n) : Option (Fin n → Fin 3) :=
  let g := PathIndex.rotate G V f (trace G V f u V.card u []).1
  if decide (IsEqualOn G V 3 g) then SwitchRadius.search G V 1 g else none

def oldTurn (f : Fin n → Fin 3) (u : Fin n) : Option (Fin n → Fin 3) :=
  let g := rotateDfCycle G V f (traceDfCycle G V f u V.card u [])
  if decide (IsEqualOn G V 3 g) then trialSwaps G V 3 1 g else none

theorem turn_spec (hc : V.card = 3 * s) (ho : HasOreOn G V 6) (f : Fin n → Fin 3)
    (u : Fin n) :
    (turn G V f u = none ↔ oldTurn G V f u = none) ∧
    ∀ g, turn G V f u = some g → IsNearOn G V 3 g := by
  simp only [turn, oldTurn, PathIndex.rotate_eq, (trace_spec G V f u V.card u []).1, List.reverse_nil]
  set g := rotateDfCycle G V f (traceDfCycle G V f u V.card u [])
  by_cases he : IsEqualOn G V 3 g
  · rw [ite_eq_left (decide_eq_true he), ite_eq_left (decide_eq_true he)]
    exact SwitchRadius.search_spec G V (by decide) hc ho g he 1
  · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun _ h => by cases h⟩

def scan (_f : Fin n → Fin 3)
    (shift : List (Fin n) → List (Fin n) → ℕ → Fin n → Fin 3)
    (walk : Fin n → List (Fin n)) : Option (Fin n → Fin 3) :=
    (V.sort (· ≤ ·)).findSome? fun v0 =>
      let C1 := walk v0
      match C1 with
      | _ :: v1 :: _ =>
        ((nbrsIn G V v0).sort (· ≤ ·)).findSome? fun w0 =>
          if w0 ∉ C1 then
            let C2 := walk w0
            if C2.length = C1.length then
              ((nbrsIn G V v1).sort (· ≤ ·)).findSome? fun wj =>
                match C2.idxOf? wj with
                | some idx =>
                  let f' := shift C1 C2 idx
                  if decide (IsEqualOn G V 3 f') then
                    tryLocalMoveA G V 3 f'
                  else none
                | none => none
            else none
          else none
      | _ => none

def shifts (f : Fin n → Fin 3) : Option (Fin n → Fin 3) :=
  scan G V f (PathIndex.shift f) fun u => (trace G V f u V.card u []).1

def run (f : Fin n → Fin 3) : Option (Fin n → Fin 3) :=
  match (V.sort (· ≤ ·)).findSome? (turn G V f) with
  | some g => some g
  | none => shifts G V f

lemma on_miss (f : Fin n → Fin 3)
    (h : (V.sort (· ≤ ·)).findSome? (oldTurn G V f) = none) :
    tryThreeCycle G V f = shifts G V f := by
  unfold tryThreeCycle
  unfold oldTurn at h
  rw [h]
  have ht (u : Fin n) : (trace G V f u V.card u []).1 =
      traceDfCycle G V f u V.card u [] := (trace_spec G V f u V.card u []).1
  unfold shifts
  rw [PathIndex.shift_eq]
  exact congrArg (scan G V f (matchShiftThreeCycle f)) (funext ht).symm

theorem run_spec (hc : V.card = 3 * s) (ho : HasOreOn G V 6) (f : Fin n → Fin 3) :
    (run G V f = none ↔ tryThreeCycle G V f = none) ∧
      ∀ g, run G V f = some g → IsNearOn G V 3 g := by
  have hiff : (V.sort (· ≤ ·)).findSome? (turn G V f) = none ↔
      (V.sort (· ≤ ·)).findSome? (oldTurn G V f) = none := by
    rw [List.findSome?_eq_none_iff, List.findSome?_eq_none_iff]
    exact ⟨fun h u hu => (turn_spec G V hc ho f u).1.mp (h u hu),
      fun h u hu => (turn_spec G V hc ho f u).1.mpr (h u hu)⟩
  unfold run
  cases ht : (V.sort (· ≤ ·)).findSome? (turn G V f) with
  | none =>
    have he := on_miss G V f (hiff.mp ht)
    dsimp only
    rw [← he]
    exact ⟨Iff.rfl, fun _ h => tryThreeCycle_sound G hc h⟩
  | some g =>
    have hn : tryThreeCycle G V f ≠ none := by
      have hh := mt hiff.mpr (show (V.sort (· ≤ ·)).findSome? (turn G V f) ≠ none by
        rw [ht]; exact Option.some_ne_none _)
      cases he : (V.sort (· ≤ ·)).findSome? (oldTurn G V f) with
      | none => exact (hh he).elim
      | some g' =>
        unfold oldTurn at he
        unfold tryThreeCycle
        rw [he]
        exact Option.some_ne_none _
    obtain ⟨u, _, hu⟩ := List.exists_of_findSome?_eq_some ht
    refine ⟨iff_of_false (fun e => by cases e) hn, ?_⟩
    intro c he
    exact (turn_spec G V hc ho f u).2 c (hu.trans he)

/-- Initialization of the ambient position vector, writes performed by
the first-position builder, and a copy of the list for indexed reads. -/
def writes (f : Fin n → Fin 3) (u : Fin n) :=
  let C := (trace G V f u V.card u []).1
  n + (PathIndex.fill C 0).2 + C.length

theorem writes_bound (f : Fin n → Fin 3) (u : Fin n) :
    writes G V f u ≤ 3 * n := by
  have hn : V.card ≤ n := by simpa using card_le_univ V
  obtain ⟨_,hl,ht⟩ := trace_spec G V f u V.card u []
  rw [List.length_nil, Nat.zero_add] at hl
  unfold writes
  dsimp only
  rw [(PathIndex.fill_spec _ 0).1,hl]
  omega

/-- All candidate second cycles, allowing three different shifts per
second cycle. A failed or skipped trial only reduces this total. -/
def indexWork (f : Fin n → Fin 3) (u : Fin n) :=
  writes G V f u + ∑ w ∈ nbrsIn G V u, 3 * writes G V f w

theorem index_bound (f : Fin n → Fin 3) (u : Fin n) (hu : degIn G V u ≤ 3) :
    indexWork G V f u ≤ 30 * n := by
  have hw : (∑ w ∈ nbrsIn G V u, 3 * writes G V f w) ≤ 27 * n := by
    calc _ ≤ ∑ _w ∈ nbrsIn G V u, 3 * (3 * n) :=
               sum_le_sum fun w _ => Nat.mul_le_mul_left 3 (writes_bound G V f w)
         _ = degIn G V u * (3 * (3 * n)) := by rw [sum_const, smul_eq_mul]; rfl
         _ ≤ 3 * (3 * (3 * n)) := Nat.mul_le_mul_right _ hu
         _ = 27 * n := by ring
  unfold indexWork
  have := writes_bound G V f u
  omega

/-- Per start, one rotation and one first cycle, at most three second
cycles and nine matching shifts. Each shift reserves a full row pass for
validation and the missing-color test. -/
def work (f : Fin n → Fin 3) : ℕ :=
  ∑ u ∈ V, (indexWork G V f u + 2 * (trace G V f u V.card u []).2 +
    (∑ x ∈ V, SwitchRadius.nodes (SwitchRadius.ball G V x 3).card 1) +
    (degIn G V u + 1) * (4 * V.card))

theorem work_bound (f : Fin n → Fin 3) (hd : ∀ v ∈ V, degIn G V v ≤ 3) :
    work G V f ≤ (48 + (1 + (6 ^ 7) ^ 2) ^ 3) * n ^ 2 := by
  set B : ℕ := (1 + (6 ^ 7) ^ 2) ^ 3
  have hb : (∑ x ∈ V, SwitchRadius.nodes (SwitchRadius.ball G V x 3).card 1) ≤ V.card * B := by
    have h0 := SwitchRadius.search_size (G := G) (V := V) (d := 1)
      (fun x hx => (hd x hx).trans (by decide)) (by decide)
    exact h0
  have hn : V.card ≤ n := by simpa using card_le_univ V
  calc work G V f ≤ ∑ _u ∈ V, (48 * n + n * B) := by
         apply sum_le_sum
         intro u hu
         have hi := index_bound G V f u (hd u hu)
         have hb' := hb.trans (Nat.mul_le_mul_right B hn)
         have ht := (trace_spec G V f u V.card u []).2.2
         have hp := Nat.mul_le_mul_right (4 * V.card) (by have := hd u hu; omega :
           degIn G V u + 1 ≤ 4)
         omega
       _ = V.card * (48 * n + n * B) := by simp
       _ ≤ n * (48 * n + n * B) := Nat.mul_le_mul_right _ hn
       _ = _ := by unfold B; ring

end KKMS.CycleSearch
