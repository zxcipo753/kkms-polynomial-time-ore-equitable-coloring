module

public import KKMS.ImbalanceRegular

@[expose] public section

/-! Count one test for each prefix actually visited in the six-vertex
path-square search, including failed extensions up to the first hit. -/

namespace KKMS.SquareSearch

open SimpleGraph Finset ImbalanceRegular

variable {n : ℕ}

abbrev Tuple (n : ℕ) := Fin n × Fin n × Fin n × Fin n × Fin n × Fin n
abbrev Trial (n : ℕ) := Option (Tuple n) × ℕ

def first (f : Fin n → Trial n) : List (Fin n) → Trial n
  | [] => (none,0)
  | x :: xs =>
    let q := f x
    match q.1 with
    | some p => (some p,q.2 + 1)
    | none =>
      let tail := first f xs
      (tail.1,tail.2 + (q.2 + 1))

lemma first_eq (f : Fin n → Trial n) (L : List (Fin n)) :
    (first f L).1 = L.findSome? (fun x => (f x).1) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [first,List.findSome?]
    dsimp only
    cases (f x).1 with
    | some p => rfl
    | none => exact ih

lemma first_bound {f : Fin n → Trial n} {L : List (Fin n)} (k : ℕ)
    (h : ∀ x ∈ L, (f x).2 ≤ k) : (first f L).2 ≤ L.length * (k + 1) := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [first,List.length_cons,Nat.succ_mul]
    dsimp only
    cases (f x).1 with
    | some p => exact (Nat.add_le_add_right hx 1).trans (Nat.le_add_left _ _)
    | none => exact Nat.add_le_add ht (Nat.add_le_add_right hx 1)

def choose (U : Finset (Fin n)) (f : Fin n → Trial n) :=
  first f (U.sort (· ≤ ·))

lemma choose_bound {U : Finset (Fin n)} {f : Fin n → Trial n} (k : ℕ)
    (h : ∀ x ∈ U, (f x).2 ≤ k) : (choose U f).2 ≤ U.card * (k+1) := by
  have ht := first_bound (f := f) (L := U.sort (· ≤ ·)) k
    (fun x hx => h x ((mem_sort (· ≤ ·)).mp hx))
  rw [length_sort] at ht
  exact ht

def test (p : Prop) [Decidable p] (next : Unit → Trial n) : Trial n :=
  if p then next () else (none,0)

lemma test_eq (p : Prop) [Decidable p] (next : Unit → Trial n) :
    (test p next).1 = if p then (next ()).1 else none := by
  by_cases h : p <;> simp [test,h]

lemma test_bound {p : Prop} [Decidable p] {next : Unit → Trial n} {k : ℕ}
    (h : (next ()).2 ≤ k) : (test p next).2 ≤ k := by
  unfold test
  split
  · exact h
  · exact Nat.zero_le _

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (V : Finset (Fin n))

def run : Trial n :=
  choose V fun a =>
    choose (nbrsIn G V a) fun b =>
      choose (nbrsIn G V b) fun c =>
        test (c ≠ a ∧ G.Adj a c) fun _ =>
          choose (nbrsIn G V c) fun d =>
            test (d ≠ a ∧ d ≠ b ∧ G.Adj b d) fun _ =>
              choose (nbrsIn G V d) fun e =>
                test (e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ G.Adj c e) fun _ =>
                  choose (nbrsIn G V e) fun z =>
                    test (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d ∧ G.Adj d z) fun _ =>
                      (some (a,b,c,d,e,z),0)

theorem run_eq : (run G V).1 = findPathSquare6 G V := by
  simp only [run,choose,first_eq,test_eq,findPathSquare6]

lemma extend_bound (hd : ∀ v ∈ V, degIn G V v ≤ 4) {u : Fin n} (hu : u ∈ V)
    {f : Fin n → Trial n} (k : ℕ) (h : ∀ x ∈ V, (f x).2 ≤ k) :
    (choose (nbrsIn G V u) f).2 ≤ 4 * (k+1) :=
  (choose_bound k (fun x hx => h x ((mem_nbrsIn G).mp hx).1)).trans
    (Nat.mul_le_mul_right _ (hd u hu))

theorem visits (hd : ∀ v ∈ V, degIn G V v ≤ 4) : (run G V).2 ≤ 1365 * n := by
  have hn : V.card ≤ n := by simpa using card_le_univ V
  unfold run
  refine (choose_bound 1364 ?_).trans ?_
  · intro a ha
    apply extend_bound G V hd ha 340
    intro b hb
    apply extend_bound G V hd hb 84
    intro c hc
    apply test_bound
    apply extend_bound G V hd hc 20
    intro d hd'
    apply test_bound
    apply extend_bound G V hd hd' 4
    intro e he
    apply test_bound
    apply extend_bound G V hd he 0
    intro _ _
    apply test_bound
    exact le_rfl
  · rw [mul_comm 1365 n]
    exact Nat.mul_le_mul_right _ hn

end KKMS.SquareSearch
