module

public import KKMS.PathIndex

@[expose] public section

/-! A Kempe walk stores the reverse prefix and marks visited indices.
It stops before a branching vertex, as in the port separation proof. -/

namespace KKMS.PortWalk

open SimpleGraph Finset Imbalance

variable {n r : ℕ}

def Seen (acc : List (Fin n)) (marks : Vector Bool n) :=
  ∀ x : Fin n, marks[x.val]'x.isLt = true ↔ x ∈ acc

lemma mark {acc : List (Fin n)} {marks : Vector Bool n} (h : Seen acc marks) (x : Fin n) :
    Seen (x :: acc) (marks.set x.val true x.isLt) := by
  intro u
  rw [Vector.getElem_set, List.mem_cons]
  by_cases he : x = u
  · subst x
    simp
  rw [ite_eq_right (show x.val ≠ u.val from fun e => he (Fin.ext e))]
  exact (h u).trans (or_iff_right (Ne.symm he)).symm

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (f : Fin n → Fin r) (a b : Fin r)

def row (u : Fin n) :=
  (nbrsIn G H u).filter (fun w => f w = if f u = a then b else a)

def nexts (u : Fin n) (prev : Option (Fin n)) :=
  let R := row G H f a b u
  (match prev with | none => R | some p => R.erase p).sort (· ≤ ·)

abbrev Path (n : ℕ) := List (Fin n) × Option (Fin n)

def walk : ℕ → Fin n → Option (Fin n) → List (Fin n) → Vector Bool n → Path n × ℕ
  | 0, u, _, acc, _ => (((u :: acc).reverse,none),1)
  | fuel+1, u, prev, acc, marks =>
    match nexts G H f a b u prev with
    | [] => (((u :: acc).reverse,none),1)
    | w :: _ =>
      if 3 ≤ (row G H f a b w).card then (((u :: acc).reverse,some w),1)
      else if marks[w.val]'w.isLt = true ∨ w = u then (((u :: acc).reverse,none),1)
      else
        let out := walk fuel w (some u) (u :: acc) (marks.set u.val true u.isLt)
        (out.1,out.2 + 1)

lemma old_step (fuel : ℕ) (u : Fin n) (prev : Option (Fin n)) (acc : List (Fin n))
    (xs : List (Fin n)) (hs : nexts G H f a b u prev = xs) :
    traceKempePath G H f a b (fuel+1) u prev acc =
      match xs with
      | [] => (acc ++ [u],none)
      | w :: _ =>
        if 3 ≤ (row G H f a b w).card then (acc ++ [u],some w)
        else if w ∈ acc ∨ w = u then (acc ++ [u],none)
        else traceKempePath G H f a b fuel w (some u) (acc ++ [u]) := by
  rw [traceKempePath.eq_def]
  unfold row
  cases prev <;> cases xs <;> simp only [nexts,row] at hs <;> simp only [hs]

theorem walk_spec (fuel : ℕ) (u : Fin n) (prev : Option (Fin n))
    (acc : List (Fin n)) (marks : Vector Bool n) (h : Seen acc marks) :
    let out := walk G H f a b fuel u prev acc marks
    out.1 = traceKempePath G H f a b fuel u prev acc.reverse ∧
      out.1.1.length = acc.length + out.2 ∧ out.2 ≤ fuel + 1 := by
  induction fuel generalizing u prev acc marks with
  | zero =>
    rw [walk, traceKempePath.eq_def]
    simp
  | succ fuel ih =>
    rw [walk]
    cases he : nexts G H f a b u prev with
    | nil =>
      rw [old_step G H f a b fuel u prev _ _ he]
      simp
    | cons w ws =>
      rw [old_step G H f a b fuel u prev _ _ he]
      dsimp only
      by_cases hd : 3 ≤ (row G H f a b w).card
      · simp [hd]
      rw [ite_eq_right hd, ite_eq_right hd]
      have hm : (marks[w.val]'w.isLt = true ∨ w = u) ↔ (w ∈ acc.reverse ∨ w = u) :=
        or_congr ((h w).trans List.mem_reverse.symm) Iff.rfl
      by_cases hs : w ∈ acc.reverse ∨ w = u
      · rw [ite_eq_left (hm.mpr hs), ite_eq_left hs]
        simp
      rw [ite_eq_right (mt hm.mp hs),ite_eq_right hs]
      have hi := ih w (some u) (u :: acc) _ (mark h u)
      dsimp only at hi ⊢
      rw [List.reverse_cons,List.length_cons] at hi
      exact ⟨hi.1,by omega,by omega⟩

def start (u : Fin n) := walk G H f a b H.card u none [] (Vector.replicate n false)

theorem start_spec (u : Fin n) :
    let out := start G H f a b u
    out.1 = traceKempePath G H f a b H.card u none [] ∧
      out.1.1.length = out.2 ∧ out.2 ≤ H.card + 1 := by
  have h := walk_spec G H f a b H.card u none [] (Vector.replicate n false)
    (by intro x; simp)
  simpa only [start,List.reverse_nil,List.length_nil,Nat.zero_add] using h

/-- Visited and lookup vector initialization, one mark allowance per
visited vertex, and the writes used to index the returned path. -/
def writes (u : Fin n) :=
  let out := start G H f a b u
  2 * n + out.2 + (PathIndex.fill out.1.1 0).2

theorem writes_bound (u : Fin n) : writes G H f a b u ≤ 4*n + 2 := by
  have hn : H.card ≤ n := by simpa using card_le_univ H
  obtain ⟨_,hl,hs⟩ := start_spec G H f a b u
  unfold writes
  dsimp only
  rw [(PathIndex.fill_spec _ 0).1,hl]
  omega

def flip (path : List (Fin n)) : Fin n → Fin r :=
  let pos := PathIndex.location path
  fun u => if pos u = none then f u else if f u = a then b else a

lemma flip_eq (path : List (Fin n)) :
    flip f a b path = fun u => if u ∈ path then (if f u = a then b else a) else f u := by
  funext u
  simp only [flip,PathIndex.location_spec,List.idxOf?_eq_none_iff,ite_not]

def separateWith (trace : Fin r → Fin r → Fin n → Path n)
    (recolor : Fin r → Fin r → List (Fin n) → Fin n → Fin r)
    (x y z : Fin n) : (Fin n → Fin r) ⊕ (Fin n → Fin r) :=
  match (List.finRange r).find? (fun col => decide (col ≠ f x ∧ ∀ u ∈ nbrsIn G H x, f u ≠ col)) with
  | some col => Sum.inl (Function.update f x col)
  | none =>
    match (List.finRange r).find? (fun col => decide (col ≠ f y ∧ ∀ u ∈ nbrsIn G H y, f u ≠ col)) with
    | some col => Sum.inl (Function.update f y col)
    | none =>
      let i := f x
      let c := f z
      let j := ((List.finRange r).find? (fun col => decide (col ≠ i ∧ col ≠ c))).getD i
      let out := trace i j x
      let sw := recolor i j out.1
      match out.2 with
      | none => if out.1.length % 2 = 0 then Sum.inr sw else Sum.inl sw
      | some w =>
        let d := ((List.finRange r).find? (fun col =>
          decide (col ≠ i ∧ col ≠ j ∧ ∀ u ∈ nbrsIn G H w, f u ≠ col))).getD i
        Sum.inl (Function.update sw w d)

def separate := separateWith G H f (fun i j u => (start G H f i j u).1) (flip f)

theorem separate_eq (x y z : Fin n) :
    separate G H f x y z = kempeSeparatePorts G H r f x y z := by
  have ht : (fun i j u => (start G H f i j u).1) =
      fun i j u => traceKempePath G H f i j H.card u none [] := by
    funext i j u
    exact (start_spec G H f i j u).1
  have hf : flip f = fun i j path u =>
      if u ∈ path then (if f u = i then j else i) else f u := by
    funext i j path
    exact flip_eq f i j path
  unfold separate
  exact (congrArg₂ (fun t g => separateWith G H f t g x y z) ht hf).trans rfl

end KKMS.PortWalk
