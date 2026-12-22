module

public import KKMS.ImbalanceRegular

@[expose] public section

/-! First positions and repeated color queries in a cycle scan.
The table is filled from the tail so the earliest occurrence wins
even when the fuel-limited walk is not a simple cycle. -/

namespace KKMS.PathIndex

open SimpleGraph Imbalance ImbalanceRegular

variable {n r : ℕ}

def fill : List (Fin n) → ℕ → Vector (Option ℕ) n × ℕ
  | [], _ => (Vector.replicate n none, 0)
  | x :: xs, k =>
    let tail := fill xs (k+1)
    (tail.1.set x.val (some k) x.isLt, tail.2 + 1)

theorem fill_spec (L : List (Fin n)) (k : ℕ) :
    (fill L k).2 = L.length ∧
      ∀ x : Fin n, (fill L k).1[x.val]'x.isLt = (L.idxOf? x).map (k + ·) := by
  induction L generalizing k with
  | nil => simp [fill]
  | cons u us ih =>
    obtain ⟨hlen,hpos⟩ := ih (k+1)
    refine ⟨by simp only [fill,hlen,List.length_cons],?_⟩
    intro x
    simp only [fill,Vector.getElem_set,List.idxOf?_cons,beq_iff_eq]
    by_cases he : u = x
    · subst u
      simp
    rw [ite_eq_right (show u.val ≠ x.val from fun h => he (Fin.ext h)),
      ite_eq_right he, hpos]
    cases us.idxOf? x with
    | none => rfl
    | some t =>
      simp only [Option.map_some]
      exact congrArg some (by omega)

def location (L : List (Fin n)) : Fin n → Option ℕ :=
  let table := (fill L 0).1
  fun x => table[x.val]'x.isLt

theorem location_spec (L : List (Fin n)) : location L = fun x => L.idxOf? x := by
  funext x
  have h := (fill_spec L 0).2 x
  unfold location
  cases he : L.idxOf? x with
  | none => rw [he] at h; exact h
  | some t => rw [he, Option.map_some, Nat.zero_add] at h; exact h

def atPosition (L : List (Fin n)) : ∀ (i : ℕ), i < L.length → Fin n :=
  let data := L.toArray
  fun i h => data[i]'(by simpa only [data,List.size_toArray] using h)

lemma atPosition_eq (L : List (Fin n)) (i : ℕ) (h : i < L.length) :
    atPosition L i h = L[i] := by
  simp only [atPosition, List.getElem_toArray]

def rotate (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (V : Finset (Fin n))
    (f : Fin n → Fin 3) (C : List (Fin n)) : Fin n → Fin 3 :=
  let pos := location C
  fun u => if pos u = none then f u else f (succDf G V f u)

theorem rotate_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (V : Finset (Fin n))
    (f : Fin n → Fin 3) (C : List (Fin n)) :
    rotate G V f C = rotateDfCycle G V f C := by
  funext u
  simp only [rotate,location_spec,List.idxOf?_eq_none_iff,rotateDfCycle,ite_not]

def shift (f : Fin n → Fin 3) (C₁ C₂ : List (Fin n)) (j : ℕ) : Fin n → Fin 3 :=
  match C₁,C₂ with
  | a :: b :: _, w :: _ =>
    let pos := location C₂
    let vertex := atPosition C₂
    let len := C₂.length
    fun x =>
      if x = a then f b
      else if x = b then f a
      else if x = w then f a
      else
        match pos x with
        | some i =>
          if h : j ≤ i ∧ i < len then
            f (vertex ((i + 1) % len) (Nat.mod_lt _ (by omega)))
          else f x
        | none => f x
  | _, _ => f

theorem shift_eq (f : Fin n → Fin 3) :
    shift f = matchShiftThreeCycle f := by
  funext A B j
  match A,B with
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, [] => rfl
  | _ :: _ :: _, _ :: _ =>
    funext x
    simp only [shift,location_spec,atPosition_eq,matchShiftThreeCycle]
    split_ifs <;> rfl

end KKMS.PathIndex
