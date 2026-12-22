module

public import KKMS.FixedPhase

@[expose] public section

namespace KKMS.AccessTree

open Finset SimpleGraph DenseLift LeafRouting

variable {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (c : Fin n → Fin r) (S : Fin r)

def edge (x y : Fin r) : Prop := (findMoveWitness G V c x y).isSome = true

instance : DecidableRel (edge G V c) := fun x y =>
  inferInstanceAs (Decidable ((findMoveWitness G V c x y).isSome = true))

lemma edge_iff (x y : Fin r) : edge G V c x y ↔ HasMoveArc G V c x y := by
  have h := findMoveWitness_spec G V c x y
  unfold edge
  cases he : findMoveWitness G V c x y with
  | none =>
    rw [he] at h
    exact iff_of_false (by simp) h
  | some v =>
    rw [he] at h
    exact iff_of_true rfl ⟨v, h⟩

def build : List (Finset (Fin r)) → Tree r
  | [] => ⟨fun _ => S, fun _ => 0⟩
  | [_] => ⟨fun _ => S, fun _ => 0⟩
  | L :: P :: rest =>
    let t := build (P :: rest)
    ⟨fun x => if x ∈ L then pick (P.filter (edge G V c x)) S else t.parent x,
      fun x => if x ∈ L then (P :: rest).length else t.rank x⟩

def covered (ls : List (Finset (Fin r))) (x : Fin r) := ∃ L ∈ ls, x ∈ L

theorem build_spec (A : Finset (Fin r)) (hs : S ∈ A)
    (hclose : ∀ x y, y ∈ A → edge G V c x y → x ∈ A) :
    ∀ ls, ValidMoveLayers G V c S ls → ∀ x, covered ls x →
      let t := build G V c S ls
      x ∈ A ∧ t.rank x < ls.length ∧ (x ≠ S →
        covered ls (t.parent x) ∧ t.parent x ∈ A ∧ edge G V c x (t.parent x) ∧
          t.rank (t.parent x) < t.rank x) := by
  intro ls
  induction ls with
  | nil => intro h; exact False.elim h
  | cons L tail ih =>
    cases tail with
    | nil =>
      intro hv x hx
      have e : L = {S} := hv
      have ex : x = S := by simpa [covered, e] using hx
      subst x
      exact ⟨hs, Nat.zero_lt_succ _, fun hn => (hn rfl).elim⟩
    | cons P rest =>
      intro hv x hx
      obtain ⟨hd, hp, ht⟩ := (show (∀ j ∈ L, ∀ L' ∈ P :: rest, j ∉ L') ∧
        (∀ i ∈ L, ∃ j ∈ P, HasMoveArc G V c i j) ∧ ValidMoveLayers G V c S (P :: rest) from hv)
      have outside (y) (hy : covered (P :: rest) y) : y ∉ L := by
        obtain ⟨T, hT, hm⟩ := hy
        exact fun h => hd y h T hT hm
      have lift (y) (hy : covered (P :: rest) y) : covered (L :: P :: rest) y := by
        obtain ⟨T, hT, hm⟩ := hy
        exact ⟨T, List.mem_cons_of_mem _ hT, hm⟩
      by_cases hm : x ∈ L
      · obtain ⟨y, hy, he⟩ := hp x hm
        have hn : (P.filter (edge G V c x)).Nonempty :=
          ⟨y, mem_filter.mpr ⟨hy, (edge_iff G V c x y).mpr he⟩⟩
        let z := pick (P.filter (edge G V c x)) S
        have hz : z ∈ P ∧ edge G V c x z := mem_filter.mp (picked hn S)
        have hcov : covered (P :: rest) z := ⟨P, List.mem_cons_self, hz.1⟩
        have hi := ih ht z hcov
        have hzo := outside z hcov
        simp only [build, ite_eq_left hm]
        refine ⟨hclose x z hi.1 hz.2, Nat.lt_succ_self _, fun _ =>
          ⟨lift z hcov, hi.1, hz.2, ?_⟩⟩
        change (if z ∈ L then (P :: rest).length else (build G V c S (P :: rest)).rank z) < (P :: rest).length
        rw [ite_eq_right hzo]
        exact hi.2.1
      · have hx' : covered (P :: rest) x := by
          obtain ⟨T, hT, hxT⟩ := hx
          rcases List.mem_cons.mp hT with e | hT'
          · exact (hm (e ▸ hxT)).elim
          · exact ⟨T, hT', hxT⟩
        obtain ⟨hxA, hrank, harc⟩ := ih ht x hx'
        simp only [build, ite_eq_right hm]
        refine ⟨hxA, Nat.lt_succ_of_lt hrank, fun hne => ?_⟩
        obtain ⟨hy, hyA, he, hlt⟩ := harc hne
        rw [ite_eq_right (outside _ hy)]
        exact ⟨lift _ hy, hyA, he, hlt⟩

def tree : Tree r :=
  build G V c S (moveLayersLoop G V r c r {S} {S} [{S}]).2

theorem valid : Valid (accessibleClasses G V r c S) S (edge G V c) (tree G V c S) := by
  have hloop := moveLayersLoop_spec G V r c S r {S} {S} [{S}] (by simp)
    Subset.rfl (mem_singleton_self S) (fun L hL => by rw [List.mem_singleton.mp hL])
    (fun x hx => ⟨{S}, List.mem_cons_self, hx⟩) (by simp [ValidMoveLayers]) rfl (by simp)
  obtain ⟨hs, hcov, hv, hclosed⟩ := hloop
  have hc (x y) (hy : y ∈ accessibleClasses G V r c S) (he : edge G V c x y) :
      x ∈ accessibleClasses G V r c S := by
    by_contra hn
    exact hclosed x hn y hy ((edge_iff G V c x y).mp he)
  refine ⟨hs, ?_⟩
  intro x hx
  obtain ⟨hn, hm⟩ := mem_erase.mp hx
  exact ((build_spec G V c S _ hs hc _ hv x (hcov x hm)).2.2 hn).2

def terminal :=
  let A := accessibleClasses G V r c S
  LeafRouting.route A S (edge G V c) A.card (tree G V c S)

theorem terminal_spec (ha : 2 ≤ (accessibleClasses G V r c S).card) :
    let A := accessibleClasses G V r c S
    let t := (terminal G V c S).1
    let x := (terminal G V c S).2.1
    Valid A S (edge G V c) t ∧ x ∈ A.erase S ∧ x ∉ internal A S t ∧
      t.parent x ∈ internal A S t ∧
      (∀ y ∈ internal A S t, HasMoveArc G V c x y → y = t.parent x) ∧
      (terminal G V c S).2.2 ≤ A.card := by
  obtain ⟨ht, hx, hl, hp, huniq, hc⟩ :=
    leaves _ S (edge G V c) ha _ (valid G V c S)
  exact ⟨ht, hx, hl, hp, fun y hy he => huniq y hy ((edge_iff G V c _ _).mpr he), hc⟩

end KKMS.AccessTree
