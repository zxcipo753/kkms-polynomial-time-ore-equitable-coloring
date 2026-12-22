module

public import KKMS.DenseLift

@[expose] public section

/-! Redirecting leaves in the directed graph of accessible names.
A strictly decreasing rank on the parent arcs rules out cycles. The root
does not contribute an arc, regardless of the value of its parent entry. -/

namespace KKMS.LeafRouting

open Finset DenseLift

variable {n : ℕ} (A : Finset (Fin n)) (root : Fin n)

structure Tree (n : ℕ) where
  parent : Fin n → Fin n
  rank : Fin n → ℕ

def internal (t : Tree n) := (A.erase root).image t.parent

def deepest (t : Tree n) :=
  let B := internal A root t
  pick (B.filter (fun y => ∀ z ∈ B, t.rank z ≤ t.rank y)) root

variable (E : Fin n → Fin n → Prop)

def Valid (t : Tree n) : Prop :=
  root ∈ A ∧ ∀ x ∈ A.erase root,
    t.parent x ∈ A ∧ E x (t.parent x) ∧ t.rank (t.parent x) < t.rank x

lemma deepest_spec (t : Tree n) (hr : root ∈ A) (ha : 2 ≤ A.card) :
    let B := internal A root t
    deepest A root t ∈ B ∧ ∀ y ∈ B, t.rank y ≤ t.rank (deepest A root t) := by
  have hn : (A.erase root).Nonempty := card_pos.mp (by rw [card_erase_of_mem hr]; omega)
  let B := internal A root t
  have hb : B.Nonempty := by
    obtain ⟨x, hx⟩ := hn
    exact ⟨t.parent x, mem_image.mpr ⟨x, hx, rfl⟩⟩
  obtain ⟨p, hp, hm⟩ := exists_max_image B t.rank hb
  have hs : (B.filter (fun y => ∀ z ∈ B, t.rank z ≤ t.rank y)).Nonempty :=
    ⟨p, mem_filter.mpr ⟨hp, hm⟩⟩
  exact mem_filter.mp (picked hs root)

lemma child_leaf {t : Tree n} (ht : Valid A root E t) (ha : 2 ≤ A.card)
    {x : Fin n} (hx : x ∈ A.erase root) (hp : t.parent x = deepest A root t) :
    x ∉ internal A root t := by
  intro hi
  have h := (ht.2 x hx).2.2
  rw [hp] at h
  exact (Nat.not_lt.mpr ((deepest_spec A root t ht.1 ha).2 x hi)) h

variable [DecidableRel E]

def wanted (t : Tree n) :=
  (A.erase root).filter (fun x => t.parent x = deepest A root t ∧
    ∀ y ∈ internal A root t, E x y → y = deepest A root t)

def redirect (t : Tree n) : Tree n :=
  let P := deepest A root t
  let alt (x : Fin n) := ((internal A root t).erase P).filter (E x)
  let q (x : Fin n) := if x ∈ A.erase root ∧ t.parent x = P then
    pick (alt x) root else t.parent x
  ⟨q, fun x => if x ∈ A.erase root ∧ t.parent x = P then t.rank (q x) + 1 else t.rank x⟩

set_option maxHeartbeats 700000 in
theorem redirect_spec {t : Tree n} (ht : Valid A root E t) (ha : 2 ≤ A.card)
    (hn : ¬ (wanted A root E t).Nonempty) :
    let t' := redirect A root E t
    Valid A root E t' ∧
    internal A root t' ⊆ (internal A root t).erase (deepest A root t) ∧
    (internal A root t').card < (internal A root t).card := by
  let P := deepest A root t
  let B := internal A root t
  let u := redirect A root E t
  have hsub : B ⊆ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (ht.2 x hx).1
  have hfix (y : Fin n) (hy : y ∈ B) : u.rank y = t.rank y := by
    have h : ¬ (y ∈ A.erase root ∧ t.parent y = P) :=
      fun hh => child_leaf A root E ht ha hh.1 hh.2 hy
    exact ite_eq_right h
  have hp (x : Fin n) (hx : x ∈ A.erase root) :
      u.parent x ∈ B.erase P ∧ E x (u.parent x) ∧ u.rank (u.parent x) < u.rank x := by
    by_cases he : t.parent x = P
    · have hs : ((B.erase P).filter (E x)).Nonempty := by
        by_contra hc
        apply hn
        refine ⟨x, mem_filter.mpr ⟨hx, he, ?_⟩⟩
        intro y hy hxy
        by_contra hne
        exact hc ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hy⟩, hxy⟩⟩
      have hq : u.parent x = pick ((B.erase P).filter (E x)) root :=
        ite_eq_left (And.intro hx he)
      have hy : u.parent x ∈ B.erase P ∧ E x (u.parent x) := by
        rw [hq]
        exact mem_filter.mp (picked hs root)
      refine ⟨hy.1, hy.2, ?_⟩
      have hr : u.rank x = t.rank (u.parent x) + 1 := ite_eq_left (And.intro hx he)
      rw [hfix _ (mem_of_mem_erase hy.1), hr]
      exact Nat.lt_succ_self _
    · have hno : ¬ (x ∈ A.erase root ∧ t.parent x = P) := fun hh => he hh.2
      have hq : u.parent x = t.parent x := ite_eq_right hno
      have hr : u.rank x = t.rank x := ite_eq_right hno
      have hb : t.parent x ∈ B := mem_image.mpr ⟨x, hx, rfl⟩
      rw [hq, hr, hfix _ hb]
      exact ⟨mem_erase.mpr ⟨he, hb⟩, (ht.2 x hx).2⟩
  have hs : internal A root u ⊆ B.erase P := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (hp x hx).1
  have hP : P ∈ B := (deepest_spec A root t ht.1 ha).1
  refine ⟨⟨ht.1, fun x hx => ⟨hsub (mem_of_mem_erase (hp x hx).1), (hp x hx).2⟩⟩, hs, ?_⟩
  have hcard := card_le_card hs
  rw [card_erase_of_mem hP] at hcard
  have hpos : 0 < B.card := card_pos.mpr ⟨P, hP⟩
  change (internal A root u).card < B.card
  omega

def route : ℕ → Tree n → Tree n × Fin n × ℕ
  | 0, t => (t, root, 0)
  | fuel + 1, t =>
    let W := wanted A root E t
    if W.Nonempty then (t, pick W root, 0) else
      let res := route fuel (redirect A root E t)
      (res.1, res.2.1, res.2.2 + 1)

theorem route_spec (ha : 2 ≤ A.card) (fuel : ℕ) (t : Tree n) (ht : Valid A root E t)
    (hf : (internal A root t).card < fuel) :
    let res := route A root E fuel t
    let u := res.1
    let x := res.2.1
    Valid A root E u ∧ x ∈ A.erase root ∧ x ∉ internal A root u ∧
      u.parent x ∈ internal A root u ∧
      (∀ y ∈ internal A root u, E x y → y = u.parent x) ∧
      res.2.2 + (internal A root u).card ≤ (internal A root t).card := by
  induction fuel generalizing t with
  | zero => omega
  | succ fuel ih =>
    rw [route]
    by_cases hn : (wanted A root E t).Nonempty
    · rw [ite_eq_left hn]
      let x := pick (wanted A root E t) root
      obtain ⟨hx, he, hall⟩ := mem_filter.mp (picked hn root)
      exact ⟨ht, hx, child_leaf A root E ht ha hx he, mem_image.mpr ⟨x, hx, rfl⟩,
        fun y hy hey => (hall y hy hey).trans he.symm, (Nat.zero_add _).le⟩
    rw [ite_eq_right hn]
    have hs := redirect_spec A root E ht ha hn
    have hdec := hs.2.2
    obtain ⟨hu, hx, hl, hp, huniq, hc⟩ := ih _ hs.1 (by omega)
    dsimp only
    exact ⟨hu, hx, hl, hp, huniq, by omega⟩

theorem leaves (ha : 2 ≤ A.card) (t : Tree n) (ht : Valid A root E t) :
    let res := route A root E A.card t
    let u := res.1
    let x := res.2.1
    Valid A root E u ∧ x ∈ A.erase root ∧ x ∉ internal A root u ∧
      u.parent x ∈ internal A root u ∧
      (∀ y ∈ internal A root u, E x y → y = u.parent x) ∧ res.2.2 ≤ A.card := by
  have hf : (internal A root t).card < A.card := by
    have h : (internal A root t).card ≤ (A.erase root).card := card_image_le
    rw [card_erase_of_mem ht.1] at h
    omega
  obtain ⟨hu, hx, hl, hp, huniq, hc⟩ := route_spec A root E ha _ t ht hf
  exact ⟨hu, hx, hl, hp, huniq, by omega⟩

end KKMS.LeafRouting
