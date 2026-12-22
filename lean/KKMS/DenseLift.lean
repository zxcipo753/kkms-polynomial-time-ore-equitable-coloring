module

public import KKMS.EqualityCore

@[expose] public section

/-! Sections 7 and 9. The first row can be arbitrary and nonempty. Match
the other rows except the last in reverse list order. There can be just
one forbidden color at the last row, so a single transposition suffices. -/

namespace KKMS.DenseLift

open Finset

variable {r : ℕ}

def pick (S : Finset (Fin r)) (fallback : Fin r) : Fin r :=
  if h : S.Nonempty then S.min' h else fallback

lemma picked {S : Finset (Fin r)} (h : S.Nonempty) (i : Fin r) : pick S i ∈ S := by
  rw [pick, dite_eq_left h]
  exact min'_mem S h

lemma available {A B : Finset (Fin r)} (h : B.card < A.card) : (A \ B).Nonempty := by
  by_contra hn
  have hs : A ⊆ B := fun x hx => by
    by_contra hxb
    exact hn ⟨x, mem_sdiff.mpr ⟨hx, hxb⟩⟩
  exact (Nat.not_lt.mpr (card_le_card hs)) h

lemma extend {S : Finset (Fin r)} {f : Fin r → Fin r}
    (hinj : Set.InjOn f (S : Set (Fin r))) (x a : Fin r) (ha : a ∉ S.image f) :
    Set.InjOn (Function.update f x a) (↑(insert x S) : Set (Fin r)) := by
  intro u hu v hv he
  by_cases hux : u = x
  · subst u
    by_cases hvx : v = x
    · exact hvx.symm
    rw [Function.update_self, Function.update_of_ne hvx] at he
    exact (ha (mem_image.mpr ⟨v, (mem_insert.mp hv).resolve_left hvx, he.symm⟩)).elim
  by_cases hvx : v = x
  · subst v
    rw [Function.update_of_ne hux, Function.update_self] at he
    exact (ha (mem_image.mpr ⟨u, (mem_insert.mp hu).resolve_left hux, he⟩)).elim
  rw [Function.update_of_ne hux, Function.update_of_ne hvx] at he
  exact hinj ((mem_insert.mp hu).resolve_left hux) ((mem_insert.mp hv).resolve_left hvx) he

/-- One length-r membership scan is charged even if the first entry works. -/
def greedy (L : Fin r → Finset (Fin r)) (i : Fin r) :
    List (Fin r) → (Fin r → Fin r) × ℕ
  | [] => (fun _ => pick (L i) i, r)
  | x :: xs =>
    let prev := greedy L i xs
    let used := (insert i xs.toFinset).image prev.1
    (Function.update prev.1 x (pick (L x \ used) i), prev.2 + r)

theorem greedy_spec (L : Fin r → Finset (Fin r)) (i : Fin r)
    (hi : (L i).Nonempty) (hd : ∀ x, x ≠ i → r ≤ (L x).card + 1)
    (xs : List (Fin r)) (hn : xs.Nodup) (hx : i ∉ xs) (hl : xs.length + 2 ≤ r) :
    let S := insert i xs.toFinset
    let out := greedy L i xs
    Set.InjOn out.1 (S : Set (Fin r)) ∧ (∀ x ∈ S, out.1 x ∈ L x) ∧
      out.2 = (xs.length + 1) * r := by
  induction xs with
  | nil =>
    refine ⟨?_, ?_, by simp [greedy]⟩
    · intro x hx y hy _
      have hxi : x = i := by simpa using hx
      have hyi : y = i := by simpa using hy
      exact hxi.trans hyi.symm
    · intro x hx
      have hxi : x = i := by simpa using hx
      subst x
      exact picked hi i
  | cons x xs ih =>
    rw [List.length_cons] at hl
    have hne : x ≠ i := fun h => hx (List.mem_cons.mpr (Or.inl h.symm))
    have hi' : i ∉ xs := fun h => hx (List.mem_cons.mpr (Or.inr h))
    obtain ⟨hI, hL, hcost⟩ := ih (List.nodup_cons.mp hn).2 hi' (by omega)
    set S := insert i xs.toFinset
    set prev := greedy L i xs
    have hc : S.card = xs.length + 1 := by
      rw [show S = insert i xs.toFinset from rfl, card_insert_of_notMem (by simpa using hi'),
        List.toFinset_card_of_nodup (List.nodup_cons.mp hn).2]
    have hused : (S.image prev.1).card ≤ S.card := card_image_le
    have hrow := hd x hne
    have hfree := mem_sdiff.mp (picked (available (by omega :
      (S.image prev.1).card < (L x).card)) i)
    have hset : insert i (x :: xs).toFinset = insert x S := by
      ext y
      simp only [S, mem_insert, List.mem_toFinset, List.mem_cons]
      exact or_left_comm
    dsimp only [greedy]
    rw [hset]
    refine ⟨extend hI x _ hfree.2, ?_, ?_⟩
    · intro y hy
      change Function.update prev.1 x (pick (L x \ S.image prev.1) i) y ∈ L y
      by_cases he : y = x
      · subst y
        rw [Function.update_self]
        exact hfree.1
      rw [Function.update_of_ne he]
      exact hL y ((mem_insert.mp hy).resolve_left he)
    · change prev.2 + r = ((x :: xs).length + 1) * r
      rw [List.length_cons, Nat.succ_mul (xs.length + 1), hcost]

/-- Match row i first and row j last. The two final scans are for the unused
color and a row allowing it. The counters count tested list entries. -/
def assign (L : Fin r → Finset (Fin r)) (i j : Fin r) : (Fin r → Fin r) × ℕ :=
  let S := univ.erase j
  let out := greedy L i ((S.erase i).sort (· ≤ ·))
  let a := pick (univ \ S.image out.1) i
  let g := Function.update out.1 j a
  if a ∈ L j then (g, out.2 + r)
  else
    let y := pick (S.filter (fun x => a ∈ L x)) i
    (fun x => g (Equiv.swap j y x), out.2 + 2 * r)

set_option maxHeartbeats 800000 in
theorem assign_spec (L : Fin r → Finset (Fin r)) (i j : Fin r) (hne : i ≠ j)
    (hi : (L i).Nonempty) (hd : ∀ x, x ≠ i → r ≤ (L x).card + 1)
    (hu : ∀ a, ∃ x, a ∈ L x) :
    let out := assign L i j
    Function.Injective out.1 ∧ (∀ x, out.1 x ∈ L x) ∧ out.2 ≤ 2 * r ^ 2 := by
  let S := univ.erase j
  have his : i ∈ S := mem_erase.mpr ⟨hne, mem_univ _⟩
  have hsc : S.card = r - 1 := by simp [S]
  have hr : 2 ≤ r := by have : 0 < S.card := card_pos.mpr ⟨i, his⟩; omega
  let xs := (S.erase i).sort (· ≤ ·)
  have hl : xs.length + 2 = r := by
    rw [show xs = (S.erase i).sort (· ≤ ·) from rfl, length_sort, card_erase_of_mem his]
    omega
  have hm : i ∉ xs := by simp [xs]
  have hg := greedy_spec L i hi hd xs ((S.erase i).sort_nodup _) hm hl.le
  have he : insert i xs.toFinset = S := by
    have ht : xs.toFinset = S.erase i := by ext x; simp [xs]
    rw [ht, insert_erase his]
  let out := greedy L i xs
  have hI : Set.InjOn out.1 (S : Set (Fin r)) := by rw [← he]; exact hg.1
  have hL : ∀ x ∈ S, out.1 x ∈ L x := by rw [← he]; exact hg.2.1
  have hc : out.2 + 2 * r ≤ 2 * r ^ 2 := by
    have hc' : out.2 = (xs.length + 1) * r := hg.2.2
    calc out.2 + 2 * r = (xs.length + 1 + 2) * r := by rw [hc', add_mul (xs.length + 1) 2 r]
         _ ≤ (2 * r) * r := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring
  let a := pick (univ \ S.image out.1) i
  have hfree : a ∉ S.image out.1 := (mem_sdiff.mp (picked (available (by
    rw [card_univ, Fintype.card_fin, card_image_of_injOn hI, hsc]; omega :
    (S.image out.1).card < (univ : Finset (Fin r)).card)) i)).2
  let g := Function.update out.1 j a
  have hj : g j = a := Function.update_self _ _ _
  have hgj : ∀ x, x ≠ j → g x ∈ L x := fun x hx => by
    rw [show g x = out.1 x from Function.update_of_ne hx _ _]
    exact hL x (mem_erase.mpr ⟨hx, mem_univ _⟩)
  have hinj : Function.Injective g := by
    have ht := extend hI j a hfree
    have hall : insert j S = univ := insert_erase (mem_univ j)
    rw [hall] at ht
    exact fun _ _ h => ht (mem_univ _) (mem_univ _) h
  unfold assign
  by_cases haj : a ∈ L j
  · rw [ite_eq_left haj]
    refine ⟨hinj, ?_, show out.2 + r ≤ 2 * r ^ 2 by omega⟩
    intro x
    by_cases hx : x = j
    · subst x
      change g j ∈ L j
      rwa [hj]
    exact hgj x hx
  rw [ite_eq_right haj]
  have hset : (S.filter (fun x => a ∈ L x)).Nonempty := by
    obtain ⟨x, hx⟩ := hu a
    have hxj : x ≠ j := fun e => haj (e ▸ hx)
    exact ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hxj, mem_univ _⟩, hx⟩⟩
  let y := pick (S.filter (fun x => a ∈ L x)) i
  have hy : y ∈ S ∧ a ∈ L y := mem_filter.mp (picked hset i)
  have hyj := (mem_erase.mp hy.1).1
  have hrow : g y ∈ L j := by
    have hmiss : (univ \ L j).card ≤ 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have := hd j hne.symm
      omega
    by_contra hn
    have heq : g y = a := card_le_one.mp hmiss (g y)
      (mem_sdiff.mpr ⟨mem_univ _, hn⟩) a (mem_sdiff.mpr ⟨mem_univ _, haj⟩)
    exact hyj (hinj (heq.trans hj.symm))
  refine ⟨hinj.comp (Equiv.swap j y).injective, ?_, hc⟩
  intro x
  change g (Equiv.swap j y x) ∈ L x
  by_cases hx : x = j
  · subst x
    rw [Equiv.swap_apply_left]
    exact hrow
  by_cases hxy : x = y
  · subst x
    rw [Equiv.swap_apply_right, hj]
    exact hy.2
  rw [Equiv.swap_apply_of_ne_of_ne hx hxy]
  exact hgj x hx

/-- The two-solo exit changes permissions in at most one row. A single
permutation respects both assignments, with the same quadratic scan bound. -/
theorem common (L R : Fin r → Finset (Fin r)) (i j : Fin r) (hne : i ≠ j)
    (hr : 3 ≤ r) (hl : ∀ x, r ≤ (L x).card + 1) (hr' : ∀ x, r ≤ (R x).card + 1)
    (hsame : ∀ x, x ≠ i → L x = R x)
    (hu : ∀ a, ∃ x, a ∈ L x) (hv : ∀ a, ∃ x, a ∈ R x) :
    let out := assign (fun x => L x ∩ R x) i j
    Function.Injective out.1 ∧ (∀ x, out.1 x ∈ L x ∧ out.1 x ∈ R x) ∧
      out.2 ≤ 2 * r ^ 2 := by
  have hi : (L i ∩ R i).Nonempty := by
    have hu' : (L i ∪ R i).card ≤ r := by simpa using card_le_univ (L i ∪ R i)
    have := card_union_add_card_inter (L i) (R i)
    have := hl i
    have := hr' i
    exact card_pos.mp (by omega)
  have hd : ∀ x, x ≠ i → r ≤ (L x ∩ R x).card + 1 := fun x hx => by
    rw [← hsame x hx, inter_self]
    exact hl x
  have hall : ∀ a, ∃ x, a ∈ L x ∩ R x := by
    intro a
    obtain ⟨x, hx⟩ := hu a
    obtain ⟨y, hy⟩ := hv a
    by_cases hxi : x = i
    · by_cases hyi : y = i
      · subst x; subst y; exact ⟨i, mem_inter.mpr ⟨hx, hy⟩⟩
      · exact ⟨y, mem_inter.mpr ⟨(hsame y hyi).symm ▸ hy, hy⟩⟩
    · exact ⟨x, mem_inter.mpr ⟨hx, hsame x hxi ▸ hx⟩⟩
  have hs := assign_spec (fun x => L x ∩ R x) i j hne hi hd hall
  exact ⟨hs.1, fun x => mem_inter.mp (hs.2.1 x), hs.2.2⟩

end KKMS.DenseLift
