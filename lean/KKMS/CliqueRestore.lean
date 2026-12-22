module

public import KKMS.DenseLift

@[expose] public section

namespace KKMS.DenseLift

open Finset SimpleGraph

variable {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The row construction visits only the external neighbors. -/
def lists (V Q : Finset (Fin n)) (c : Fin n → Fin r) (h : Q.card = r) :
    Fin r → Finset (Fin r) := fun i =>
  let q := (Q.sort (· ≤ ·))[i.val]'(by rw [length_sort, h]; exact i.isLt)
  univ \ (nbrsIn G (V \ Q) q).image c

def restoreCounted (V Q : Finset (Fin n)) (c : Fin n → Fin r) :
    Option (Fin n → Fin r) × ℕ :=
  if h : Q.card = r then
    if hr : 2 ≤ r then
      let a := assign (lists G V Q c h) ⟨0, by omega⟩ ⟨1, hr⟩
      (some (place Q c a.1), a.2)
    else (none, 0)
  else (none, 0)

def restore (V Q : Finset (Fin n)) (c : Fin n → Fin r) :=
  (restoreCounted G V Q c).1

theorem restore_counted {V Q : Finset (Fin n)} {c : Fin n → Fin r}
    (hr : 2 ≤ r) (hQV : Q ⊆ V) (hQc : Q.card = r)
    (hd : ∀ q ∈ Q, degIn G (V \ Q) q ≤ 1)
    (hp : IsProperOn G (V \ Q) r c)
    (hu : ∀ a, ∃ q ∈ Q, a ∉ (nbrsIn G (V \ Q) q).image c) :
    let res := restoreCounted G V Q c
    res.2 ≤ 2 * r ^ 2 ∧
      ∃ g, res.1 = some g ∧ (∀ v ∉ Q, g v = c v) ∧ IsProperOn G V r g ∧
        ∀ i, (colorClassOn V g i).card = (colorClassOn (V \ Q) c i).card + 1 := by
  let L := lists G V Q c hQc
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, hr⟩
  let ql := Q.sort (· ≤ ·)
  have hlen : ql.length = r := by unfold ql; rw [length_sort, hQc]
  have hrow (x : Fin r) : r ≤ (L x).card + 1 := by
    let v := ql[x.val]'(hlen.symm ▸ x.isLt)
    have hv : v ∈ Q := (mem_sort _).mp (List.getElem_mem _)
    have hb : ((nbrsIn G (V \ Q) v).image c).card ≤ 1 := card_image_le.trans (hd _ hv)
    change r ≤ (univ \ (nbrsIn G (V \ Q) v).image c).card + 1
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have hall (a : Fin r) : ∃ x, a ∈ L x := by
    obtain ⟨v, hv, h⟩ := hu a
    have hi : ql.idxOf v < r := hlen ▸ List.idxOf_lt_length_of_mem ((mem_sort _).mpr hv)
    refine ⟨⟨ql.idxOf v, hi⟩, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
    change a ∉ (nbrsIn G (V \ Q) (ql[ql.idxOf v]'(hlen.symm ▸ hi))).image c
    rw [List.getElem_idxOf]
    exact h
  have hi : (L i).Nonempty := card_pos.mp (by have := hrow i; omega)
  have hne : i ≠ j := by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  obtain ⟨hinj, hm, ht⟩ := assign_spec L i j hne hi (fun x _ => hrow x) hall
  unfold restoreCounted
  rw [dite_eq_left hQc, dite_eq_left hr]
  exact ⟨ht, place Q c (assign L i j).1, rfl, place_spec G hQV hQc hp hinj hm⟩

theorem restore_spec {V Q : Finset (Fin n)} {c : Fin n → Fin r}
    (hr : 2 ≤ r) (hQV : Q ⊆ V) (hQc : Q.card = r)
    (hd : ∀ q ∈ Q, degIn G (V \ Q) q ≤ 1)
    (hp : IsProperOn G (V \ Q) r c)
    (hn : (∃ q ∈ Q, degIn G (V \ Q) q = 0) ∨
      (∃ q ∈ Q, ∃ p ∈ Q, ∃ x ∈ nbrsIn G (V \ Q) q, ∃ y ∈ nbrsIn G (V \ Q) p, c x ≠ c y)) :
    (restoreCounted G V Q c).2 ≤ 2 * r ^ 2 ∧
    ∃ g, restore G V Q c = some g ∧ (∀ v ∉ Q, g v = c v) ∧ IsProperOn G V r g ∧
      ∀ i, (colorClassOn V g i).card = (colorClassOn (V \ Q) c i).card + 1 := by
  have hu (a : Fin r) : ∃ q ∈ Q, a ∉ (nbrsIn G (V \ Q) q).image c := by
    rcases hn with ⟨q, hq, he⟩ | ⟨q, hq, p, hp', x, hx, y, hy, hxy⟩
    · have he' : nbrsIn G (V \ Q) q = ∅ := card_eq_zero.mp he
      exact ⟨q, hq, by simp [he']⟩
    · by_contra h
      push Not at h
      obtain ⟨u, hu, hcu⟩ := mem_image.mp (h q hq)
      obtain ⟨v, hv, hcv⟩ := mem_image.mp (h p hp')
      have ex : x = u := card_le_one.mp (hd q hq) x hx u hu
      have ey : y = v := card_le_one.mp (hd p hp') y hy v hv
      exact hxy (by rw [ex, ey, hcu, hcv])
  exact restore_counted G hr hQV hQc hd hp hu

end KKMS.DenseLift
