module

public import KKMS.Insertion

@[expose] public section

/-! Orders and insertion lists at the component boundaries of Section 8.
Small components receive distinct labels and do not enter these sums. -/

namespace KKMS.ComponentVolumes

open Finset SimpleGraph BicliqueTransfer

variable {n r : ℕ}

def order (r : ℕ) (C : Finset (Fin n)) : ℕ :=
  if r < C.card then r * ((C.card + r - 1) / r) else 0

lemma order_le (hr : 1 ≤ r) (C : Finset (Fin n)) :
    order r C ≤ 2 * C.card := by
  unfold order
  by_cases h : r < C.card
  · rw [ite_eq_left h]
    exact (padSize_bounds (by omega) hr h).2.2.1.le
  rw [ite_eq_right h]
  exact Nat.zero_le _

lemma combine (a b j : ℕ) : a ^ (j + 1) + b ^ (j + 1) ≤ (a + b) ^ (j + 1) := by
  rw [pow_succ, pow_succ, pow_succ, mul_add]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_add_right a b) j))
    (Nat.mul_le_mul_right b (Nat.pow_le_pow_left (Nat.le_add_left b a) j))

lemma disjoint_tail (C : Finset (Fin n)) (cs : List (Finset (Fin n)))
    (h : ∀ D ∈ cs, Disjoint C D) : Disjoint C (cs.foldr (· ∪ ·) ∅) := by
  induction cs with
  | nil => exact Finset.disjoint_empty_right _
  | cons D cs ih =>
    exact disjoint_union_right.mpr ⟨h D List.mem_cons_self,
      ih (fun E he => h E (List.mem_cons_of_mem _ he))⟩

lemma aggregate (hr : 1 ≤ r) (j scale : ℕ) (w : Finset (Fin n) → ℕ)
    (cs : List (Finset (Fin n))) (hd : cs.Pairwise Disjoint)
    (hw : ∀ C ∈ cs, w C ≤ scale * order r C ^ (j + 1)) :
    (cs.map w).sum ≤ scale * (2 * (cs.foldr (· ∪ ·) ∅).card) ^ (j + 1) := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons C cs ih =>
    obtain ⟨h,ht⟩ := List.pairwise_cons.mp hd
    have htail := ih ht (fun D hm => hw D (List.mem_cons_of_mem _ hm))
    have hC := (hw C List.mem_cons_self).trans
      (Nat.mul_le_mul_left scale (Nat.pow_le_pow_left (order_le hr C) (j + 1)))
    rw [List.map_cons, List.sum_cons, List.foldr_cons, card_union_of_disjoint (disjoint_tail C cs h),
      mul_add 2]
    refine (Nat.add_le_add hC htail).trans ?_
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (combine _ _ _)

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (V : Finset (Fin n))

theorem powers (hr : 1 ≤ r) (j : ℕ) :
    ((componentsOf G V).map fun C => order r C ^ (j + 1)).sum ≤
      (2 * V.card) ^ (j + 1) := by
  obtain ⟨_,hd,hu⟩ := componentsOf_spec G V
  have hb := aggregate hr j 1 (fun C => order r C ^ (j + 1)) _ hd
    (fun _ _ => by rw [one_mul])
  rw [one_mul, hu] at hb
  exact hb

def weightedEdges (r j : ℕ) (C : Finset (Fin n)) : ℕ :=
  if r < C.card then
    let p := order r C - C.card
    let W := paddedSet C p
    (edgesInList (BicliqueTransfer.paddedGraph G p) W).length * W.card ^ j
  else 0

lemma component_edges (hr : 1 ≤ r) {C : Finset (Fin n)}
    (ho : HasOreOn G C (2 * r)) (j : ℕ) :
    weightedEdges G r j C ≤ (2 * r) * order r C ^ (j + 1) := by
  unfold weightedEdges
  by_cases h : r < C.card
  · rw [ite_eq_left h]
    have hh : C.card ≤ order r C ∧ order r C < C.card + r := by
      rw [order, ite_eq_left h]
      have ht := padSize_bounds (by omega) hr h
      exact ⟨ht.1, ht.2.1⟩
    let p := order r C - C.card
    have hp : p < r := by unfold p; omega
    have hpad := paddedSet_spec G (C := C) hp
    have hc : (paddedSet C p).card = order r C :=
      hpad.1.trans (Nat.add_sub_of_le hh.1)
    have he := Insertion.edge_count (BicliqueTransfer.paddedGraph G p) _ (hpad.2.2.2.1 ho)
    refine (Nat.mul_le_mul_right ((paddedSet C p).card ^ j) he).trans ?_
    rw [hc, pow_succ]
    calc _ ≤ order r C * (2 * r) * order r C ^ j :=
           Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (min_le_right _ _))
         _ = _ := by ring
  rw [ite_eq_right h]
  exact Nat.zero_le _

theorem weighted_lists (hr : 1 ≤ r) (ho : HasOreOn G V (2 * r)) (j : ℕ) :
    ((componentsOf G V).map (weightedEdges G r j)).sum ≤
      (2 * r) * (2 * V.card) ^ (j + 1) := by
  obtain ⟨hc,hd,hu⟩ := componentsOf_spec G V
  have hb := aggregate hr j (2 * r) (weightedEdges G r j) _ hd
    (fun C hm => component_edges G hr (hasOreOn_mono_vertices (hc C hm).1 ho) j)
  rw [hu] at hb
  exact hb

end KKMS.ComponentVolumes
