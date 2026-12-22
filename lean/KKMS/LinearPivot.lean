module

public import KKMS.CompactPadding
public import KKMS.ImbalanceRegular

@[expose] public section

/-! Live pivots for Section 6. No table of all clique candidates is constructed.
One unsuccessful pivot aborts the scan. -/

namespace KKMS.Linear

open SimpleGraph Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Reapply the original pair bound on just the closed live neighborhood.
The two calls have the very same neighbor list, even when the ambient graph is large. -/
lemma local_probes {V : Finset (Fin n)} {v : Fin n} {r : ℕ}
    (hr : 3 ≤ r) (hv : v ∈ V) (hd : degIn G V v ≤ r)
    (hf : ∀ Q ⊆ V, Q.card = r + 1 → ¬ IsCliqueIn G Q) :
    (cliquesAtVertex G V r v).2 ≤ r ^ 2 := by
  let W := insert v (nbrsIn G V v)
  have hw : W ⊆ V := insert_subset hv (fun _ h => ((mem_nbrsIn G).mp h).1)
  have he : nbrsIn G W v = nbrsIn G V v := by
    ext x
    constructor
    · intro hx
      have ⟨h1, h2⟩ := (mem_nbrsIn G).mp hx
      exact (mem_nbrsIn G).mpr ⟨hw h1, h2⟩
    · intro hx
      exact (mem_nbrsIn G).mpr ⟨mem_insert_of_mem hx, ((mem_nbrsIn G).mp hx).2⟩
  have same : cliquesAtVertex G V r v = cliquesAtVertex G W r v := by
    unfold cliquesAtVertex
    rw [he]
  have hk : ∀ Q ⊆ W, Q.card = r + 1 → ¬ IsCliqueIn G Q :=
    fun Q h => hf Q (Subset.trans h hw)
  have hs := cliquesAtVertex_spec G (by omega : 2 ≤ r) hk
    (show v ∈ W from mem_insert_self _ _) ((degIn_mono G hw v).trans hd)
  have hwc : W.card ≤ r + 1 := by
    have hnot : v ∉ nbrsIn G V v := fun h => G.loopless.irrefl v ((mem_nbrsIn G).mp h).2
    rw [show W = insert v (nbrsIn G V v) from rfl, card_insert_of_notMem hnot]
    exact Nat.succ_le_succ hd
  have hmul : W.card * (W.card - 1) ≤ (r + 1) * r :=
    Nat.mul_le_mul hwc (by omega)
  have hsq : (r + 1) * r ≤ 2 * r ^ 2 := by
    calc (r + 1) * r ≤ (2 * r) * r := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring
  rw [same]
  exact hs.2.1.trans (by omega)

structure Pivots where
  ok : Bool
  squares : ℕ
  probes : ℕ

def pivots (r : ℕ) : List (Fin n) → Finset (Fin n) → Pivots
  | [], _ => ⟨true, 0, 0⟩
  | v :: rest, V =>
    if v ∈ V then
      let hit := cliquesAtVertex G V r v
      match hit.1.filter (fun Q => decide (v ∈ Q)) with
      | [] => ⟨false, r ^ 2, hit.2⟩
      | Q :: _ =>
        let tail := pivots r rest (V \ Q)
        ⟨tail.ok, r ^ 2 + tail.squares, hit.2 + tail.probes⟩
    else pivots r rest V

def Exhausted (V : Finset (Fin n)) (r : ℕ) : Prop :=
  ∀ T ∈ templatesFor r, ∀ H ⊆ V, ¬ IsInducedCopy G T H

omit [DecidableRel G.Adj] in
lemma empty_decomp (r : ℕ) : HasBasicDecomp G ∅ r :=
  ⟨[], by simp, rfl, by simp⟩

omit [DecidableRel G.Adj] in
lemma covered_clique {V : Finset (Fin n)} {r : ℕ}
    (h : HasBasicDecomp G V r) (ht : Exhausted G V r) {v : Fin n} (hv : v ∈ V) :
    ∃ Q ⊆ V, v ∈ Q ∧ Q.card = r ∧ IsCliqueIn G Q := by
  obtain ⟨ps, _, hc, ha⟩ := h
  obtain ⟨Q, hQ, hvQ⟩ := mem_decomp_exists_part hc hv
  have hs := part_subset_of_cov hc hQ
  rcases ha Q hQ with hcl | ⟨T, hT, hcopy⟩
  · exact ⟨Q, hs, hvQ, hcl⟩
  · exact (ht T hT Q hs hcopy).elim

lemma delete_iff {V Q : Finset (Fin n)} {r : ℕ} (hr : 3 ≤ r)
    (hd : ∀ v ∈ V, degIn G V v ≤ r) (ht : Exhausted G V r)
    (hQ : Q ⊆ V) (hc : Q.card = r) (hcl : IsCliqueIn G Q) :
    HasBasicDecomp G V r ↔ HasBasicDecomp G (V \ Q) r := by
  refine ⟨?_, hasBasicDecomp_of_insert_part G hQ (Or.inl ⟨hc, hcl⟩)⟩
  rintro ⟨ps, hp, hcov, ha⟩
  obtain ⟨P, hm, he⟩ := clique_is_whole_part_when_no_template G hr hd hp hcov ha ht hQ hc hcl
  rw [he]
  exact hasBasicDecomp_sdiff_part G hp hcov ha hm

set_option maxHeartbeats 800000 in
theorem pivots_spec {r : ℕ} (hr : 3 ≤ r) (vs : List (Fin n)) (V : Finset (Fin n))
    (hvs : ∀ x ∈ V, x ∈ vs)
    (hd : ∀ v ∈ V, degIn G V v ≤ r)
    (hf : ∀ Q ⊆ V, Q.card = r + 1 → ¬ IsCliqueIn G Q)
    (ht : Exhausted G V r) :
    let c := pivots G r vs V
    (c.ok = true ↔ HasBasicDecomp G V r) ∧
    c.probes ≤ c.squares ∧ c.squares ≤ r * V.card + r ^ 2 := by
  induction vs generalizing V with
  | nil =>
    have he : V = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by
      have := hvs x hx
      cases this)
    subst V
    exact ⟨iff_of_true rfl (empty_decomp G r), le_rfl, Nat.zero_le _⟩
  | cons v vs ih =>
    by_cases hv : v ∈ V
    · have hp := local_probes G hr hv (hd v hv) hf
      have hs := cliquesAtVertex_spec G (by omega : 2 ≤ r) hf hv (hd v hv)
      simp only [pivots, ite_eq_left hv]
      cases he : (cliquesAtVertex G V r v).1.filter (fun Q => decide (v ∈ Q)) with
      | nil =>
        refine ⟨⟨(fun h => by cases h), fun h => ?_⟩, hp, Nat.le_add_left _ _⟩
        obtain ⟨Q, hQ, hvQ, hc, hcl⟩ := covered_clique G h ht hv
        have hm : Q ∈ (cliquesAtVertex G V r v).1.filter (fun U => decide (v ∈ U)) :=
          List.mem_filter.mpr ⟨hs.2.2.2 Q hQ hvQ hc hcl, decide_eq_true hvQ⟩
        rw [he] at hm
        cases hm
      | cons Q tail =>
        have hm : Q ∈ (cliquesAtVertex G V r v).1.filter (fun U => decide (v ∈ U)) := by
          rw [he]; exact List.mem_cons_self
        obtain ⟨hmem, hh⟩ := List.mem_filter.mp hm
        have hvQ : v ∈ Q := of_decide_eq_true hh
        obtain ⟨hQ, hc, hcl⟩ := hs.2.2.1 Q hmem
        have sub : V \ Q ⊆ V := sdiff_subset
        have hrest : ∀ x ∈ V \ Q, x ∈ vs := by
          intro x hx
          rcases List.mem_cons.mp (hvs x (sub hx)) with rfl | h
          · exact ((mem_sdiff.mp hx).2 hvQ).elim
          · exact h
        have hrec := ih (V \ Q) hrest
          (fun x hx => (degIn_mono G sub x).trans (hd x (sub hx)))
          (fun P hP => hf P (Subset.trans hP sub))
          (fun T hT H hH => ht T hT H (Subset.trans hH sub))
        have hsize : (V \ Q).card + r = V.card := by
          have hle := Finset.card_le_card hQ
          rw [card_sdiff_of_subset hQ, ← hc, Nat.sub_add_cancel hle]
        have hmuls : r * ((V \ Q).card + r) = r * V.card := congrArg (fun a => r * a) hsize
        rw [Nat.mul_add, ← sq] at hmuls
        refine ⟨hrec.1.trans (delete_iff G hr hd ht hQ hc hcl).symm,
          Nat.add_le_add hp hrec.2.1, ?_⟩
        change r ^ 2 + (pivots G r vs (V \ Q)).squares ≤ _
        have hcost := hrec.2.2
        omega
    · simp only [pivots, ite_eq_right hv]
      apply ih V _ hd hf ht
      intro x hx
      exact (List.mem_cons.mp (hvs x hx)).resolve_left (fun e => hv (e ▸ hx))

/-- The minimum-degree pretest pays for the single possible failed call even when
it follows many successful calls. -/
def finish (r : ℕ) (V : Finset (Fin n)) : Pivots :=
  if V = ∅ then ⟨true, 0, 0⟩
  else if ∀ x ∈ V, r - 1 ≤ degIn G V x then
    pivots G r (univ.sort (· ≤ ·)) V
  else ⟨false, 0, 0⟩

theorem finish_spec {V : Finset (Fin n)} {r : ℕ} (hr : 3 ≤ r)
    (hd : ∀ v ∈ V, degIn G V v ≤ r)
    (hf : ∀ Q ⊆ V, Q.card = r + 1 → ¬ IsCliqueIn G Q)
    (ht : Exhausted G V r) :
    let c := finish G r V
    (c.ok = true ↔ HasBasicDecomp G V r) ∧
    c.probes ≤ c.squares ∧ c.squares ≤ 4 * rowVolume G := by
  unfold finish
  by_cases he : V = ∅
  · subst V
    rw [ite_eq_left rfl]
    exact ⟨iff_of_true rfl (empty_decomp G r), le_rfl, Nat.zero_le _⟩
  rw [ite_eq_right he]
  by_cases hm : ∀ x ∈ V, r - 1 ≤ degIn G V x
  · rw [ite_eq_left hm]
    have hs := pivots_spec G hr (univ.sort (· ≤ ·)) V
      (fun x _ => (Finset.mem_sort (· ≤ ·)).mpr (mem_univ x)) hd hf ht
    have hsum : V.card * (r - 1) ≤ rowVolume G := by
      calc V.card * (r - 1) = ∑ _x ∈ V, (r - 1) := by rw [sum_const, smul_eq_mul]
           _ ≤ ∑ x ∈ V, G.degree x := Finset.sum_le_sum (fun x hx =>
             (hm x hx).trans ((degIn_mono G (subset_univ V) x).trans (degIn_univ G x).le))
           _ ≤ rowVolume G := Finset.sum_le_sum_of_subset (subset_univ V)
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hrow : nbrsIn G V x ⊆ V.erase x := by
      intro y hy
      obtain ⟨hyV, hxy⟩ := (mem_nbrsIn G).mp hy
      exact mem_erase.mpr ⟨fun h => G.loopless.irrefl x (h ▸ hxy), hyV⟩
    have hsize : r ≤ V.card := by
      have h := (hm x hx).trans (card_le_card hrow)
      rw [card_erase_of_mem hx] at h
      omega
    refine ⟨hs.1, hs.2.1, hs.2.2.trans ?_⟩
    calc r * V.card + r ^ 2 ≤ r * V.card + r * V.card :=
           Nat.add_le_add_left (by rw [sq]; exact Nat.mul_le_mul_left _ hsize) _
         _ ≤ 2 * (2 * (r - 1)) * V.card := by
           rw [← two_mul, ← Nat.mul_assoc]
           exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
         _ = 4 * (V.card * (r - 1)) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ hsum
  · rw [ite_eq_right hm]
    refine ⟨⟨(fun h => by cases h), fun h => ?_⟩, le_rfl, Nat.zero_le _⟩
    apply False.elim
    apply hm
    intro x hx
    obtain ⟨Q, hQ, hxQ, hc, hcl⟩ := covered_clique G h ht hx
    exact (basicPart_min_deg G (r := r) (Or.inl ⟨hc, hcl⟩) x hxQ).trans (degIn_mono G hQ x)

end KKMS.Linear
