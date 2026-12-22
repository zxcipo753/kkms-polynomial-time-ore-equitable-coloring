module

public import KKMS.LinearDecision
public import KKMS.FixedSchedule

@[expose] public section

namespace KKMS.FixedPalette

open SimpleGraph Finset

variable {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma ore (hd : G.maxDegree ≤ r) : HasOreDegreeLe G (2 * r) := by
  intro u v _
  rw [two_mul]
  exact Nat.add_le_add ((G.degree_le_maxDegree u).trans hd) ((G.degree_le_maxDegree v).trans hd)

/-- Under the maximum degree promise the two shores of an exceptional
biclique must both have order r. This includes disconnected inputs. -/
theorem balanced_exception (hd : G.maxDegree ≤ r) (C : G.ConnectedComponent) :
    IsOddShoreBiclique G r C ↔
      Odd r ∧ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin r) (Fin r)) := by
  classical
  have hdeg (v : C.supp) : (G.induce C.supp).degree v ≤ r := by
    apply le_trans _ ((G.degree_le_maxDegree v.val).trans hd)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    let row := (G.induce C.supp).neighborFinset v
    have hi : Set.InjOn (fun x : C.supp => x.val) (row : Set C.supp) :=
      fun _ _ _ _ he => Subtype.ext he
    rw [← card_image_of_injOn hi]
    apply card_le_card
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [SimpleGraph.mem_neighborFinset]
    exact ((G.induce C.supp).mem_neighborFinset v x).mp hx
  constructor
  · rintro ⟨m, ho, hm, hlt, ⟨e⟩⟩
    have hL : 2 * r - m ≤ r := by
      let v := e.symm (.inl ⟨0, hm⟩)
      have h := (e.degree_eq v).symm
      rw [RelIso.apply_symm_apply, completeBipartiteGraph_degree_inl] at h
      exact h.ge.trans (hdeg v)
    have hR : m ≤ r := by
      let v := e.symm (.inr ⟨0, by omega⟩)
      have h := (e.degree_eq v).symm
      rw [RelIso.apply_symm_apply, completeBipartiteGraph_degree_inr] at h
      exact h.ge.trans (hdeg v)
    have heq : m = r := by omega
    subst m
    exact ⟨ho, by rw [show 2 * r - r = r by omega] at e; exact ⟨e⟩⟩
  · rintro ⟨ho, he⟩
    have hr : 1 ≤ r := by obtain ⟨k, hk⟩ := ho; omega
    refine ⟨r, ho, hr, by omega, ?_⟩
    rw [show 2 * r - r = r by omega]
    exact he

theorem theorem1_8_fixedDecision : SpecGate.Theorem1_8_FixedDecisionStmt := by
  refine ⟨Linear.decision, ?_⟩
  intro n r hn hr H _ hd
  have ht := Linear.decision_spec n r hn hr H (ore H hd)
  exact ⟨ht.1, ht.2.1, ht.2.2, balanced_exception H hd⟩

/-- Direct labeling uses no palette-indexed array. -/
theorem direct {m k : ℕ} (hm : m ≤ k) (H : SimpleGraph (Fin m)) :
    IsEquitableColoring H k (Fin.castLE hm) :=
  direct_coloring_equitable hm H

end KKMS.FixedPalette
