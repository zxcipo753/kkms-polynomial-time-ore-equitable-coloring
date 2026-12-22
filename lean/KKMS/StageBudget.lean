module

public import KKMS.StageDriver

@[expose] public section

namespace KKMS.StageSearch

open SimpleGraph Finset Imbalance ImbalanceRegular

variable {n r : ℕ}

/-- This test is also used when n = r. The degree and saturation tests
still matter for compensation, even though coloring is direct there. -/
theorem initial (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 3 ≤ r) (ho : HasOreOn G univ (2 * r))
    (hf : ∀ Q ⊆ univ, Q.card = r + 1 → ¬ IsCliqueIn G Q) :
    let t := Linear.rigidity G univ r 0
    (t.1 = true ↔ IsRigidOn G univ r) ∧ t.2.images ≤ 2 ^ 30 * n := by
  have hi := isRigidOn_iff_hasBasicDecomp G hr ho hf
  unfold Linear.rigidity
  by_cases hd : ∀ v ∈ univ, degIn G univ v ≤ r
  · simp only [ite_eq_left hd]
    have ht := removeAllTemplates_spec G hr hd
    have hsub := ht.1
    have hp := Linear.finish_spec G hr
      (fun x hx => (degIn_mono G hsub x).trans (hd x (hsub hx)))
      (fun Q h => hf Q (Subset.trans h hsub)) ht.2.2.2.2
    have hsize : (univ : Finset (Fin n)).card ≤ n := by simp
    exact ⟨hp.1.trans (ht.2.2.2.1.symm.trans
      (Iff.intro (fun h => hi.mpr ⟨hd, h⟩) (fun h => (hi.mp h).2))),
      ht.2.1.trans (Nat.mul_le_mul (by decide : 6 * (2 * 5 ^ 11 - 2) ≤ 2 ^ 30) hsize)⟩
  · simp only [ite_eq_right hd]
    exact ⟨⟨(fun h => by cases h), fun h => (hd (hi.mp h).1).elim⟩, Nat.zero_le _⟩

theorem budget (hn : 1 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n)
    (c : CompensationBudget) (hd : r * c.descents ≤ n)
    (ht : c.rigidityTests ≤ 25 * c.descents + 1)
    (hp : c.templateTrials ≤ c.rigidityTests * (2 ^ 30 * n))
    (hs : c.switchStates ≤ stateBound n)
    (hm : c.matchingProbes ≤ c.descents * (2 * r ^ 2))
    (hcy : c.cycleWork ≤ cycleFactor * n ^ 2)
    (hsq : c.squareTests ≤ (c.descents + 1) * (1365 * n))
    (hport : c.portRecolorings ≤ c.descents) : c.Valid n r := by
  have hle : c.descents ≤ n :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < r)).trans hd
  have hn2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right n hn
  have ht' : c.tables n r ≤ 28 * n ^ 2 := by
    unfold CompensationBudget.tables
    have h : (c.descents + 1 + c.rigidityTests) * r ≤ 28 * n := by
      have h1 := Nat.mul_le_mul_right r ht
      rw [add_mul, one_mul, mul_assoc, mul_comm c.descents r] at h1
      rw [add_mul, add_mul, one_mul, mul_comm c.descents r]
      omega
    calc _ = ((c.descents + 1 + c.rigidityTests) * r) * n := by ring
         _ ≤ 28 * n * n := Nat.mul_le_mul_right _ h
         _ = _ := by ring
  have hp' : c.templateTrials ≤ (26 * 2 ^ 30) * n ^ 2 := by
    have h₁ : c.rigidityTests ≤ 26 * n := by omega
    calc _ ≤ c.rigidityTests * (2 ^ 30 * n) := hp
         _ ≤ 26 * n * (2 ^ 30 * n) := Nat.mul_le_mul_right _ h₁
         _ = _ := by ring
  have hs' : c.switchStates ≤ (2 + (1 + (6 ^ 7) ^ 2) ^ 3) * n ^ 2 := by
    let B : ℕ := (1 + (6 ^ 7) ^ 2) ^ 3
    calc c.switchStates ≤ 1 + n ^ 2 + n * B := hs
         _ ≤ 2 * n ^ 2 + n ^ 2 * B :=
           Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hn2)
         _ = (2 + B) * n ^ 2 := by ring

  have hm' : c.matchingProbes ≤ 2 * n ^ 2 := by
    calc _ ≤ c.descents * (2 * r ^ 2) := hm
         _ = 2 * ((r * c.descents) * r) := by ring
         _ ≤ 2 * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hd hrn)
         _ = _ := by rw [sq]
  have hsq' : c.squareTests ≤ 2730 * n ^ 2 := by
    calc _ ≤ (c.descents + 1) * (1365 * n) := hsq
         _ ≤ (2 * n) * (1365 * n) := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring
  have hport' : c.portWrites n ≤ 6 * n ^ 2 := by
    calc _ ≤ n * (6*n) := Nat.mul_le_mul (hport.trans hle) (by omega : 4*n+2 ≤ 6*n)
         _ = _ := by ring
  refine ⟨hd, ht, hp, hs, ht', hp', hs', hm, hm', hcy, hsq, hport, hsq', hport', ?_, ?_⟩
  · unfold CompensationBudget.work CompensationBudget.factor
    calc _ ≤ 28 * n ^ 2 + (26 * 2 ^ 30) * n ^ 2 + (2 + (1 + (6 ^ 7) ^ 2) ^ 3) * n ^ 2 +
              2 * n ^ 2 + cycleFactor * n ^ 2 + 2730 * n ^ 2 + 6 * n ^ 2 :=
               Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
                 (Nat.add_le_add (Nat.add_le_add ht' hp') hs') hm') hcy) hsq') hport'
         _ = _ := by ring
  · have hnr : n * r ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ hrn
    have hr2 := Nat.pow_le_pow_left hrn 2
    unfold CompensationBudget.words
    rw [add_mul, mul_assoc 2 r c.descents]
    omega

def solve (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin r) :
    Option (Fin n → Fin r) × CompensationBudget :=
  let t := Linear.rigidity G univ r 0
  if t.1 then (none, ⟨0, 1, t.2.images, 0, 0, 0, 0, 0⟩)
  else
    let out := descend G univ r n f
    (out.1, ⟨out.2.descents, out.2.rigidityCalls + 1,
      out.2.templateTrials + t.2.images, out.2.switchStates, out.2.matchingProbes,
      out.2.cycleWork, out.2.squareTests, out.2.portRecolorings⟩)

set_option maxHeartbeats 600000 in
theorem solve_spec (hn : 1 ≤ n) (hr : 3 ≤ r) (hdiv : r ∣ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin r)
    (ho : HasOreDegreeLe G (2 * r)) (he : IsEqualColoring G r f) :
    let res := solve G f
    (res.1 = none ↔ IsRigid G r) ∧
    (∀ c, res.1 = some c → IsNearColoring G r c) ∧ res.2.Valid n r := by
  have hrn := Nat.le_of_dvd hn hdiv
  have hu := (hasOreOn_univ_iff G _).mpr ho
  have heq := (isEqualOn_univ_iff G r f).mpr he
  have hfree := kFree_succ_of_properOn G heq.1
  have ht := initial G hr hu hfree
  have hi := ht.1.trans (isRigidOn_univ_iff G r)
  dsimp only [solve]
  by_cases hh : (Linear.rigidity G univ r 0).1 = true
  · rw [ite_eq_left hh]
    refine ⟨iff_of_true rfl (hi.mp hh), (fun _ h => by cases h), ?_⟩
    apply budget hn hr hrn
    · exact Nat.zero_le _
    · exact le_rfl
    · dsimp only
      rw [one_mul]
      exact ht.2
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact le_rfl
  rw [ite_eq_right hh]
  have hnot := mt (ht.1.mpr ∘ (isRigidOn_iff_hasBasicDecomp G hr hu hfree).mpr) hh
  obtain ⟨s, hs⟩ := hdiv
  have hc : (univ : Finset (Fin n)).card = n := by simp
  have h := descend_spec n G univ r s f hc.le hr (hc.trans hs) hu heq hnot
  obtain ⟨g, hg, hnear⟩ := h.1
  refine ⟨iff_of_false ?_ (mt hi.mpr hh), ?_, ?_⟩
  · change (descend G univ r n f).1 ≠ none
    rw [hg]
    exact Option.some_ne_none _
  · intro c hres
    have e : g = c := Option.some.inj (hg.symm.trans hres)
    subst c
    exact (isNearOn_univ_iff G r g).mp hnear
  · apply budget hn hr hrn
    · exact (Nat.mul_le_mul_left r h.2.1).trans hs.ge
    · exact Nat.add_le_add_right h.2.2.2.2.1 _
    · let out := descend G univ r n f
      have htr : out.2.templateTrials ≤ out.2.rigidityCalls * (2 ^ 30 * n) :=
        h.2.2.2.2.2.1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (by decide : 6 * (2 * 5 ^ 11 - 2) ≤ 2 ^ 30) hc.le))
      change out.2.templateTrials + (Linear.rigidity G univ r 0).2.images ≤
        (out.2.rigidityCalls + 1) * (2 ^ 30 * n)
      rw [Nat.succ_mul]
      exact Nat.add_le_add htr ht.2
    · exact h.2.2.2.2.2.2.1.trans (state_mono hc.le)
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2
    · exact h.2.2.2.1

theorem theorem1_6_compensationSearch : SpecGate.Theorem1_6_CompensationSearchStmt :=
  ⟨fun _ _ G _ f => solve G f, by
    intro n r hn hr hdiv G _ f ho he
    have h := solve_spec hn hr hdiv G f ho he
    have hb := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨h.1, h.2.1, h.2.2, hb⟩⟩

end KKMS.StageSearch
