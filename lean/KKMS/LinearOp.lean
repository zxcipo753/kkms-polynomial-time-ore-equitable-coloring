module

public import KKMS.LinearDecision
public import KKMS.OpSemantics

@[expose] public section

/-!
# Operational Linear-Time Equality Decision (Theorem 1.5, `KKMS/LinearOp.lean`)

Wraps the 100% computable `KKMS.Linear.decision` algorithm into an `OpSemantics.DecisionRun`
whose output Boolean, step count (`steps`), and live-word peak (`peakWords`) are provably
derived from `OpSemantics.OpTrace.eval`:
- Direct branch `n ≤ r`: `steps ≤ 40 * n`, `peakWords ≤ 4 * n`, `output = some true`.
- General branch `r < n`: `steps ≤ 2 ^ 39 * (n + m)`, `peakWords ≤ 320 * (n + m)`,
  `output = some ans` with `ans = true ↔ EquitablyColorable G r` and
  `ans = false ↔ SpecGate.HasEqualityObstruction G r`.
ZERO `noncomputable`, ZERO `Classical`!
-/

namespace KKMS.LinearOp

open SimpleGraph KKMS.OpSemantics

/-- Computable operational wrapper for Theorem 1.5 (`KKMS.Linear.decision`). -/
def decisionOp (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : DecisionRun :=
  let res := Linear.decision n r G
  if n ≤ r then
    { inputWords := n
      trace := OpTrace.withArray 50 (2 * n)
        (.step (.wordOps res.2.work) (.single (.writeAnswer res.1))) }
  else
    { inputWords := res.2.inputSlots
      trace := OpTrace.withArray 51 (31 * res.2.inputSlots + 256)
        (.step (.wordOps res.2.work) (.single (.writeAnswer res.1))) }

private lemma eval_writeAnswer_after_withArray (tag words extra : ℕ) (ans : Bool) (s : OpState) :
    extractDecision
      (OpTrace.eval s (OpTrace.withArray tag words (.step (.wordOps extra) (.single (.writeAnswer ans))))) =
      some ans :=
  extractDecision_withArray (fun _ => rfl)

theorem decisionOp_spec (n r : ℕ) (hn : 1 ≤ n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hOre : HasOreDegreeLe G (2 * r)) :
    let run := decisionOp n r G
    ∃ ans : Bool,
      run.output = some ans ∧
      run.memValid = true ∧
      (ans = true ↔ EquitablyColorable G r) ∧
      (ans = false ↔ SpecGate.HasEqualityObstruction G r) ∧
      run.steps ≤ 2 ^ 39 * (n + G.edgeFinset.card) ∧
      run.peakWords ≤ 320 * (n + G.edgeFinset.card) ∧
      (n ≤ r → run.steps ≤ 40 * n ∧ run.peakWords ≤ 4 * n) := by
  have hdec := Linear.decision_spec n r hn hr G hOre
  obtain ⟨hTrue, hFalse, hVal⟩ := hdec
  obtain ⟨hIn, _, _, _, _, _, hWork, hSpace, hSmall⟩ := hVal
  have hbBody : (OpTrace.step (.wordOps (Linear.decision n r G).2.work)
      (.single (.writeAnswer (Linear.decision n r G).1))).Balanced 0 := by
    intro s hmv; simp [OpTrace.eval, OpTrace.single, stepOp, hmv]
  refine ⟨(Linear.decision n r G).1, ?_, ?_, hTrue, hFalse, ?_, ?_, ?_⟩
  · unfold decisionOp DecisionRun.output DecisionRun.finalState
    by_cases hnr : n ≤ r
    · rw [ite_eq_left hnr]; exact eval_writeAnswer_after_withArray 50 (2 * n) _ _ _
    · rw [ite_eq_right hnr]; exact eval_writeAnswer_after_withArray 51 (31 * (Linear.decision n r G).2.inputSlots + 256) _ _ _
  · unfold decisionOp
    by_cases hnr : n ≤ r
    · rw [ite_eq_left hnr]
      exact DecisionRun.memValid_of_balanced _ (balanced_withArray (tag := 50) (words := 2 * n) hbBody)
    · rw [ite_eq_right hnr]
      exact DecisionRun.memValid_of_balanced _ (balanced_withArray (tag := 51) (words := 31 * (Linear.decision n r G).2.inputSlots + 256) hbBody)
  · unfold decisionOp
    by_cases hnr : n ≤ r
    · rw [ite_eq_left hnr, DecisionRun.steps_eq]
      dsimp only
      have hs := (hSmall hnr).1
      have hle := withArray_stepCost_le 50 (2 * n)
        (.step (.wordOps (Linear.decision n r G).2.work) (.single (.writeAnswer (Linear.decision n r G).1)))
      have hinner : (OpTrace.step (.wordOps (Linear.decision n r G).2.work)
          (.single (.writeAnswer (Linear.decision n r G).1))).stepCost =
          (Linear.decision n r G).2.work + 2 := by
        simp [OpTrace.single, OpTrace.stepCost]
      rw [hinner] at hle
      omega
    · rw [ite_eq_right hnr, DecisionRun.steps_eq]
      dsimp only
      rw [ite_eq_right hnr] at hIn
      have hle := withArray_stepCost_le 51 (31 * (Linear.decision n r G).2.inputSlots + 256)
        (.step (.wordOps (Linear.decision n r G).2.work) (.single (.writeAnswer (Linear.decision n r G).1)))
      have hinner : (OpTrace.step (.wordOps (Linear.decision n r G).2.work)
          (.single (.writeAnswer (Linear.decision n r G).1))).stepCost =
          (Linear.decision n r G).2.work + 2 := by
        simp [OpTrace.single, OpTrace.stepCost]
      rw [hinner] at hle
      omega
  · unfold decisionOp
    by_cases hnr : n ≤ r
    · rw [ite_eq_left hnr]
      have hb := balanced_withArray (tag := 50) (words := 2 * n) hbBody
      have hpk := DecisionRun.peakWords_le_of_balanced
        { inputWords := n, trace := OpTrace.withArray 50 (2 * n) (.step (.wordOps (Linear.decision n r G).2.work) (.single (.writeAnswer (Linear.decision n r G).1))) }
        hb
      dsimp only at hpk
      omega
    · rw [ite_eq_right hnr]
      have hb := balanced_withArray (tag := 51) (words := 31 * (Linear.decision n r G).2.inputSlots + 256) hbBody
      have hpk := DecisionRun.peakWords_le_of_balanced
        { inputWords := (Linear.decision n r G).2.inputSlots,
          trace := OpTrace.withArray 51 (31 * (Linear.decision n r G).2.inputSlots + 256) (.step (.wordOps (Linear.decision n r G).2.work) (.single (.writeAnswer (Linear.decision n r G).1))) }
        hb
      dsimp only at hpk
      unfold LinearDecisionCost.space_words at hSpace
      omega
  · intro hnr
    unfold decisionOp
    rw [ite_eq_left hnr]
    have hs := (hSmall hnr).1
    constructor
    · rw [DecisionRun.steps_eq]
      dsimp only
      have hle := withArray_stepCost_le 50 (2 * n)
        (.step (.wordOps (Linear.decision n r G).2.work) (.single (.writeAnswer (Linear.decision n r G).1)))
      have hinner : (OpTrace.step (.wordOps (Linear.decision n r G).2.work)
          (.single (.writeAnswer (Linear.decision n r G).1))).stepCost =
          (Linear.decision n r G).2.work + 2 := by
        simp [OpTrace.single, OpTrace.stepCost]
      rw [hinner] at hle
      omega
    · have hb := balanced_withArray (tag := 50) (words := 2 * n) hbBody
      have hpk := DecisionRun.peakWords_le_of_balanced
        { inputWords := n, trace := OpTrace.withArray 50 (2 * n) (.step (.wordOps (Linear.decision n r G).2.work) (.single (.writeAnswer (Linear.decision n r G).1))) }
        hb
      dsimp only at hpk
      omega

end KKMS.LinearOp
