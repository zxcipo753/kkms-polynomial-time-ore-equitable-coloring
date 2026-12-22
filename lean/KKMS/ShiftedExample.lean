module

public import KKMS.LimitExample

@[expose] public section

namespace KKMS

open SpecGate

private lemma row_card (v : Fin 12) : limitExampleGraph.degree v =
    (Finset.univ.filter (fun u : Fin 12 => limitExampleAdj v u = true)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

set_option maxHeartbeats 800000 in
/-- Check the precise partition and the threshold edge displayed in Proposition 8.10. -/
theorem proposition8_10_limitExample : SpecGate.Proposition8_10_LimitExampleStmt := by
  refine ⟨proposition7_10_limitExample, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · unfold IsProperColoring
      decide
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · rw [row_card]
    decide
  · rw [row_card]
    decide

end KKMS
