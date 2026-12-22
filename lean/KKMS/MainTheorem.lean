module

public import KKMS.SpecGate
public import KKMS.Basic
public import KKMS.StrictAlgorithm
public import KKMS.LimitExample
public import KKMS.ImbalanceRegular
public import KKMS.EqualityDecision

public import KKMS.FastCorollaries
public import KKMS.LinearDecision
public import KKMS.Compensation
public import KKMS.ChainGate
public import KKMS.FixedPalette
public import KKMS.LocalSearch
public import KKMS.ShortInspection
public import KKMS.PortTrials
public import KKMS.ComponentReport
public import KKMS.StageBudget
public import KKMS.PhaseResults
public import KKMS.ComponentVolumes
public import KKMS.InsertionDepth
public import KKMS.ShiftedExample
public import KKMS.StrictRAM
public import KKMS.CompensationRAM
public import KKMS.SpecGateV4
public import KKMS.StrictOp
public import KKMS.DigraphOp
public import KKMS.LinearOp
public import KKMS.CompensationLinear
public import KKMS.LinearPairAndHole
public import KKMS.Section10
public import KKMS.Section8Theorem
public import KKMS.FixedMain

@[expose] public section

/-!
# KKMS main results

The original theorem names are preserved. All statements follow the numbering of
Fast Equitable Coloring under the Strict Ore Bound and Algorithms at Equality (v4.0.0/v4.1.0).
The bundle uses the unconditional `KKOre` bridge (zero external mathematical hypotheses) and
closes every headline theorem, corollary, proposition, and algorithmic lemma (Theorems 1.1,
1.5–1.9 + Edge Corollary, Corollaries 1.2–1.3 with verified `ValidReorderSeq`, Propositions
1.4 & 8.10, Generalized Lemmas 8.1 & 8.5, Lemma 10.1, and Lemma 10.2 with verified
≤ 3-shift path `ValidShiftSeq` & displacement bound) with exact `rfl` proposition readbacks
and 20/20 genuinely computable solvers (`Lean.isNoncomputable == false`).

**Modeling scope**: The Lean development formally verifies mathematical correctness of all
computable functional solvers together with their memory-valid (`memValid = true`) structured
accounting traces (`OpTrace` / `CallTree`) and abstract recurrence bounds. Correspondence
between those abstract charges and an imperative adjacency-list word-RAM implementation is
established by the analysis in the manuscript text.
-/

namespace KKMS.MainTheorem

open SimpleGraph hiding EquitablyColorable
open KKMS.SpecGate
open KKMS.OpSemantics

/-- **Theorem 1.1 (`thm:main`)**: Deterministic `O(n^3)`-time (`StrictCost.Valid n`, uniformly
in `k`) equitable `k`-coloring under the strict Ore bound `Θ(G) ≤ 2k - 1`. -/
theorem theorem1_1_strictOre : KKMS.SpecGate.Theorem1_StrictOreStmt :=
  KKMS.theorem1_1_strictOre

/-- **Theorem 1.1 (Universe-Polymorphic Existence)** on arbitrary finite vertex types. -/
theorem theorem1_1_existence.{u} : KKMS.SpecGate.Theorem1_StrictOreExistenceStmt.{u} :=
  KKMS.theorem1_1_existence

/-- **Corollary 1.4 (`cor:cliquefactor`)**: Deterministic `O(n^3)`-time `K_s`-factor under
`d_J(u) + d_J(v) ≥ 2(n - k) - 1`. -/
theorem corollary1_4_cliqueFactor : KKMS.SpecGate.Corollary1_4_CliqueFactorStmt :=
  KKMS.corollary1_4_cliqueFactor

/-- **Corollary 1.5 (`cor:digraph`)**: Deterministic polynomial-time equitable acyclic
partition under directed Ore condition OHS 1. -/
theorem corollary1_5_digraphOHS1 : KKMS.SpecGate.Corollary1_5_DigraphOHS1Stmt :=
  KKMS.corollary1_5_digraphOHS1

/-- **Proposition 1.6 (`prop:sharp`)**: Sharpness of `Θ(G) ≤ 2k - 1` via `K_{k+1}`,
odd-shore `K_{m, 2k - m}`, and the star tree `K_{1, 2k - 1}`. -/
theorem proposition1_6_sharpness : KKMS.SpecGate.Proposition1_6_SharpnessStmt :=
  KKMS.proposition1_6_sharpness

/-- **Proposition 7.10 (`prop:example`)**: The 12-vertex `K_4`-free graph with `Δ = 4, Θ = 8`
ruling out fixed-vacancy three-class repair while admitting an equal 4-coloring. -/
theorem proposition7_10_limitExample : KKMS.SpecGate.Proposition7_10_LimitExampleStmt :=
  KKMS.proposition7_10_limitExample

/-- **Theorem 9.1 (`thm:imbalance`)**: Deterministic polynomial-time rigidity certification
(`none ↔ IsRigid G r`) or near `r`-coloring construction (`some c'`) from any equal
`r`-coloring under `Θ(G) ≤ 2r`, `r ≥ 3`. -/
theorem theorem9_1_imbalance : KKMS.SpecGate.Theorem9_1_ImbalanceStmt :=
  KKMS.ImbalanceRegular.theorem9_1_imbalance

/-- **Theorem 1.3 (`thm:equality-construct`)**: Self-contained deterministic `O(n^20)`-time
equitable `r`-coloring construction or exact negative decision across all three domains
(i) `r = 3`, (ii) `r = 4 ∧ Δ ≤ 4`, (iii) ordinary order `≤ 2r` or strict Ore `< 2r`,
with full odd-shore biclique compensation. -/
theorem theorem1_3_construction : KKMS.SpecGate.Theorem1_3_ConstructionStmt :=
  KKMS.EqualityDecision.theorem1_3_construction

/-- The historical name now has the closed decision type as well. -/
theorem theorem1_2_decision_of_kkOre : KKMS.SpecGate.Theorem1_2_DecisionStmt :=
  KKMS.EqualityDecision.theorem1_2_decision_of_kkOre

/-! ### Proposition readbacks -/

theorem theorem1_1_strictOre_rfl :
    KKMS.SpecGate.Theorem1_StrictOreStmt =
    (∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (Fin n → Fin k) × StrictCost),
    ∀ (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k),
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * k - 1) →
      let res := alg n k hn hk G
      IsEquitableColoring G k res.1 ∧
      IsEquitableColoringFloorCeil G k res.1 ∧
      res.2.Valid n) := rfl

theorem theorem1_1_existence_rfl.{u} :
    KKMS.SpecGate.Theorem1_StrictOreExistenceStmt.{u} =
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ},
    1 ≤ k →
    HasOreDegreeLe G (2 * k - 1) →
    ∃ c : V → Fin k, IsEquitableColoring G k c) := rfl

theorem corollary1_4_cliqueFactor_rfl :
    KKMS.SpecGate.Corollary1_4_CliqueFactorStmt =
    (∃ (alg : ∀ (k s : ℕ), 1 ≤ k → 1 ≤ s →
      ∀ (J : SimpleGraph (Fin (k * s))) [DecidableRel J.Adj],
      (Fin (k * s) → Fin k) × StrictCost),
    ∀ (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s),
      ∀ (J : SimpleGraph (Fin (k * s))) [DecidableRel J.Adj],
      (∀ u v : Fin (k * s), u ≠ v → ¬ J.Adj u v →
        J.degree u + J.degree v + 1 ≥ 2 * (k * s - k)) →
      let res := alg k s hk hs J
      IsCliqueFactor J k s res.1 ∧ res.2.Valid (k * s)) := rfl

theorem corollary1_5_digraphOHS1_rfl :
    KKMS.SpecGate.Corollary1_5_DigraphOHS1Stmt =
    (∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 2 ≤ k →
      ∀ (D : LooplessDigraph (Fin n)) [DecidableRel D.adj],
      (Fin n → Fin k) × ℕ × StrictCost),
    ∀ (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k),
      ∀ (D : LooplessDigraph (Fin n)) [DecidableRel D.adj],
      (∀ x y : Fin n, D.adj x y → D.mu x + D.mu y < 2 * k) →
      let res := alg n k hn hk D
      IsEquitableAcyclicPartition D k res.1 ∧
      res.2.1 ≤ n ^ 2 ∧
      res.2.2.Valid n) := rfl

theorem proposition1_6_sharpness_rfl :
    KKMS.SpecGate.Proposition1_6_SharpnessStmt =
    (∀ k : ℕ, 1 ≤ k →
    ((completeGraph (Fin (k + 1))).Connected ∧
     HasOreDegreeLe (completeGraph (Fin (k + 1))) (2 * k) ∧
     ¬ EquitablyColorable (completeGraph (Fin (k + 1))) k) ∧
    (∀ m : ℕ, Odd m → 1 ≤ m → m < 2 * k →
      (completeBipartiteGraph (Fin m) (Fin (2 * k - m))).Connected ∧
      HasOreDegreeLe (completeBipartiteGraph (Fin m) (Fin (2 * k - m))) (2 * k) ∧
      ¬ EquitablyColorable (completeBipartiteGraph (Fin m) (Fin (2 * k - m))) k) ∧
    ((completeBipartiteGraph (Fin 1) (Fin (2 * k - 1))).IsTree ∧
     Fintype.card (Fin 1 ⊕ Fin (2 * k - 1)) = 2 * k ∧
     HasOreDegreeLe (completeBipartiteGraph (Fin 1) (Fin (2 * k - 1))) (2 * k) ∧
     ¬ EquitablyColorable (completeBipartiteGraph (Fin 1) (Fin (2 * k - 1))) k)) := rfl

theorem proposition7_10_limitExample_rfl :
    KKMS.SpecGate.Proposition7_10_LimitExampleStmt =
    (limitExampleGraph.Connected ∧
  limitExampleGraph.CliqueFree 4 ∧
  limitExampleGraph.maxDegree = 4 ∧
  HasOreDegreeLe limitExampleGraph 8 ∧
  (∃ u v : Fin 12, limitExampleGraph.Adj u v ∧
    limitExampleGraph.degree u + limitExampleGraph.degree v = 8) ∧
  IsNearColoring limitExampleGraph 4 limitExampleInitColor ∧
  (∀ c : Fin 12 → Fin 4, IsEqualColoring limitExampleGraph 4 c →
    ∀ i : Fin 4, colorClass c i ≠ colorClass limitExampleInitColor 2) ∧
  (∀ c : Fin 12 → Fin 4, IsEqualColoring limitExampleGraph 4 c →
    ∀ i : Fin 4, colorClass c i ≠ colorClass limitExampleInitColor 3) ∧
  (∃ c : Fin 12 → Fin 4, IsEqualColoring limitExampleGraph 4 c)) := rfl

theorem theorem9_1_imbalance_rfl :
    KKMS.SpecGate.Theorem9_1_ImbalanceStmt =
    (∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (Fin n → Fin r) → Option (Fin n → Fin r) × EqualityCost),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (f : Fin n → Fin r),
      HasOreDegreeLe G (2 * r) →
      IsEqualColoring G r f →
      let res := alg n r G f
      (res.1 = none ↔ IsRigid G r) ∧
      (∀ c', res.1 = some c' → IsNearColoring G r c') ∧
      res.2.Valid n) := rfl

theorem theorem1_3_construction_rfl :
    KKMS.SpecGate.Theorem1_3_ConstructionStmt =
    (∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Option (Fin n → Fin r) × EqualityCost),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * r) →
      (r = 3 ∨
       (r = 4 ∧ G.maxDegree ≤ 4) ∨
       (∀ C : G.ConnectedComponent, ¬ IsExceptionalComponent G r C →
         (∃ (_ : Fintype C.supp), Fintype.card C.supp ≤ 2 * r) ∨
         (∃ (_ : Fintype C.supp) (_ : DecidableRel (G.induce C.supp).Adj),
           HasOreDegreeLe (G.induce C.supp) (2 * r - 1)))) →
      let res := alg n r G
      ((res.1).isSome ↔ EquitablyColorable G r) ∧
      (∀ c, res.1 = some c → IsEquitableColoring G r c) ∧
      res.2.Valid n) := rfl

theorem theorem1_2_decision_of_kkOre_rfl :
    KKMS.SpecGate.Theorem1_2_DecisionStmt =
    (∃ (alg : ∀ (n : ℕ) (_ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Bool × DecisionCost),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * r) →
      let res := alg n r G
      (res.1 = true ↔ EquitablyColorable G r) ∧
      (res.1 = false ↔ HasEqualityObstruction G r) ∧
      res.2.Valid n) := rfl

theorem theorem1_2_decision : KKMS.SpecGate.Theorem1_2_DecisionStmt :=
  KKMS.EqualityDecision.theorem1_2_decision

theorem theorem1_2_decision_rfl :
    KKMS.SpecGate.Theorem1_2_DecisionStmt =
    (∃ (alg : ∀ (n : ℕ) (_ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Bool × DecisionCost),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * r) →
      let res := alg n r G
      (res.1 = true ↔ EquitablyColorable G r) ∧
      (res.1 = false ↔ HasEqualityObstruction G r) ∧
      res.2.Valid n) := rfl

theorem theorem1_1_strictOreSpace : KKMS.SpecGate.Theorem1_1_StrictOreSpaceStmt :=
  KKMS.theorem1_1_strictOreSpace

theorem theorem1_1_strictOreSpace_rfl :
    KKMS.SpecGate.Theorem1_1_StrictOreSpaceStmt =
    (∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (Fin n → Fin k) × StrictSpaceCost),
    ∀ (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * k - 1) →
      let res := alg n k hn hk G
      IsEquitableColoring G k res.1 ∧ IsEquitableColoringFloorCeil G k res.1 ∧
        res.2.Valid n k G.edgeFinset.card ∧
        res.2.indexedWork n k ≤ 4800 * min k n * n ^ 2 ∧
        res.2.space_words n k ≤ 192 * (n + G.edgeFinset.card + 1) ∧
        res.2.time.pairChecks ≤ res.2.popBudget k) := rfl

theorem corollary1_2_cliqueFactorSpace : KKMS.SpecGate.Corollary1_2_CliqueFactorSpaceStmt :=
  KKMS.corollary1_2_cliqueFactorSpace

theorem corollary1_2_cliqueFactorSpace_rfl :
    KKMS.SpecGate.Corollary1_2_CliqueFactorSpaceStmt =
    (∃ (alg : ∀ (k s : ℕ), 1 ≤ k → 1 ≤ s →
      ∀ (J : SimpleGraph (Fin (k * s))) [DecidableRel J.Adj],
        (Fin (k * s) → Fin k) × StrictSpaceCost),
    ∀ (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s)
      (J : SimpleGraph (Fin (k * s))) [DecidableRel J.Adj],
      (∀ u v : Fin (k * s), u ≠ v → ¬ J.Adj u v →
        J.degree u + J.degree v + 1 ≥ 2 * (k * s - k)) →
      let n := k * s
      let res := alg k s hk hs J
      IsCliqueFactor J k s res.1 ∧ res.2.Valid n k Jᶜ.edgeFinset.card ∧
        res.2.time.paddedN = n ∧
        n ^ 2 + res.2.space_words n k ≤ 600 * n ^ 2 ∧
        n ^ 2 + res.2.indexedWork n k ≤ 4801 * k * n ^ 2) := rfl

theorem corollary1_3_digraphOHS1 : KKMS.SpecGate.Corollary1_3_DigraphOHS1Stmt :=
  KKMS.corollary1_3_digraphOHS1

theorem corollary1_3_digraphOHS1_rfl :
    KKMS.SpecGate.Corollary1_3_DigraphOHS1Stmt =
    (∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 2 ≤ k →
      ∀ (D : LooplessDigraph (Fin n)) [DecidableRel D.adj],
        (Fin n → Fin k) × ℕ × (Fin n → Fin n) × StrictSpaceCost),
    ∀ (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
      (D : LooplessDigraph (Fin n)) [DecidableRel D.adj],
      (∀ x y : Fin n, D.adj x y → D.mu x + D.mu y < 2 * k) →
      let res := alg n k hn hk D
      let ord := res.2.2.1
      let back := ∑ x : Fin n, (Finset.univ.filter
        (fun y : Fin n => D.adj x y ∧ (ord y).val < (ord x).val)).card
      IsEquitableAcyclicPartition D k res.1 ∧ Function.Injective ord ∧
        res.2.1 ≤ n ^ 2 ∧ res.2.2.2.Valid n k back) := rfl

theorem proposition1_4_sharpness : KKMS.SpecGate.Proposition1_4_SharpnessStmt :=
  KKMS.proposition1_4_sharpness

theorem proposition1_4_sharpness_rfl :
    KKMS.SpecGate.Proposition1_4_SharpnessStmt =
    (Proposition1_6_SharpnessStmt ∧
    ∀ k : ℕ, 1 ≤ k →
      AttainsOre (completeGraph (Fin (k + 1))) (2 * k) ∧
      (∀ m : ℕ, Odd m → 1 ≤ m → m < 2 * k →
        AttainsOre (completeBipartiteGraph (Fin m) (Fin (2 * k - m))) (2 * k)) ∧
      AttainsOre (completeBipartiteGraph (Fin 1) (Fin (2 * k - 1))) (2 * k)) := rfl

theorem theorem1_5_linear_decision : KKMS.SpecGate.Theorem1_5_LinearDecisionStmt :=
  KKMS.Linear.theorem1_5_linear_decision

theorem theorem1_5_linear_decision_rfl :
    KKMS.SpecGate.Theorem1_5_LinearDecisionStmt =
    (∃ (alg : ∀ (n _r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Bool × LinearDecisionCost),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * r) →
      let res := alg n r G
      (res.1 = true ↔ EquitablyColorable G r) ∧
      (res.1 = false ↔ HasEqualityObstruction G r) ∧
      res.2.Valid n r G.edgeFinset.card) := rfl

theorem proposition8_10_limitExample : KKMS.SpecGate.Proposition8_10_LimitExampleStmt :=
  KKMS.proposition8_10_limitExample

theorem proposition8_10_limitExample_rfl :
    KKMS.SpecGate.Proposition8_10_LimitExampleStmt =
    (Proposition7_10_LimitExampleStmt ∧ IsEqualColoring limitExampleGraph 4 shiftedColor ∧
  colorClass shiftedColor 0 = {0,1,6} ∧ colorClass shiftedColor 1 = {2,3,4} ∧
  colorClass shiftedColor 2 = {7,8,11} ∧ colorClass shiftedColor 3 = {5,9,10} ∧
  limitExampleGraph.Adj 0 7 ∧ limitExampleGraph.degree 0 = 4 ∧ limitExampleGraph.degree 7 = 4) := rfl

theorem theorem1_6_compensationStages : KKMS.SpecGate.Theorem1_6_CompensationStagesStmt :=
  KKMS.Compensation.theorem1_6_compensationStages

theorem theorem1_6_compensationStages_rfl :
    KKMS.SpecGate.Theorem1_6_CompensationStagesStmt =
    (∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (Fin n → Fin r) → Option (Fin n → Fin r) × EqualityCost),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r → r ∣ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin r),
      HasOreDegreeLe G (2 * r) → IsEqualColoring G r f →
      let res := alg n r G f
      (res.1 = none ↔ IsRigid G r) ∧
      (∀ c, res.1 = some c → IsNearColoring G r c) ∧
      res.2.Valid n ∧ r * res.2.descents ≤ n ∧
      (res.2.descents + 1) * (n * r) ≤ 2 * n ^ 2) := rfl

theorem theorem1_7_reductionChain : KKMS.SpecGate.Theorem1_7_ReductionChainStmt :=
  KKMS.ReductionChain.theorem1_7_reductionChain

theorem theorem1_7_reductionChain_rfl :
    KKMS.SpecGate.Theorem1_7_ReductionChainStmt =
    (∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Option (Fin n → Fin r) × EqualityCost),
    ∀ (n r : ℕ), 1 ≤ n → ∀ (hr : 3 ≤ r)
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * r) → KKMS.ReductionChain.ReachesBase G hr →
      ReductionChainResult G r (alg n r hr G)) := rfl

theorem theorem1_8_fixedDecision : KKMS.SpecGate.Theorem1_8_FixedDecisionStmt :=
  KKMS.FixedPalette.theorem1_8_fixedDecision

theorem theorem1_8_fixedDecision_rfl :
    KKMS.SpecGate.Theorem1_8_FixedDecisionStmt =
    (∃ (alg : ∀ (n _r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Bool × LinearDecisionCost),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ r →
      let res := alg n r G
      (res.1 = true ↔ EquitablyColorable G r) ∧
      (res.1 = false ↔ HasEqualityObstruction G r) ∧
      res.2.Valid n r G.edgeFinset.card ∧
      ∀ C : G.ConnectedComponent, IsOddShoreBiclique G r C ↔
        Odd r ∧ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin r) (Fin r))) := rfl

theorem theorem1_7_componentConstruction : KKMS.SpecGate.Theorem1_7_ComponentConstructionStmt :=
  KKMS.MixedConstruction.theorem1_7_componentConstruction

theorem theorem1_7_componentConstruction_rfl :
    KKMS.SpecGate.Theorem1_7_ComponentConstructionStmt =
    (∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Option (Fin n → Fin r) × EqualityCost),
    ∀ (n r : ℕ), 1 ≤ n → ∀ (hr : 3 ≤ r)
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * r) → KKMS.MixedConstruction.Supported G hr →
      ReductionChainResult G r (alg n r hr G)) := rfl

theorem theorem1_7_componentReport : KKMS.SpecGate.Theorem1_7_ComponentReportStmt :=
  KKMS.Linear.theorem1_7_componentReport

theorem theorem1_7_componentReport_rfl :
    KKMS.SpecGate.Theorem1_7_ComponentReportStmt =
    (∃ (alg : ∀ (n _r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Option (ComponentReport n)),
    ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * r) →
      (alg n r G = none ↔ IsAdmissible G r) ∧
      ∀ e, alg n r G = some e → ValidReport G r e) := rfl

theorem theorem1_6_compensationSearch : KKMS.SpecGate.Theorem1_6_CompensationSearchStmt :=
  KKMS.StageSearch.theorem1_6_compensationSearch

theorem theorem1_6_compensationSearch_rfl :
    KKMS.SpecGate.Theorem1_6_CompensationSearchStmt =
    (∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (Fin n → Fin r) → Option (Fin n → Fin r) × CompensationBudget),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r → r ∣ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin r),
      HasOreDegreeLe G (2 * r) → IsEqualColoring G r f →
      let res := alg n r G f
      (res.1 = none ↔ IsRigid G r) ∧
      (∀ c, res.1 = some c → IsNearColoring G r c) ∧ res.2.Valid n r ∧
      res.2.work n r ≤ CompensationBudget.factor * n ^ 2 ∧
      res.2.words n r ≤ 20 * n ^ 2) := rfl

theorem theorem1_7_soloFive : KKMS.SpecGate.Theorem1_7_SoloFiveStmt :=
  KKMS.PhaseResults.theorem1_7_soloFive

theorem theorem1_7_soloFive_rfl :
    KKMS.SpecGate.Theorem1_7_SoloFiveStmt =
    (∃ (alg : ∀ (n _s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Finset (Fin n) → Option (Fin n → Fin 5)),
    ∀ (n s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)),
      n = 5 * s → G.maxDegree ≤ 5 → G.CliqueFree 5 →
      S.card + 1 = s → (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
      (∀ x ∉ S, ∃ z ∈ S, G.Adj x z) →
      ∃ g, alg n s G S = some g ∧ (IsEqualColoring G 5 g ∨
        (IsNearColoring G 5 g ∧ (colorClass g 0).card + 1 = s ∧
          ∃ x, g x ≠ 0 ∧ ∀ y ∈ colorClass g 0, ¬ G.Adj x y))) := rfl

theorem theorem1_8_accessPhase : KKMS.SpecGate.Theorem1_8_AccessPhaseStmt :=
  KKMS.PhaseResults.theorem1_8_accessPhase

theorem theorem1_8_accessPhase_rfl :
    KKMS.SpecGate.Theorem1_8_AccessPhaseStmt =
    (∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (Fin n → Fin r) → Fin r → Fin r → Option (Fin n → Fin r) × Finset (Fin r)),
    ∀ (n r s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin r)
      (i j : Fin r), G.maxDegree ≤ r → IsProperColoring G r f → i ≠ j →
      (colorClass f i).card + 1 = s → (colorClass f j).card = s + 1 →
      (∀ k, k ≠ i → k ≠ j → (colorClass f k).card = s) →
      let out := alg n r G f i j
      let A := out.2
      let P := Finset.univ.filter fun x => f x ∉ A
      let b := (Finset.univ \ A).card
      i ∈ A ∧ (out.1 = none ↔ j ∉ A) ∧
      (∀ g, out.1 = some g → IsEqualColoring G r g) ∧
      (∀ k ∈ A, ∃ p : List (Fin r), p.Nodup ∧
        (∃ _h : 1 ≤ p.length, p[0] = k ∧ p[p.length - 1] = i) ∧
        ∀ (t : ℕ) (_ht : t + 1 < p.length), ∃ x, f x = p[t] ∧
          ∀ y ∈ colorClass f p[t + 1], ¬ G.Adj x y) ∧
      (out.1 = none → 1 ≤ b ∧ b < r ∧ P.card = b * s + 1 ∧ b * s + 1 ≤ r * (s - 1) ∧
        (∀ x ∈ P, (P.filter (G.Adj x)).card ≤ b) ∧
        ∀ x ∈ P, ∀ k ∈ A, ∃ y ∈ colorClass f k, G.Adj x y)) := rfl

theorem theorem1_8_contactMatching : KKMS.SpecGate.Theorem1_8_ContactMatchingStmt :=
  KKMS.PhaseResults.theorem1_8_contactMatching

theorem theorem1_8_contactMatching_rfl :
    KKMS.SpecGate.Theorem1_8_ContactMatchingStmt =
    (∃ (alg : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Finset (Fin n) → Finset (Fin n) →
        Finset (Fin n) × (Fin n → Fin n) × Finset (Fin n) × ℕ),
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D X : Finset (Fin n)),
      let out := alg n G D X
      let Y := out.1
      let m := out.2.1
      let U := out.2.2.1
      out.2.2.2 ≤ (X.card + 1)^2 ∧
      Y ⊆ X ∧ (∀ x ∈ Y, m x ∈ D ∧ G.Adj (m x) x) ∧
      Set.InjOn m (↑Y : Set (Fin n)) ∧ U ⊆ D ∧
      (X.filter (fun x => (U.filter (G.Adj x)).Nonempty)).card + (D.card - Y.card) ≤ U.card ∧
      ∀ (Z : Finset (Fin n)) (p : Fin n → Fin n), Z ⊆ X →
        (∀ x ∈ Z, p x ∈ D ∧ G.Adj (p x) x) → Set.InjOn p (↑Z : Set (Fin n)) → Z.card ≤ Y.card) := rfl

theorem theorem1_1_strictOreRAM : KKMS.SpecGate.Theorem1_1_StrictOreRAMStmt :=
  ⟨fun n k hn hk G _ => KKMS.StrictRAM.strictOreRAM n k hn hk G,
   fun n k hn hk G _ ho => KKMS.StrictRAM.strictOreRAM_spec n k hn hk G ho⟩

theorem theorem1_1_strictOreRAM_rfl :
    KKMS.SpecGate.Theorem1_1_StrictOreRAMStmt =
    (∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (Fin n → Fin k) × ℕ × ℕ),
    ∀ (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * k - 1) →
      let res := alg n k hn hk G
      IsEquitableColoring G k res.1 ∧ IsEquitableColoringFloorCeil G k res.1 ∧
        res.2.1 ≤ 400000 * min k n * n ^ 2 ∧
        res.2.2 ≤ 192 * (n + G.edgeFinset.card + 1) ∧
        (n ≤ k → res.2.1 = 2 * n ∧ res.2.2 = n + 1)) := rfl

theorem theorem1_6_compensationRAM : KKMS.SpecGate.Theorem1_6_CompensationRAMStmt :=
  ⟨fun _ _ G _ f => KKMS.CompensationRAM.compensationRAM G f,
   fun _ _ hn hr hdiv G _ f ho he =>
     let h := KKMS.CompensationRAM.compensationRAM_spec hn hr hdiv G f ho he
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩

theorem theorem1_6_compensationRAM_rfl :
    KKMS.SpecGate.Theorem1_6_CompensationRAMStmt =
    (∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (Fin n → Fin r) → Option (Fin n → Fin r) × ℕ × ℕ),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r → r ∣ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin r),
      HasOreDegreeLe G (2 * r) → IsEqualColoring G r f →
      let res := alg n r G f
      (res.1 = none ↔ IsRigid G r) ∧
      (∀ c, res.1 = some c → IsNearColoring G r c) ∧
      res.2.1 ≤ (20 * CompensationBudget.factor + 32) * n ^ 2 ∧
      res.2.2 ≤ 20 * n ^ 2) := rfl

theorem theorem1_7_fullConstruction : KKMS.SpecGate.Theorem1_7_FullConstructionStmt :=
  KKMS.Section8Theorem.theorem1_7_fullConstruction

theorem theorem1_7_fullConstruction_rfl :
    KKMS.SpecGate.Theorem1_7_FullConstructionStmt =
    (∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          Option (Fin n → Fin r) × Option (ComponentReport n) × ℕ × ℕ),
        ∀ (n r : ℕ), 1 ≤ n → ∀ (hr : 3 ≤ r)
          (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          HasOreDegreeLe G (2 * r) →
          (r = 3 ∨ r = 4 ∨ (r = 5 ∧ G.maxDegree ≤ 5) ∨ n ≤ r ∨
            (∀ C : G.ConnectedComponent, ¬ IsExceptionalComponent G r C →
              (∃ (_ : Fintype C.supp), Fintype.card C.supp ≤ 2 * r) ∨
              (∃ (_ : Fintype C.supp) (_ : DecidableRel (G.induce C.supp).Adj),
                HasOreDegreeLe (G.induce C.supp) (2 * r - 1)))) →
          let res := alg n r hr G
          (res.1.isSome ↔ EquitablyColorable G r) ∧
          (res.1 = none ↔ HasEqualityObstruction G r) ∧
          (∀ c, res.1 = some c → IsEquitableColoring G r c) ∧
          (res.2.1 = none ↔ IsAdmissible G r) ∧
          (∀ e, res.2.1 = some e → ValidReport G r e) ∧
          (n ≤ r → res.2.2.1 ≤ 4 * n ∧ res.2.2.2 ≤ 4 * n) ∧
          res.2.2.2 ≤ 20 * n ^ 2 ∧
          (r = 3 → res.2.2.1 ≤ (20 * CompensationBudget.factor + 208) * n ^ 2) ∧
          (r = 4 → res.2.2.1 ≤ (20 * CompensationBudget.factor + 208) * n ^ 3) ∧
          (r = 5 → res.2.2.1 ≤ (20 * CompensationBudget.factor + 208) * n ^ 4) ∧
          ((∀ C : G.ConnectedComponent, ¬ IsExceptionalComponent G r C →
            (∃ (_ : Fintype C.supp), Fintype.card C.supp ≤ 2 * r) ∨
            (∃ (_ : Fintype C.supp) (_ : DecidableRel (G.induce C.supp).Adj),
              HasOreDegreeLe (G.induce C.supp) (2 * r - 1))) →
            res.2.2.1 ≤ (20 * CompensationBudget.factor + 208) * r * n ^ 2)) := rfl

theorem theorem1_7_dynamicChainConstruction : KKMS.SpecGate.Theorem1_7_DynamicChainConstructionStmt :=
  KKMS.Section8Theorem.theorem1_7_dynamicChainConstruction

theorem theorem1_7_dynamicChainConstruction_rfl :
    KKMS.SpecGate.Theorem1_7_DynamicChainConstructionStmt =
    (∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          Option (Fin n → Fin r) × Option (ComponentReport n) × ℕ × ℕ),
        ∀ (n r : ℕ), 1 ≤ n → ∀ (hr : 3 ≤ r)
          (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          HasOreDegreeLe G (2 * r) →
          (r = 3 ∨ r = 4 ∨ (r = 5 ∧ G.maxDegree ≤ 5) ∨ n ≤ r ∨ KKMS.ReductionChain.ReachesBase G hr) →
          let res := alg n r hr G
          (res.1.isSome ↔ EquitablyColorable G r) ∧
          (res.1 = none ↔ HasEqualityObstruction G r) ∧
          (∀ c, res.1 = some c → IsEquitableColoring G r c) ∧
          (res.2.1 = none ↔ IsAdmissible G r) ∧
          (∀ e, res.2.1 = some e → ValidReport G r e) ∧
          (n ≤ r → res.2.2.1 ≤ 4 * n ∧ res.2.2.2 ≤ 4 * n) ∧
          res.2.2.2 ≤ 20 * n ^ 2 ∧
          (r = 3 → res.2.2.1 ≤ (20 * CompensationBudget.factor + 208) * n ^ 2) ∧
          (r = 4 → res.2.2.1 ≤ (20 * CompensationBudget.factor + 208) * n ^ 3) ∧
          (r = 5 → res.2.2.1 ≤ (20 * CompensationBudget.factor + 208) * n ^ 4) ∧
          (KKMS.ReductionChain.ReachesBase G hr →
            res.2.2.1 ≤ (20 * CompensationBudget.factor + 208) * r * n ^ 2)) := rfl

theorem theorem1_8_fullConstruction : KKMS.SpecGate.Theorem1_8_FullConstructionStmt :=
  KKMS.FixedMain.theorem1_8_fullConstruction

theorem theorem1_8_fullConstruction_rfl :
    KKMS.SpecGate.Theorem1_8_FullConstructionStmt =
    (∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          Option (Fin n → Fin r) × ℕ × ℕ),
        ∀ (n r : ℕ), 1 ≤ n → ∀ (hr : 3 ≤ r)
          (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          G.maxDegree ≤ r →
          let res := alg n r hr G
          (res.1.isSome ↔ EquitablyColorable G r) ∧
          (res.1 = none ↔ HasEqualityObstruction G r) ∧
          (∀ c, res.1 = some c → IsEquitableColoring G r c) ∧
          (∀ C : G.ConnectedComponent, IsOddShoreBiclique G r C ↔
            Odd r ∧ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin r) (Fin r))) ∧
          (n ≤ r → res.2.1 ≤ 4 * n ∧ res.2.2 ≤ 4 * n) ∧
          (r < n →
            res.2.1 ≤ 5 * (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) ∧
            res.2.1 ≤ (5 * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (r + 15) ∧
            res.2.2 ≤ 516 * n ^ 6)) := rfl

theorem theorem1_8_scheduledConstruction : KKMS.SpecGate.Theorem1_8_ScheduledConstructionStmt :=
  KKMS.FixedMain.theorem1_8_scheduledConstruction

theorem theorem1_8_scheduledConstruction_rfl :
    KKMS.SpecGate.Theorem1_8_ScheduledConstructionStmt =
    (∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          Option (Fin n → Fin r) × ℕ × ℕ),
        ∀ (n r : ℕ), 1 ≤ n → ∀ (hr : 3 ≤ r)
          (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          G.maxDegree ≤ r →
          let res := alg n r hr G
          (res.1.isSome ↔ EquitablyColorable G r) ∧
          (res.1 = none ↔ HasEqualityObstruction G r) ∧
          (∀ c, res.1 = some c → IsEquitableColoring G r c) ∧
          (∀ C : G.ConnectedComponent, IsOddShoreBiclique G r C ↔
            Odd r ∧ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin r) (Fin r))) ∧
          (n ≤ r → res.2.1 ≤ 4 * n ∧ res.2.2 ≤ 4 * n) ∧
          (r < n →
            res.2.1 ≤ 5 * (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) ∧
            res.2.1 ≤ (5 * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (r + 15) ∧
            res.2.2 ≤ 516 * n ^ 6 ∧
            (G.Connected → EquitablyColorable G r → ∀ q : ℕ, r < 2 ^ q →
              res.2.1 ≤ 5 * (2 * n) ^ 18 * (1 + (2 * n) ^ 3) ^ (((n + r - 1) / r) * q)))) := rfl

theorem theorem1_1_strictOreOp : KKMS.SpecGate.Theorem1_1_StrictOreOpStmt :=
  ⟨fun n k hn hk G _ => KKMS.StrictOp.strictOreOp n k hn hk G,
   fun n k hn hk G _ ho => KKMS.StrictOp.strictOreOp_spec n k hn hk G ho⟩

theorem theorem1_1_strictOreOp_rfl :
    KKMS.SpecGate.Theorem1_1_StrictOreOpStmt =
    (∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ColoringRun n k),
        ∀ (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
          (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          HasOreDegreeLe G (2 * k - 1) →
          let run := alg n k hn hk G
          ∃ c : Fin n → Fin k,
            run.output = some c ∧
            run.memValid = true ∧
            IsEquitableColoring G k c ∧
            IsEquitableColoringFloorCeil G k c ∧
            n ≤ run.steps ∧
            run.steps ≤ 400000 * min k n * n ^ 2 ∧
            run.peakWords ≤ 192 * (n + G.edgeFinset.card + 1) ∧
            (n ≤ k → run.steps = 2 * n ∧ run.peakWords = n + 1)) := rfl

theorem corollary1_2_cliqueFactorOp : KKMS.SpecGate.Corollary1_2_CliqueFactorOpStmt :=
  ⟨fun k s hk hs J _ => KKMS.DigraphOp.cliqueFactorOp k s hk hs J,
   fun k s hk hs J _ hd => KKMS.DigraphOp.cliqueFactorOp_spec k s hk hs J hd⟩

theorem corollary1_2_cliqueFactorOp_rfl :
    KKMS.SpecGate.Corollary1_2_CliqueFactorOpStmt =
    (∃ (alg : ∀ (k s : ℕ), 1 ≤ k → 1 ≤ s →
          ∀ (J : SimpleGraph (Fin (k * s))) [DecidableRel J.Adj], ColoringRun (k * s) k),
        ∀ (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s)
          (J : SimpleGraph (Fin (k * s))) [DecidableRel J.Adj],
          (∀ u v : Fin (k * s), u ≠ v → ¬ J.Adj u v →
            J.degree u + J.degree v ≥ 2 * (k * s - k) - 1) →
          let run := alg k s hk hs J
          ∃ c : Fin (k * s) → Fin k,
            run.output = some c ∧
            run.memValid = true ∧
            IsCliqueFactor J k s c ∧
            k * s ≤ run.steps ∧
            run.steps ≤ 400010 * k * (k * s) ^ 2 ∧
            run.peakWords ≤ 600 * (k * s) ^ 2) := rfl

theorem corollary1_3_digraphOHS1Op : KKMS.SpecGate.Corollary1_3_DigraphOHS1OpStmt :=
  ⟨fun n k hn hk D _ => KKMS.DigraphOp.digraphOp n k hn hk D,
   fun n k hn hk D _ hmu => KKMS.DigraphOp.digraphOp_spec n k hn hk D hmu⟩

theorem corollary1_3_digraphOHS1Op_rfl :
    KKMS.SpecGate.Corollary1_3_DigraphOHS1OpStmt =
    (∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 2 ≤ k →
          ∀ (D : LooplessDigraph (Fin n)) [DecidableRel D.adj],
            ColoringRun n k × ℕ × (Fin n → Fin n)),
        ∀ (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
          (D : LooplessDigraph (Fin n)) [DecidableRel D.adj],
          (∀ u v : Fin n, D.adj u v → D.mu u + D.mu v < 2 * k) →
          let res := alg n k hn hk D
          let run := res.1
          let moves := res.2.1
          let ord := res.2.2
          ∃ (c : Fin n → Fin k) (ord₀ : Fin n → Fin n),
            run.output = some c ∧
            run.memValid = true ∧
            IsEquitableAcyclicPartition D k c ∧
            ValidReorderSeq D moves ord₀ ord ∧
            Function.Injective ord ∧
            moves < 2 * k * n ∧
            (k < n →
              (∀ u v : Fin n, D.inDegree u ≤ D.outDegree u → D.outDegree v < D.inDegree v →
                (ord₀ u).val < (ord₀ v).val) ∧
              (∀ v : Fin n,
                (Finset.univ.filter (fun u => D.adj v u ∧ (ord u).val < (ord v).val)).card +
                (Finset.univ.filter (fun u => D.adj u v ∧ (ord v).val < (ord u).val)).card ≤ D.mu v) ∧
              (∀ u v : Fin n, D.adj u v → c u = c v → (ord u).val < (ord v).val)) ∧
            n ≤ run.steps ∧
            run.steps ≤ 400020 * min k n * n ^ 2 ∧
            (n ≤ k → moves = 0 ∧ run.steps = 2 * n ∧ run.peakWords = n + 1)) := rfl

theorem theorem1_5_linearDecisionOp : KKMS.SpecGate.Theorem1_5_LinearDecisionOpStmt :=
  ⟨fun n r G _ => KKMS.LinearOp.decisionOp n r G,
   fun n r hn hr G _ ho => KKMS.LinearOp.decisionOp_spec n r hn hr G ho⟩

theorem theorem1_5_linearDecisionOp_rfl :
    KKMS.SpecGate.Theorem1_5_LinearDecisionOpStmt =
    (∃ (alg : ∀ (n _r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], DecisionRun),
        ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          HasOreDegreeLe G (2 * r) →
          let run := alg n r G
          ∃ ans : Bool,
            run.output = some ans ∧
            run.memValid = true ∧
            (ans = true ↔ EquitablyColorable G r) ∧
            (ans = false ↔ HasEqualityObstruction G r) ∧
            run.steps ≤ 2 ^ 39 * (n + G.edgeFinset.card) ∧
            run.peakWords ≤ 320 * (n + G.edgeFinset.card) ∧
            (n ≤ r → run.steps ≤ 40 * n ∧ run.peakWords ≤ 4 * n)) := rfl

theorem theorem1_6_compensationLinearOp : KKMS.SpecGate.Theorem1_6_CompensationLinearOpStmt :=
  ⟨fun _ _ G _ f => KKMS.CompensationLinear.compensationOp G f,
   fun _ _ hn hr hdiv G _ f ho he => by
     have h := KKMS.CompensationLinear.compensationOp_spec hn hr hdiv G f ho he
     have hfac : KKMS.CompensationLinear.linearRamFactor = 20 * CompensationBudget.factor + 72 := by
       unfold KKMS.CompensationLinear.linearRamFactor KKMS.CompensationRAM.ramFactor; ring
     rwa [hfac] at h⟩

theorem theorem1_6_compensationLinearOp_rfl :
    KKMS.SpecGate.Theorem1_6_CompensationLinearOpStmt =
    (∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (Fin n → Fin r) → OptionColoringRun n r),
        ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r → r ∣ n →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin r),
          HasOreDegreeLe G (2 * r) → IsEqualColoring G r f →
          let run := alg n r G f
          ∃ ans : Option (Fin n → Fin r),
            run.output = some ans ∧
            run.memValid = true ∧
            (ans = none ↔ IsRigid G r) ∧
            (∀ c, ans = some c → IsNearColoring G r c) ∧
            1 ≤ run.steps ∧
            run.steps ≤ (20 * CompensationBudget.factor + 72) * n ^ 2 ∧
            run.peakWords ≤ 20 * (n + G.edgeFinset.card)) := rfl

theorem theorem1_7_fullConstructionOp : KKMS.SpecGate.Theorem1_7_FullConstructionOpStmt :=
  KKMS.Section8Theorem.theorem1_7_fullConstructionOp

theorem theorem1_7_fullConstructionOp_rfl :
    KKMS.SpecGate.Theorem1_7_FullConstructionOpStmt =
    (∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          OptionColoringRun n r × Option (ComponentReport n)),
        ∀ (n r : ℕ), 1 ≤ n → ∀ (hr : 3 ≤ r)
          (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          HasOreDegreeLe G (2 * r) →
          (r = 3 ∨ r = 4 ∨ (r = 5 ∧ G.maxDegree ≤ 5) ∨ n ≤ r ∨
            (∀ C : G.ConnectedComponent, ¬ IsExceptionalComponent G r C →
              (∃ (_ : Fintype C.supp), Fintype.card C.supp ≤ 2 * r) ∨
              (∃ (_ : Fintype C.supp) (_ : DecidableRel (G.induce C.supp).Adj),
                HasOreDegreeLe (G.induce C.supp) (2 * r - 1)))) →
          let (run, rep) := alg n r hr G
          ∃ ans : Option (Fin n → Fin r),
            run.output = some ans ∧
            run.memValid = true ∧
            (ans.isSome ↔ EquitablyColorable G r) ∧
            (ans = none ↔ HasEqualityObstruction G r) ∧
            (∀ c, ans = some c → IsEquitableColoring G r c) ∧
            (rep = none ↔ IsAdmissible G r) ∧
            (∀ e, rep = some e → ValidReport G r e) ∧
            (n ≤ r → run.steps ≤ 4 * n ∧ run.peakWords ≤ 4 * n) ∧
            run.peakWords ≤ 20 * n ^ 2 ∧
            (r = 3 → run.steps ≤ (20 * CompensationBudget.factor + 208) * n ^ 2) ∧
            (r = 4 → run.steps ≤ (20 * CompensationBudget.factor + 208) * n ^ 3) ∧
            (r = 5 → run.steps ≤ (20 * CompensationBudget.factor + 208) * n ^ 4) ∧
            ((∀ C : G.ConnectedComponent, ¬ IsExceptionalComponent G r C →
              (∃ (_ : Fintype C.supp), Fintype.card C.supp ≤ 2 * r) ∨
              (∃ (_ : Fintype C.supp) (_ : DecidableRel (G.induce C.supp).Adj),
                HasOreDegreeLe (G.induce C.supp) (2 * r - 1))) →
              run.steps ≤ (20 * CompensationBudget.factor + 208) * r * n ^ 2)) := rfl

theorem theorem1_7_dynamicChainOp : KKMS.SpecGate.Theorem1_7_DynamicChainOpStmt :=
  KKMS.Section8Theorem.theorem1_7_dynamicChainOp

theorem theorem1_7_dynamicChainOp_rfl :
    KKMS.SpecGate.Theorem1_7_DynamicChainOpStmt =
    (∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          OptionColoringRun n r × Option (ComponentReport n)),
        ∀ (n r : ℕ), 1 ≤ n → ∀ (hr : 3 ≤ r)
          (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          HasOreDegreeLe G (2 * r) →
          (r = 3 ∨ r = 4 ∨ (r = 5 ∧ G.maxDegree ≤ 5) ∨ n ≤ r ∨ KKMS.ReductionChain.ReachesBase G hr) →
          let (run, rep) := alg n r hr G
          ∃ ans : Option (Fin n → Fin r),
            run.output = some ans ∧
            run.memValid = true ∧
            (ans.isSome ↔ EquitablyColorable G r) ∧
            (ans = none ↔ HasEqualityObstruction G r) ∧
            (∀ c, ans = some c → IsEquitableColoring G r c) ∧
            (rep = none ↔ IsAdmissible G r) ∧
            (∀ e, rep = some e → ValidReport G r e) ∧
            (n ≤ r → run.steps ≤ 4 * n ∧ run.peakWords ≤ 4 * n) ∧
            run.peakWords ≤ 20 * n ^ 2 ∧
            (r = 3 → run.steps ≤ (20 * CompensationBudget.factor + 208) * n ^ 2) ∧
            (r = 4 → run.steps ≤ (20 * CompensationBudget.factor + 208) * n ^ 3) ∧
            (r = 5 → run.steps ≤ (20 * CompensationBudget.factor + 208) * n ^ 4) ∧
            (KKMS.ReductionChain.ReachesBase G hr →
              run.steps ≤ (20 * CompensationBudget.factor + 208) * r * n ^ 2)) := rfl

theorem theorem1_8_fixedPaletteOp : KKMS.SpecGate.Theorem1_8_FixedPaletteOpStmt :=
  KKMS.FixedMain.theorem1_8_fixedPaletteOp

theorem theorem1_8_fixedPaletteOp_rfl :
    KKMS.SpecGate.Theorem1_8_FixedPaletteOpStmt =
    (∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          OptionColoringRun n r),
        ∀ (n r : ℕ), 1 ≤ n → ∀ (hr : 3 ≤ r)
          (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          G.maxDegree ≤ r →
          let run := alg n r hr G
          ∃ col : Option (Fin n → Fin r),
            run.output = some col ∧
            run.memValid = true ∧
            (col.isSome ↔ EquitablyColorable G r) ∧
            (col = none ↔ HasEqualityObstruction G r) ∧
            (∀ c, col = some c → IsEquitableColoring G r c) ∧
            (∀ C : G.ConnectedComponent, IsOddShoreBiclique G r C ↔
              Odd r ∧ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin r) (Fin r))) ∧
            (n ≤ r → run.steps ≤ 4 * n ∧ run.peakWords ≤ 4 * n) ∧
            (r < n →
              run.steps ≤ 5 * (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) ∧
              run.steps ≤ (5 * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (r + 15) ∧
              run.peakWords ≤ 516 * n ^ 6 ∧
              (G.Connected → EquitablyColorable G r → ∀ q : ℕ, r < 2 ^ q →
                run.steps ≤ 5 * (2 * n) ^ 18 * (1 + (2 * n) ^ 3) ^ (((n + r - 1) / r) * q)))) := rfl

theorem theorem1_9_smallOrderOp : KKMS.SpecGate.Theorem1_9_SmallOrderOpStmt :=
  ⟨fun _ _ hn hr G _ => KKMS.Section10.solveTailSmallOp hn hr G,
   fun _ _ hn hr hle G _ ho => KKMS.Section10.solveTailSmallOp_spec hn hr hle G ho⟩

theorem theorem1_9_smallOrderOp_rfl :
    KKMS.SpecGate.Theorem1_9_SmallOrderOpStmt =
    (∃ (alg : ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], OptionColoringRun n r),
        ∀ (n r : ℕ) (hn : 1 ≤ n) (hr : 3 ≤ r), n ≤ 2 * r + 1 →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          HasOreDegreeLe G (2 * r) →
          let run := alg n r hn hr G
          ∃ ans : Option (Fin n → Fin r),
            run.output = some ans ∧
            run.memValid = true ∧
            (ans.isSome ↔ EquitablyColorable G r) ∧
            (ans = none ↔ HasEqualityObstruction G r) ∧
            (∀ c, ans = some c → IsEquitableColoring G r c) ∧
            (n ≤ r → run.steps = 2 * n + 2 ∧ run.peakWords = n + 1) ∧
            n ≤ run.steps ∧
            run.steps ≤ 128 * (n + G.edgeFinset.card + 1) ∧
            run.peakWords ≤ 64 * (n + G.edgeFinset.card + 1)) := rfl

theorem theorem1_9_sparseHeavyOp : KKMS.SpecGate.Theorem1_9_SparseHeavyOpStmt :=
  ⟨fun _ _ hn hr G _ => KKMS.Section10.solveTailSparseOp hn hr G,
   fun _ _ hgt hr G _ ho hh => KKMS.Section10.solveTailSparseOp_spec hgt hr G ho hh⟩

theorem theorem1_9_sparseHeavyOp_rfl :
    KKMS.SpecGate.Theorem1_9_SparseHeavyOpStmt =
    (∃ (alg : ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], OptionColoringRun n r),
        ∀ (n r : ℕ) (hgt : 2 * r < n) (hr : 3 ≤ r)
          (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          HasOreDegreeLe G (2 * r) →
          let h := (Finset.univ.filter (fun v : Fin n => r ≤ 16 * G.degree v)).card
          16 * h < n →
          let run := alg n r (by omega) hr G
          ∃ ans : Option (Fin n → Fin r),
            run.output = some ans ∧
            run.memValid = true ∧
            (ans = none ↔ ∃ C : G.ConnectedComponent, IsCliqueException G r C) ∧
            (ans = none ↔ HasEqualityObstruction G r) ∧
            (ans.isSome ↔ EquitablyColorable G r) ∧
            (∀ c, ans = some c → IsEquitableColoring G r c) ∧
            n ≤ run.steps ∧
            run.steps ≤ 800000 * (n + G.edgeFinset.card + r * h ^ 2 + 1) ∧
            (h ≤ r → run.steps ≤ 256 * (n + G.edgeFinset.card + 1)) ∧
            run.peakWords ≤ 256 * (n + G.edgeFinset.card + 1)) := rfl

theorem theorem1_9_edgeCorollaryOp : KKMS.SpecGate.Theorem1_9_EdgeCorollaryOpStmt :=
  ⟨fun _ _ hn hr G _ => KKMS.Section10.solveTailSparseOp hn hr G,
   fun _ _ hgt hr G _ ho hm => KKMS.Section10.solveTailSparseOp_edge_corollary hgt hr G ho hm⟩

theorem theorem1_9_edgeCorollaryOp_rfl :
    KKMS.SpecGate.Theorem1_9_EdgeCorollaryOpStmt =
    (∃ (alg : ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], OptionColoringRun n r),
        ∀ (n r : ℕ) (hgt : 2 * r < n) (hr : 3 ≤ r)
          (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          HasOreDegreeLe G (2 * r) →
          512 * G.edgeFinset.card < r * n →
          16 * (Finset.univ.filter (fun v : Fin n => r ≤ 16 * G.degree v)).card < n ∧
          let run := alg n r (by omega) hr G
          ∃ ans : Option (Fin n → Fin r),
            run.output = some ans ∧
            run.memValid = true ∧
            (ans = none ↔ ∃ C : G.ConnectedComponent, IsCliqueException G r C) ∧
            (ans.isSome ↔ EquitablyColorable G r) ∧
            (∀ c, ans = some c → IsEquitableColoring G r c) ∧
            run.steps ≤ 900000000 * (n + G.edgeFinset.card ^ 2 / r + 1) ∧
            run.peakWords ≤ 256 * (n + G.edgeFinset.card + 1)) := rfl

theorem lemma10_1_loadOp : KKMS.SpecGate.Lemma10_1_LoadOpStmt :=
  ⟨fun _ _ hgt hr F _ => KKMS.Section10.solveLoadOp hgt hr F,
   fun _ _ hgt hr F _ ho hkf => KKMS.Section10.solveLoadOp_spec hgt hr F ho hkf⟩

theorem lemma10_1_loadOp_rfl :
    KKMS.SpecGate.Lemma10_1_LoadOpStmt =
    (∃ (alg : ∀ (h r : ℕ), r < h → 3 ≤ r →
          ∀ (F : SimpleGraph (Fin h)) [DecidableRel F.Adj], ColoringRun h r),
        ∀ (h r : ℕ) (hgt : r < h) (hr : 3 ≤ r)
          (F : SimpleGraph (Fin h)) [DecidableRel F.Adj],
          HasOreDegreeLe F (2 * r) →
          (∀ Q : Finset (Fin h), Q.card = r + 1 → ¬ ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → F.Adj u v) →
          let run := alg h r hgt hr F
          ∃ c : Fin h → Fin r,
            run.output = some c ∧
            run.memValid = true ∧
            IsProperColoring F r c ∧
            (∀ j : Fin r, (colorClass c j).card ≤ (h + r) / (r + 1) + h / (r + 1)) ∧
            r * ((h + r) / (r + 1) + h / (r + 1)) < 3 * h ∧
            h ≤ run.steps ∧
            run.steps ≤ 800000 * r * h ^ 2 ∧
            run.peakWords ≤ 200 * (h + F.edgeFinset.card + 1)) := rfl

theorem lemma10_2_threeShiftOp : KKMS.SpecGate.Lemma10_2_ThreeShiftOpStmt :=
  ⟨fun _ _ G _ v f => KKMS.LinearPairAndHole.threeShiftOp G v f,
   fun _ _ hn hr G _ ho hkf _ hdv _ hpr heq =>
     KKMS.LinearPairAndHole.threeShiftOp_spec hn hr G ho hkf hdv ⟨hpr, heq⟩⟩

theorem lemma10_2_threeShiftOp_rfl :
    KKMS.SpecGate.Lemma10_2_ThreeShiftOpStmt =
    (∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          Fin n → (Fin n → Fin r) → ColoringRun n r × ℕ),
        ∀ (n r : ℕ), n = 2 * r + 1 → 3 ≤ r →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          HasOreDegreeLe G (2 * r) →
          (∀ Q : Finset (Fin n), Q.card = r + 1 → ¬ ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v) →
          ∀ (v : Fin n), G.degree v ≤ r →
          ∀ (f : Fin n → Fin r),
          (∀ u ∈ Finset.univ.erase v, ∀ w ∈ Finset.univ.erase v, G.Adj u w → f u ≠ f w) →
          (∀ i j : Fin r,
            ((Finset.univ.erase v).filter (fun u => f u = i)).card =
            ((Finset.univ.erase v).filter (fun u => f u = j)).card) →
          let res := alg n r G v f
          let run := res.1
          let shifts := res.2
          ∃ (c : Fin n → Fin r) (path : List (Fin n)),
            run.output = some c ∧
            run.memValid = true ∧
            IsEquitableColoring G r c ∧
            ValidShiftSeq G v f path c ∧
            path.length = shifts ∧
            shifts ≤ 3 ∧
            ((Finset.univ.erase v).filter (fun u => c u ≠ f u)).card ≤ shifts ∧
            n ≤ run.steps ∧
            run.steps ≤ 32 * (n + G.edgeFinset.card + 1) ∧
            run.peakWords ≤ 16 * (n + G.edgeFinset.card + 1)) := rfl

theorem lemma8_1_linearPairOp : KKMS.SpecGate.Lemma8_1_LinearPairOpStmt :=
  ⟨fun _ _ hr G _ => KKMS.LinearPairAndHole.linearPairOp hr G,
   fun _ _ hr hgt hle G _ _ hAdm =>
     KKMS.LinearPairAndHole.linearPairOp_spec hr hgt hle G
       ((KKMS.isAdmissibleOn_univ_iff G hr).mpr hAdm)⟩

theorem lemma8_1_linearPairOp_rfl :
    KKMS.SpecGate.Lemma8_1_LinearPairOpStmt =
    (∃ (alg : ∀ (n r : ℕ), 1 ≤ r →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ColoringRun n r),
        ∀ (n r : ℕ) (hr : 1 ≤ r), r < n → n ≤ 2 * r →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          HasOreDegreeLe G (2 * r) →
          IsAdmissible G r →
          let run := alg n r hr G
          ∃ c : Fin n → Fin r,
            run.output = some c ∧
            run.memValid = true ∧
            IsEquitableColoring G r c ∧
            n ≤ run.steps ∧
            run.steps ≤ 32 * (n + G.edgeFinset.card + 1) ∧
            run.peakWords ≤ 16 * (n + G.edgeFinset.card + 1)) := rfl

theorem lemma8_5_moveHoleOp : KKMS.SpecGate.Lemma8_5_MoveHoleOpStmt :=
  ⟨fun _ _ G _ V h0 c => KKMS.LinearPairAndHole.moveHoleAnyOp G V h0 c,
   fun _ _ hn hr G _ V h0 c hh0 hOre hKf hpr =>
     KKMS.LinearPairAndHole.moveHoleAnyOp_spec hn hr G V h0 c hh0 hOre hKf hpr⟩

theorem lemma8_5_moveHoleOp_rfl :
    KKMS.SpecGate.Lemma8_5_MoveHoleOpStmt =
    (∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          Finset (Fin n) → Fin n → (Fin n → Fin r) → ColoringRun n r × Fin r),
        ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (V : Finset (Fin n)) (h0 : Fin n)
            (c : Fin n → Fin r),
          h0 ∈ V →
          (∀ u ∈ V, ∀ v ∈ V, G.Adj u v →
            (V.filter (G.Adj u)).card + (V.filter (G.Adj v)).card ≤ 2 * r) →
          (∀ Q : Finset (Fin n), Q ⊆ V → Q.card = r + 1 →
            ¬ ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v) →
          (∀ u ∈ V.erase h0, ∀ v ∈ V.erase h0, G.Adj u v → c u ≠ c v) →
          let res := alg n r G V h0 c
          let run := res.1
          let col := res.2
          ∃ c' : Fin n → Fin r,
            run.output = some c' ∧
            run.memValid = true ∧
            (∀ u ∈ V, ∀ v ∈ V, G.Adj u v → c' u ≠ c' v) ∧
            (∀ j : Fin r, (V.filter (fun u => c' u = j)).card =
              ((V.erase h0).filter (fun u => c u = j)).card + (if j = col then 1 else 0)) ∧
            n ≤ run.steps ∧
            run.steps ≤ 64 * (n + G.edgeFinset.card + 1) ∧
            run.peakWords ≤ 16 * (n + G.edgeFinset.card + 1)) := rfl

/-- Conjunction of the closed exports (including all v4.1.0 gates). -/
theorem verified_bundle.{u} :
    KKMS.SpecGate.Theorem1_StrictOreStmt ∧
    KKMS.SpecGate.Theorem1_StrictOreExistenceStmt.{u} ∧
    KKMS.SpecGate.Corollary1_4_CliqueFactorStmt ∧
    KKMS.SpecGate.Corollary1_5_DigraphOHS1Stmt ∧
    KKMS.SpecGate.Proposition1_6_SharpnessStmt ∧
    KKMS.SpecGate.Proposition7_10_LimitExampleStmt ∧
    KKMS.SpecGate.Theorem9_1_ImbalanceStmt ∧
    KKMS.SpecGate.Theorem1_3_ConstructionStmt ∧
    KKMS.SpecGate.Theorem1_2_DecisionStmt ∧
    KKMS.SpecGate.Theorem1_1_StrictOreSpaceStmt ∧
    KKMS.SpecGate.Corollary1_2_CliqueFactorSpaceStmt ∧
    KKMS.SpecGate.Corollary1_3_DigraphOHS1Stmt ∧
    KKMS.SpecGate.Proposition1_4_SharpnessStmt ∧
    KKMS.SpecGate.Theorem1_5_LinearDecisionStmt ∧
    KKMS.SpecGate.Proposition8_10_LimitExampleStmt ∧
    KKMS.SpecGate.Theorem1_6_CompensationStagesStmt ∧
    KKMS.SpecGate.Theorem1_7_ReductionChainStmt ∧
    KKMS.SpecGate.Theorem1_8_FixedDecisionStmt ∧
    KKMS.SpecGate.Theorem1_7_ComponentConstructionStmt ∧
    KKMS.SpecGate.Theorem1_7_ComponentReportStmt ∧
    KKMS.SpecGate.Theorem1_6_CompensationSearchStmt ∧
    KKMS.SpecGate.Theorem1_7_SoloFiveStmt ∧
    KKMS.SpecGate.Theorem1_8_AccessPhaseStmt ∧
    KKMS.SpecGate.Theorem1_8_ContactMatchingStmt ∧
    KKMS.SpecGate.Theorem1_1_StrictOreRAMStmt ∧
    KKMS.SpecGate.Theorem1_6_CompensationRAMStmt ∧
    KKMS.SpecGate.Theorem1_7_FullConstructionStmt ∧
    KKMS.SpecGate.Theorem1_7_DynamicChainConstructionStmt ∧
    KKMS.SpecGate.Theorem1_8_FullConstructionStmt ∧
    KKMS.SpecGate.Theorem1_8_ScheduledConstructionStmt ∧
    KKMS.SpecGate.Theorem1_1_StrictOreOpStmt ∧
    KKMS.SpecGate.Corollary1_2_CliqueFactorOpStmt ∧
    KKMS.SpecGate.Corollary1_3_DigraphOHS1OpStmt ∧
    KKMS.SpecGate.Theorem1_5_LinearDecisionOpStmt ∧
    KKMS.SpecGate.Theorem1_6_CompensationLinearOpStmt ∧
    KKMS.SpecGate.Theorem1_7_FullConstructionOpStmt ∧
    KKMS.SpecGate.Theorem1_7_DynamicChainOpStmt ∧
    KKMS.SpecGate.Theorem1_8_FixedPaletteOpStmt ∧
    KKMS.SpecGate.Theorem1_9_SmallOrderOpStmt ∧
    KKMS.SpecGate.Theorem1_9_SparseHeavyOpStmt ∧
    KKMS.SpecGate.Theorem1_9_EdgeCorollaryOpStmt ∧
    KKMS.SpecGate.Lemma10_1_LoadOpStmt ∧
    KKMS.SpecGate.Lemma10_2_ThreeShiftOpStmt ∧
    KKMS.SpecGate.Lemma8_1_LinearPairOpStmt ∧
    KKMS.SpecGate.Lemma8_5_MoveHoleOpStmt :=
  ⟨theorem1_1_strictOre,
   theorem1_1_existence.{u},
   corollary1_4_cliqueFactor,
   corollary1_5_digraphOHS1,
   proposition1_6_sharpness,
   proposition7_10_limitExample,
   theorem9_1_imbalance,
   theorem1_3_construction,
   theorem1_2_decision,
   theorem1_1_strictOreSpace,
   corollary1_2_cliqueFactorSpace,
   corollary1_3_digraphOHS1,
   proposition1_4_sharpness,
   theorem1_5_linear_decision,
   proposition8_10_limitExample,
   theorem1_6_compensationStages,
   theorem1_7_reductionChain,
   theorem1_8_fixedDecision,
   theorem1_7_componentConstruction,
   theorem1_7_componentReport,
   theorem1_6_compensationSearch,
   theorem1_7_soloFive,
   theorem1_8_accessPhase,
   theorem1_8_contactMatching,
   theorem1_1_strictOreRAM,
   theorem1_6_compensationRAM,
   theorem1_7_fullConstruction,
   theorem1_7_dynamicChainConstruction,
   theorem1_8_fullConstruction,
   theorem1_8_scheduledConstruction,
   theorem1_1_strictOreOp,
   corollary1_2_cliqueFactorOp,
   corollary1_3_digraphOHS1Op,
   theorem1_5_linearDecisionOp,
   theorem1_6_compensationLinearOp,
   theorem1_7_fullConstructionOp,
   theorem1_7_dynamicChainOp,
   theorem1_8_fixedPaletteOp,
   theorem1_9_smallOrderOp,
   theorem1_9_sparseHeavyOp,
   theorem1_9_edgeCorollaryOp,
   lemma10_1_loadOp,
   lemma10_2_threeShiftOp,
   lemma8_1_linearPairOp,
   lemma8_5_moveHoleOp⟩

end KKMS.MainTheorem
