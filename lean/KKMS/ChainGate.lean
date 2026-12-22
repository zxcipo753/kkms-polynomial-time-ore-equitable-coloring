module

public import KKMS.SpecGateV4
public import KKMS.MixedConstruction
public import KKMS.Section8Theorem
public import KKMS.FixedMain

@[expose] public section

/-! The dynamic promise in Theorem 1.7(iv) refers to the actual reduction
chain, and the Section 8/9 operational and scheduled gates expose the computable
`Section8Theorem` and `FixedMain` solvers directly. These gates are downstream of
their definitions to avoid an import cycle with the original algorithms
importing `KKMS.SpecGate`. -/

namespace KKMS.SpecGate

open SimpleGraph KKMS.OpSemantics

def Theorem1_7_ReductionChainStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Option (Fin n → Fin r) × EqualityCost),
    ∀ (n r : ℕ), 1 ≤ n → ∀ (hr : 3 ≤ r)
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * r) → KKMS.ReductionChain.ReachesBase G hr →
      ReductionChainResult G r (alg n r hr G)

def Theorem1_7_ComponentConstructionStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Option (Fin n → Fin r) × EqualityCost),
    ∀ (n r : ℕ), 1 ≤ n → ∀ (hr : 3 ≤ r)
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * r) → KKMS.MixedConstruction.Supported G hr →
      ReductionChainResult G r (alg n r hr G)

def Theorem1_7_DynamicChainConstructionStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
        res.2.2.1 ≤ (20 * CompensationBudget.factor + 208) * r * n ^ 2)

def Theorem1_7_DynamicChainOpStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
          run.steps ≤ (20 * CompensationBudget.factor + 208) * r * n ^ 2)

def Theorem1_8_ScheduledConstructionStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
          res.2.1 ≤ 5 * (2 * n) ^ 18 * (1 + (2 * n) ^ 3) ^ (((n + r - 1) / r) * q)))

end KKMS.SpecGate

namespace KKMS.ReductionChain

theorem theorem1_7_reductionChain : SpecGate.Theorem1_7_ReductionChainStmt :=
  ⟨fun _ _ hr G _ => construct G hr, fun _ _ hn hr G _ => construct_spec G hn hr⟩

end KKMS.ReductionChain

namespace KKMS.MixedConstruction

theorem theorem1_7_componentConstruction : SpecGate.Theorem1_7_ComponentConstructionStmt :=
  ⟨fun _ _ hr G _ => construct G hr, fun _ _ hn hr G _ => construct_spec G hn hr⟩

end KKMS.MixedConstruction

namespace KKMS.Section8Theorem

private lemma timeFactor_eq : timeFactor = 20 * CompensationBudget.factor + 208 := by
  unfold timeFactor CompensationRAM.ramFactor; ring

theorem theorem1_7_fullConstruction : SpecGate.Theorem1_7_FullConstructionStmt :=
  ⟨fun n r hr G _ => solveSection8 n r hr G, fun n r hn hr G _ hOre hDom => by
    have h := solveSection8_spec_textbook n r hn hr G hOre hDom
    rw [timeFactor_eq] at h
    exact h⟩

theorem theorem1_7_dynamicChainConstruction : SpecGate.Theorem1_7_DynamicChainConstructionStmt :=
  ⟨fun n r hr G _ => solveSection8 n r hr G, fun n r hn hr G _ hOre hDom => by
    have h := solveSection8_spec n r hn hr G hOre hDom
    rw [timeFactor_eq] at h
    exact h⟩

theorem theorem1_7_fullConstructionOp : SpecGate.Theorem1_7_FullConstructionOpStmt :=
  ⟨fun n r hr G _ => solveSection8Op n r hr G, fun n r hn hr G _ hOre hDom => by
    have h := solveSection8Op_spec n r hn hr G hOre (by
      rcases hDom with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (reachesBase_of_smallOrStrict G hr hOre h)))))
    rw [timeFactor_eq] at h
    obtain ⟨ans, hout, hmem, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
    exact ⟨ans, hout, hmem, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      fun hStrict => h11 (reachesBase_of_smallOrStrict G hr hOre hStrict)⟩⟩

theorem theorem1_7_dynamicChainOp : SpecGate.Theorem1_7_DynamicChainOpStmt :=
  ⟨fun n r hr G _ => solveSection8Op n r hr G, fun n r hn hr G _ hOre hDom => by
    have h := solveSection8Op_spec n r hn hr G hOre hDom
    rw [timeFactor_eq] at h
    exact h⟩

end KKMS.Section8Theorem

namespace KKMS.FixedMain

theorem theorem1_8_fullConstruction : SpecGate.Theorem1_8_FullConstructionStmt :=
  ⟨fun n r hr G _ => solveFixedFull n r hr G, fun n r hn hr G _ hMax => by
    have h := solveFixedFull_spec n r hn hr G hMax
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hrn =>
      let hs := h.2.2.2.2.2 hrn
      ⟨hs.1, hs.2.1, hs.2.2.1⟩⟩⟩

theorem theorem1_8_scheduledConstruction : SpecGate.Theorem1_8_ScheduledConstructionStmt :=
  ⟨fun n r hr G _ => solveFixedFull n r hr G, fun n r hn hr G _ hMax =>
    solveFixedFull_spec n r hn hr G hMax⟩

theorem theorem1_8_fixedPaletteOp : SpecGate.Theorem1_8_FixedPaletteOpStmt :=
  ⟨fun n r hr G _ => solveFixedFullOp n r hr G, fun n r hn hr G _ hMax =>
    solveFixedFullOp_spec n r hn hr G hMax⟩

end KKMS.FixedMain
