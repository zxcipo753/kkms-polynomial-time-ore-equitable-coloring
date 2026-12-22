module

public import KKMS.FixedTheorem
public import KKMS.FixedPalette

@[expose] public section

/-!
# 100% Computable Native-Mathlib Operational Bridge for Theorem 1.8 (`KKMS/FixedMain.lean`)

Packages `KKMS.FixedTheorem.solveFixedByComponents_fn` into a genuinely computable,
trace-verified top-level algorithm (`solveFixedFullOp` & `solveFixedFull`) matching
**Theorem 1.8** (`thm:fixed`, v4.0.0) word-for-word:
- ZERO `noncomputable`, ZERO `Classical.propDecidable`, ZERO `.choose`, ZERO `idle`!
- Works for ALL `n ≥ 1`, ALL `r ≥ 3`, and EVERY graph `G` on `Fin n` with `G.maxDegree ≤ r`
  (arbitrary order, possibly disconnected, including odd-shore `K_{r,r}` components).
- `solveFixedFullOp` returns an `OpSemantics.OptionColoringRun n r` whose output (`run.output`),
  step count (`run.steps`), and live-word peak (`run.peakWords`) are ALL derived directly from
  `OpSemantics.OpTrace.eval` on the ACTUAL executed `FixedSchedule.CallTree`s!
- Proves the tightened v4.0.0 complexity bounds directly on `run.steps` and `run.peakWords`:
  - `n ≤ r`: `run.steps ≤ 4 * n` and `run.peakWords ≤ 4 * n`,
  - `r < n` (`M = 2 * n`):
    - `run.steps ≤ 5 * (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3)` (`O(M^{18}(1 + rM)^{r - 3})`),
    - `run.steps ≤ (5 * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (r + 15)` (`O_r(n^{r + 15})`),
    - `run.peakWords ≤ 516 * n ^ 6` (`O(n^6)` words),
  - Connected admissible inputs (`G.Connected`, `EquitablyColorable G r`, `r < n`, `r < 2 ^ q`):
    - `run.steps ≤ 5 * (2 * n) ^ 18 * (1 + (2 * n) ^ 3) ^ (((n + r - 1) / r) * q)` (`n^{O(1 + s log r)}`)
      directly on the ACTUAL operational execution trace!
-/

namespace KKMS.FixedMain

open SimpleGraph Finset KKMS.OpSemantics KKMS.FixedSchedule

/-- Sequentially compile a list of executed ordinary-component `CallTree`s into one `OpTrace`. -/
def treesToOpTrace {n : ℕ} : List (Finset (Fin n) × CallTree) → OpTrace
  | [] => .empty
  | (_, tr) :: rest => tr.toOpTrace.append (treesToOpTrace rest)

lemma treesToOpTrace_spec {n : ℕ} (ts : List (Finset (Fin n) × CallTree)) :
    (treesToOpTrace ts).stepCost ≤
      (ts.map (fun e => e.2.totalTime)).sum + 3 * (ts.map (fun e => e.2.nodeCount)).sum ∧
    ∀ M : ℕ, (∀ e ∈ ts, e.2.peakSpace ≤ M) → (treesToOpTrace ts).Balanced M := by
  induction ts with
  | nil =>
    exact ⟨by simp [treesToOpTrace, OpTrace.stepCost], fun M _ =>
      balanced_mono balanced_empty (Nat.zero_le M)⟩
  | cons hd tl ih =>
    rcases hd with ⟨C, tr⟩
    have htr := CallTree.toOpTrace_spec tr
    refine ⟨?_, fun M hM => ?_⟩
    · simp only [treesToOpTrace, stepCost_append, List.map_cons, List.sum_cons]
      have h1 := htr.2.1; have h2 := ih.1; omega
    · simp only [treesToOpTrace]
      have hb1 : tr.toOpTrace.Balanced M :=
        balanced_mono htr.1 (hM (C, tr) List.mem_cons_self)
      have hb2 : (treesToOpTrace tl).Balanced M :=
        ih.2 M (fun e he => hM e (List.mem_cons_of_mem _ he))
      simpa [max_self] using balanced_append hb1 hb2

/-- **100% Computable Top-Level Theorem 1.8 Operational Algorithm (`solveFixedFullOp`)**. -/
def solveFixedFullOp (n r : ℕ) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    OptionColoringRun n r :=
  if hnr : n ≤ r then
    { inputWords := n + 1
      trace := OpTrace.emitOptionColoring (some (Fin.castLE hnr)) }
  else
    let res := FixedTheorem.solveFixedByComponents_fn G Finset.univ r hr
    let compTrace := treesToOpTrace res.2
    { inputWords := 2 * (n + G.edgeFinset.card + 1)
      trace := compTrace.append (OpTrace.emitOptionColoring res.1) }

/-- Convenience computable wrapper reading `(coloring?, steps, peakWords)` directly from
the operational execution `solveFixedFullOp`. -/
def solveFixedFull (n r : ℕ) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Option (Fin n → Fin r) × ℕ × ℕ :=
  let run := solveFixedFullOp n r hr G
  (run.output.getD none, run.steps, run.peakWords)

private lemma reachIn_trans {n : ℕ} {G : SimpleGraph (Fin n)} {V : Finset (Fin n)} {x y z : Fin n}
    (h1 : ReachIn G V x y) (h2 : ReachIn G V y z) : ReachIn G V x z := by
  induction h2 with
  | refl _ => exact h1
  | step _ hz hadj ih => exact ReachIn.step ih hz hadj

/-- On a connected graph on `Fin n` (`1 ≤ n`), `componentsOf G Finset.univ` is the singleton `[Finset.univ]`. -/
private lemma componentsOf_univ_of_connected {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hConn : G.Connected) :
    componentsOf G Finset.univ = [Finset.univ] := by
  have hcs := componentsOf_spec G Finset.univ
  have hUmem : Finset.univ ∈ componentsOf G Finset.univ := by
    refine FixedBalance.mem_componentsOf_of_closed_conn G Subset.rfl ?_
      (fun _ _ _ _ _ => mem_univ _) (fun x _ y _ => ?_)
    · exact ⟨⟨0, hn⟩, mem_univ _⟩
    · obtain ⟨w⟩ := hConn.preconnected x y
      clear hcs
      induction w with
      | nil => exact ReachIn.refl (mem_univ _)
      | @cons u v z huv _ ih =>
        exact reachIn_trans
          (ReachIn.step (ReachIn.refl (mem_univ u)) (mem_univ v) huv) (ih (mem_univ _) (mem_univ _))
  cases hls : componentsOf G Finset.univ with
  | nil => rw [hls] at hUmem; cases hUmem
  | cons C tl =>
    rw [hls] at hUmem hcs
    have hCEq : C = Finset.univ := by
      rcases List.mem_cons.mp hUmem with rfl | htl
      · rfl
      · exfalso
        have hdisj := (List.pairwise_cons.mp hcs.2.1).1 Finset.univ htl
        obtain ⟨x, hxC⟩ := (hcs.1 C List.mem_cons_self).2.1
        exact Finset.disjoint_left.mp hdisj hxC (mem_univ x)
    subst hCEq
    cases tl with
    | nil => rfl
    | cons D tl' =>
      exfalso
      have hdisj := (List.pairwise_cons.mp hcs.2.1).1 D List.mem_cons_self
      obtain ⟨x, hxD⟩ := (hcs.1 D (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
      exact Finset.disjoint_left.mp hdisj (mem_univ x) hxD

/-- **Full Unconditional Theorem 1.8 Operational Specification (`solveFixedFullOp_spec`)**:
Zero external hypotheses, 100% computable solver, operational step/space counts derived directly
from `OpTrace.eval` on the ACTUAL executed `CallTree`s, with tightened v4.0.0 bounds! -/
theorem solveFixedFullOp_spec (n r : ℕ) (hn : 1 ≤ n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hMax : G.maxDegree ≤ r) :
    let run := solveFixedFullOp n r hr G
    ∃ col : Option (Fin n → Fin r),
      run.output = some col ∧
      run.memValid = true ∧
      (col.isSome ↔ EquitablyColorable G r) ∧
      (col = none ↔ SpecGate.HasEqualityObstruction G r) ∧
      (∀ c, col = some c → IsEquitableColoring G r c) ∧
      (∀ C : G.ConnectedComponent, IsOddShoreBiclique G r C ↔
        Odd r ∧ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin r) (Fin r))) ∧
      (n ≤ r → run.steps ≤ 4 * n ∧ run.peakWords ≤ 4 * n) ∧
      (r < n →
        run.steps ≤ 5 * (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) ∧
        run.steps ≤ (5 * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (r + 15) ∧
        run.peakWords ≤ 516 * n ^ 6 ∧
        (G.Connected → EquitablyColorable G r → ∀ q : ℕ, r < 2 ^ q →
          run.steps ≤ 5 * (2 * n) ^ 18 * (1 + (2 * n) ^ 3) ^ (((n + r - 1) / r) * q))) := by
  have hOre : HasOreDegreeLe G (2 * r) := FixedPalette.ore G hMax
  have hBal := FixedPalette.balanced_exception G hMax
  have hdec := Linear.decision_spec n r hn hr G hOre
  have hObsIff : ¬ EquitablyColorable G r ↔ SpecGate.HasEqualityObstruction G r := by
    constructor
    · intro hne
      have hf : (Linear.decision n r G).1 = false := by
        cases hb : (Linear.decision n r G).1
        · rfl
        · exact (hne (hdec.1.mp hb)).elim
      exact hdec.2.1.mp hf
    · intro hobs heq
      have ht := hdec.1.mpr heq
      have hf := hdec.2.1.mpr hobs
      rw [ht] at hf; cases hf
  have hdeg : ∀ x ∈ (Finset.univ : Finset (Fin n)), degIn G Finset.univ x ≤ r := fun x _ => by
    rw [KKMS.degIn_univ]; exact (G.degree_le_maxDegree x).trans hMax
  unfold solveFixedFullOp
  by_cases hnr : n ≤ r
  · rw [dite_eq_left hnr]; dsimp only
    have hEqDir : IsEquitableColoring G r (Fin.castLE hnr) := FixedPalette.direct hnr G
    have hEC : EquitablyColorable G r := ⟨Fin.castLE hnr, hEqDir⟩
    refine ⟨some (Fin.castLE hnr), ?_,
      OptionColoringRun.memValid_of_balanced
        (run := ({ inputWords := n + 1, trace := OpTrace.emitOptionColoring (some (Fin.castLE hnr)) } : OptionColoringRun n r))
        (emitOptionColoring_balanced (some (Fin.castLE hnr))),
      by simp [hEC], by rw [← hObsIff]; simp [hEC],
      fun c hc => by cases hc; exact hEqDir, hBal, fun _ => ?_, fun hlt => by omega⟩
    · exact extractOptionColoring_emit (some (Fin.castLE hnr)) (initState (n + 1))
    · constructor
      · rw [OptionColoringRun.steps_eq, emitOptionColoring_stepCost]; dsimp only; omega
      · have hp := OptionColoringRun.peakWords_le_of_balanced
          (run := ({ inputWords := n + 1, trace := OpTrace.emitOptionColoring (some (Fin.castLE hnr)) } : OptionColoringRun n r))
          (emitOptionColoring_balanced (some (Fin.castLE hnr)))
        dsimp only at hp; omega
  · rw [dite_eq_right hnr]; dsimp only
    have hlt : r < n := by omega
    have hUcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    set res := FixedTheorem.solveFixedByComponents_fn G Finset.univ r hr
    have hMain := FixedTheorem.solveFixedByComponents_fn_spec G (V := Finset.univ) hr hdeg
    have hTrees := treesToOpTrace_spec res.2
    have hEqIff := EqualityDecision.equitablyColorableOn_univ_iff G r
    let runL : OptionColoringRun n r :=
      ⟨2 * (n + G.edgeFinset.card + 1), (treesToOpTrace res.2).append (OpTrace.emitOptionColoring res.1)⟩
    have hOut : runL.output = some res.1 := by
      unfold runL OptionColoringRun.output OptionColoringRun.finalState
      rw [eval_append]
      exact extractOptionColoring_emit res.1 _
    have hIsSome : res.1.isSome ↔ EquitablyColorable G r := hMain.2.1.trans hEqIff
    have hNoneObs : res.1 = none ↔ SpecGate.HasEqualityObstruction G r := by
      rw [← hObsIff, ← hIsSome]
      cases res.1 <;> simp
    have hColSpec : ∀ c, res.1 = some c → IsEquitableColoring G r c := fun c hc =>
      (KKMS.isEquitableOn_univ_iff G r c).mp (hMain.2.2.1 c hc)
    have hEmitLe : (OpTrace.emitOptionColoring res.1).stepCost ≤ n + 1 := by
      rw [emitOptionColoring_stepCost]; cases res.1 <;> dsimp only <;> omega
    have hStepsEq : runL.steps =
        (treesToOpTrace res.2).stepCost + (OpTrace.emitOptionColoring res.1).stepCost := by
      unfold runL; rw [OptionColoringRun.steps_eq, stepCost_append]
    have hBnd := hMain.2.2.2.2.2 (by rw [hUcard]; exact hlt)
    rw [hUcard] at hBnd
    have hBase1 : n + 1 ≤ (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) := by
      have h1 : n + 1 ≤ 2 * n := by omega
      have h2 : 2 * n ≤ (2 * n) ^ 18 := Nat.le_self_pow (by decide : 18 ≠ 0) (2 * n)
      exact (h1.trans h2).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
    have hStepsTight : (treesToOpTrace res.2).stepCost + (OpTrace.emitOptionColoring res.1).stepCost ≤
        5 * (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) := by
      have h1 := hTrees.1
      have h2 : (res.2.map fun e => e.2.totalTime).sum ≤ (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) := hBnd.1
      have h3 : (res.2.map fun e => e.2.nodeCount).sum ≤ (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) := hBnd.2.1
      have h5 : 5 * (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) =
          (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) +
          3 * ((2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3)) +
          (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) := by ring
      omega
    have hStepsPoly : 5 * (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) ≤
        (5 * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (r + 15) := by
      have hbase : 1 + r * (2 * n) ≤ (2 * r + 1) * n := by nlinarith
      calc 5 * (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3)
          ≤ 5 * (2 * n) ^ 18 * ((2 * r + 1) * n) ^ (r - 3) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
        _ = (5 * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (18 + (r - 3)) := by
              rw [mul_pow, mul_pow, pow_add]; ring
        _ = (5 * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (r + 15) := by
              rw [show 18 + (r - 3) = r + 15 by omega]
    have hBalAll : ((treesToOpTrace res.2).append (OpTrace.emitOptionColoring res.1)).Balanced (512 * n ^ 6) := by
      simpa using balanced_append (hTrees.2 (512 * n ^ 6) hBnd.2.2) (emitOptionColoring_balanced res.1)
    have hMemL : runL.memValid = true := OptionColoringRun.memValid_of_balanced (run := runL) hBalAll
    have hPeakLe : runL.peakWords ≤ 516 * n ^ 6 := by
      have hp := OptionColoringRun.peakWords_le_of_balanced (run := runL) hBalAll
      dsimp only [runL] at hp ⊢
      have hEdgesLe : G.edgeFinset.card ≤ n ^ 2 := by
        have hsum : 2 * G.edgeFinset.card = ∑ v : Fin n, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
        have hle : ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, n :=
          sum_le_sum fun v _ => (G.degree_lt_card_verts v).le.trans (by simp)
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
        rw [pow_two]; omega
      have hn4 : 4 ≤ n := by omega
      have h6eq : n ^ 6 = n ^ 2 * n ^ 2 * n ^ 2 := by ring
      have hsq : 16 ≤ n ^ 2 := by nlinarith
      have h4 : 2 * n + 2 * n ^ 2 + 2 ≤ 4 * n ^ 6 := by nlinarith
      omega
    refine ⟨res.1, hOut, hMemL, hIsSome, hNoneObs, hColSpec, hBal, fun h => (hnr h).elim,
      fun _ => ⟨hStepsEq ▸ hStepsTight, (hStepsEq ▸ hStepsTight).trans hStepsPoly, hPeakLe, ?_⟩⟩
    intro hConn hEqG q hq
    have hCompEq := componentsOf_univ_of_connected hn G hConn
    have hOrdUniv : BicliqueTransfer.classifyComp G r Finset.univ = BicliqueTransfer.CompKind.ordinary := by
      have hClSpec := BicliqueTransfer.classifyComp_spec G hr (fun u _ v _ huv => by
        rw [KKMS.degIn_univ, KKMS.degIn_univ]; exact hOre u v huv)
        Subset.rfl ⟨⟨0, hn⟩, mem_univ _⟩ (fun _ _ _ _ _ => mem_univ _)
        (fun x _ y _ => by
          obtain ⟨w⟩ := hConn.preconnected x y
          induction w with
          | nil => exact ReachIn.refl (mem_univ _)
          | @cons u v z huv _ ih =>
            exact reachIn_trans
              (ReachIn.step (ReachIn.refl (mem_univ u)) (mem_univ v) huv) (ih (mem_univ _) (mem_univ _)))
      cases hcl : BicliqueTransfer.classifyComp G r Finset.univ with
      | ordinary => rfl
      | clique =>
        exfalso
        have hNoObs := hMain.1.mp (hEqIff.mpr hEqG)
        exact hNoObs (Or.inl ⟨Finset.univ, Subset.rfl, hClSpec.1.mp hcl⟩)
      | oddBiclique A B =>
        exfalso
        have hNoObs := hMain.1.mp (hEqIff.mpr hEqG)
        refine hNoObs (Or.inr ⟨Finset.univ, Subset.rfl, hClSpec.2.2.1.mp ⟨A, B, hcl⟩, ?_⟩)
        rw [sdiff_self]
        exact ⟨⟨fun _ => ⟨0, by omega⟩, fun _ h => by simp at h⟩,
          fun c hc => ⟨hc, fun i j => by simp [colorClassOn]⟩⟩
    have hRes2 : res.2 = [(Finset.univ, (FixedTheorem.solveOrdinaryFixed_fn G Finset.univ r hr).2)] := by
      simp only [res, FixedTheorem.solveFixedByComponents_fn, hCompEq, List.filter_cons, hOrdUniv,
        decide_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil]
    have hEntry := hMain.2.2.2.1 (Finset.univ, (FixedTheorem.solveOrdinaryFixed_fn G Finset.univ r hr).2)
      (by rw [hRes2]; exact List.mem_cons_self)
    dsimp only at hEntry
    rw [hUcard] at hEntry
    obtain ⟨hValU, hConnU⟩ := hEntry.2.2.2 hlt
    set tr := (FixedTheorem.solveOrdinaryFixed_fn G Finset.univ r hr).2
    have hTrTime : tr.totalTime ≤ (2 * n) ^ 18 * (1 + (2 * n) ^ 3) ^ (((n + r - 1) / r) * q) := by
      simpa using CallTree.connected_bound (Nat.div_pos (by omega) (by omega)) hq hConnU
    have hTrNodes : tr.nodeCount ≤ tr.totalTime := FixedTheorem.CallTree.nodeCount_le_totalTime hValU
    have hEmitConn : n + 1 ≤ (2 * n) ^ 18 * (1 + (2 * n) ^ 3) ^ (((n + r - 1) / r) * q) := by
      have h1 : n + 1 ≤ 2 * n := by omega
      have h2 : 2 * n ≤ (2 * n) ^ 18 := Nat.le_self_pow (by decide : 18 ≠ 0) (2 * n)
      exact (h1.trans h2).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
    rw [hStepsEq, hRes2]
    have hT1 := hTrees.1
    rw [hRes2] at hT1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hT1
    dsimp only [tr] at hTrTime hTrNodes hT1 ⊢
    have h5 : 5 * (2 * n) ^ 18 * (1 + (2 * n) ^ 3) ^ (((n + r - 1) / r) * q) =
        (2 * n) ^ 18 * (1 + (2 * n) ^ 3) ^ (((n + r - 1) / r) * q) +
        3 * ((2 * n) ^ 18 * (1 + (2 * n) ^ 3) ^ (((n + r - 1) / r) * q)) +
        (2 * n) ^ 18 * (1 + (2 * n) ^ 3) ^ (((n + r - 1) / r) * q) := by ring
    omega

/-- Convenience specification for `solveFixedFull` derived directly from `solveFixedFullOp_spec`. -/
theorem solveFixedFull_spec (n r : ℕ) (hn : 1 ≤ n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hMax : G.maxDegree ≤ r) :
    let res := solveFixedFull n r hr G
    (res.1.isSome ↔ EquitablyColorable G r) ∧
    (res.1 = none ↔ SpecGate.HasEqualityObstruction G r) ∧
    (∀ c, res.1 = some c → IsEquitableColoring G r c) ∧
    (∀ C : G.ConnectedComponent, IsOddShoreBiclique G r C ↔
      Odd r ∧ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin r) (Fin r))) ∧
    (n ≤ r → res.2.1 ≤ 4 * n ∧ res.2.2 ≤ 4 * n) ∧
    (r < n →
      res.2.1 ≤ 5 * (2 * n) ^ 18 * (1 + r * (2 * n)) ^ (r - 3) ∧
      res.2.1 ≤ (5 * 2 ^ 18 * (2 * r + 1) ^ (r - 3)) * n ^ (r + 15) ∧
      res.2.2 ≤ 516 * n ^ 6 ∧
      (G.Connected → EquitablyColorable G r → ∀ q : ℕ, r < 2 ^ q →
        res.2.1 ≤ 5 * (2 * n) ^ 18 * (1 + (2 * n) ^ 3) ^ (((n + r - 1) / r) * q))) := by
  obtain ⟨col, hOut, _, h1, h2, h3, h4, h5, h6⟩ := solveFixedFullOp_spec n r hn hr G hMax
  unfold solveFixedFull
  dsimp only
  rw [hOut]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end KKMS.FixedMain
