module

public import KKMS.StrictOp
public import KKMS.FastCorollaries
public import KKMS.SpecGateV4

@[expose] public section

/-!
# Operational v4.0.0 Corollaries 1.2 & 1.3 (`KKMS/DigraphOp.lean`)

1. **Corollary 1.2 (`cor:factor`)**: Operational `O(k n^2)`-time, `O(n^2)`-space `K_s`-factor
   via `strictOreOp` on `Jᶜ`.
2. **Corollary 1.3 (`cor:digraph`, Directed Ore condition OHS 1)**:
   Implements the exact v4.0.0 two-group initial ordering (`main.tex:128–139`):
   - Direct branch `n ≤ k`: distinct labels in `2 * n` steps and `n + 1` words.
   - Nontrivial branch `k < n`: puts vertices with `d⁻(v) ≤ d⁺(v)` first and vertices with
     `d⁺(v) < d⁻(v)` second; charges each backward arc to its head in group 1 or its tail in
     group 2, proving `totalBackArcs D initOrd ≤ ∑ v, D.mu v < 2 * k * n`; runs `reorderLoopOp`
     for at most `2 * k * n` moves at `O(n)` operational steps per move; then runs `strictOreOp`
     on the backward-arc graph — proving full **`O(min(k, n) * n ^ 2)`** operational time!
-/

namespace KKMS.DigraphOp

open SimpleGraph Finset KKMS.OpSemantics KKMS.StrictOp

/-! ### Helper: `strictOreOp` writes its output coloring from ANY initial `OpState` -/

lemma strictOreOp_extract_any {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (st : OpState) :
    extractColoring n k (OpTrace.eval st (strictOreOp n k hn hk G).trace) =
      some (if hnk : n ≤ k then fun v => Fin.castLE hnk v else (strictOreSpace n k hn hk G).1) := by
  unfold strictOreOp
  by_cases hnk : n ≤ k
  · rw [dite_eq_left hnk, dite_eq_left hnk]
    simp only [OpTrace.eval, stepOp]
    exact extractColoring_emitColoring (fun v => Fin.castLE hnk v) _
  · rw [dite_eq_right hnk, dite_eq_right hnk]
    dsimp only
    exact extractColoring_withArray (fun s => by
      simp only [OpTrace.eval, stepOp]
      exact extractColoring_emitColoring (strictOreSpace n k hn hk G).1 _)

lemma strictOreOp_balanced {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (strictOreOp n k hn hk G).trace.Balanced
      ((strictOreOp n k hn hk G).peakWords - (strictOreOp n k hn hk G).inputWords) := by
  unfold strictOreOp
  by_cases hnk : n ≤ k
  · rw [dite_eq_left hnk]
    have hb : (OpTrace.step (.wordOps (n - 1)) (OpTrace.emitColoring (fun v : Fin n => Fin.castLE hnk v))).Balanced 0 := by
      intro st hmv; simp only [OpTrace.eval, stepOp]; exact emitColoring_balanced _ _ hmv
    exact balanced_mono hb (Nat.zero_le _)
  · rw [dite_eq_right hnk]
    dsimp only
    set res := strictOreSpace n k hn hk G
    set inW := n + rowVolume G
    set exW := res.2.space_words n k - inW
    have hbInner : (OpTrace.step (.wordOps (StrictRAM.ramWork res.2 n k - 1))
        (OpTrace.emitColoring res.1)).Balanced 0 := by
      intro st hmv; simp only [OpTrace.eval, stepOp]; exact emitColoring_balanced _ _ hmv
    have hb := balanced_withArray (tag := 1) (words := exW) hbInner
    let run0 : ColoringRun n k :=
      ColoringRun.mk inW (OpTrace.withArray 1 exW
        (OpTrace.step (.wordOps (StrictRAM.ramWork res.2 n k - 1)) (OpTrace.emitColoring res.1)))
    have hge : inW + exW ≤ run0.peakWords := by
      unfold ColoringRun.peakWords ColoringRun.finalState run0 OpTrace.withArray
      by_cases h0 : exW = 0
      · rw [ite_eq_left h0, h0, add_zero]
        exact eval_peak_ge (initState inW) _
      · rw [ite_eq_right h0]
        simp only [OpTrace.eval, eval_append, OpTrace.single]
        have hstep1 : stepOp (initState inW) (.alloc 1 exW) =
            { (initState inW) with
              steps := (initState inW).steps + exW + 1
              live := inW + exW
              peak := max inW (inW + exW)
              allocs := [(1, exW)] } := by
          simp only [stepOp, initState]; rw [ite_eq_right h0]
        rw [hstep1]
        have h1 := eval_peak_ge
          { (initState inW) with
            steps := (initState inW).steps + exW + 1
            live := inW + exW
            peak := max inW (inW + exW)
            allocs := [(1, exW)] }
          ((OpTrace.step (.wordOps (StrictRAM.ramWork res.2 n k - 1)) (OpTrace.emitColoring res.1)).append
            (OpTrace.single (.free 1 exW)))
        have h2 : inW + exW ≤ max inW (inW + exW) := le_max_right _ _
        rw [eval_append] at h1
        exact h2.trans (by simpa [OpTrace.eval, OpTrace.single] using h1)
    exact balanced_mono hb (by change exW + 0 ≤ run0.peakWords - inW; omega)

/-! ### 1. Corollary 1.2 Operational `K_s`-Factor -/

/-- Computable operational solver for Corollary 1.2 (`K_s`-factor of `J`). -/
def cliqueFactorOp (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (J : SimpleGraph (Fin (k * s))) [DecidableRel J.Adj] : ColoringRun (k * s) k :=
  let sub := strictOreOp (k * s) k (Nat.mul_pos hk hs) hk Jᶜ
  ColoringRun.mk (k * s + rowVolume J)
    (OpTrace.withArray 2 ((k * s) ^ 2)
      (OpTrace.step (.wordOps ((k * s) ^ 2))
        (OpTrace.withFrame 3 sub.inputWords sub.trace)))

theorem cliqueFactorOp_spec (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (J : SimpleGraph (Fin (k * s))) [DecidableRel J.Adj]
    (hdegJ : ∀ u v : Fin (k * s), u ≠ v → ¬ J.Adj u v →
      J.degree u + J.degree v ≥ 2 * (k * s - k) - 1) :
    let run := cliqueFactorOp k s hk hs J
    ∃ c : Fin (k * s) → Fin k,
      run.output = some c ∧
      run.memValid = true ∧
      IsCliqueFactor J k s c ∧
      k * s ≤ run.steps ∧
      run.steps ≤ 400010 * k * (k * s) ^ 2 ∧
      run.peakWords ≤ 600 * (k * s) ^ 2 := by
  have hn : 1 ≤ k * s := Nat.mul_pos hk hs
  have hdegC : ∀ u : Fin (k * s), Jᶜ.degree u + J.degree u = k * s - 1 := by
    intro u
    classical
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (Jᶜ.neighborFinset u) (J.neighborFinset u) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rw [SimpleGraph.mem_neighborFinset] at h1 h2
      exact h1.2 h2
    have hunion : Jᶜ.neighborFinset u ∪ J.neighborFinset u = Finset.univ.erase u := by
      ext v
      simp only [mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj, mem_erase, mem_univ, and_true]
      by_cases huv : u = v
      · subst huv; simp
      · by_cases hadj : J.Adj u v <;> simp [huv, Ne.symm huv, hadj]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
  have hOreC : HasOreDegreeLe Jᶜ (2 * k - 1) := by
    intro u v huv
    have hu := hdegC u; have hv := hdegC v
    have hJ := hdegJ u v huv.1 huv.2
    omega
  obtain ⟨c, hsubOut, _, heq, hfc, hsubGe, hsubSteps, hsubPeak, _⟩ :=
    strictOreOp_spec (k * s) k hn hk Jᶜ hOreC
  have hcEq : (if hnk : k * s ≤ k then fun v => Fin.castLE hnk v
      else (strictOreSpace (k * s) k hn hk Jᶜ).1) = c := by
    have h1 := strictOreOp_extract_any hn hk Jᶜ (initState (strictOreOp (k * s) k hn hk Jᶜ).inputWords)
    change (strictOreOp (k * s) k hn hk Jᶜ).output = _ at h1
    rw [hsubOut] at h1
    exact Option.some.inj h1.symm
  have hdiv : (k * s) / k = s := Nat.mul_div_right s (by omega)
  have hceil : (k * s + k - 1) / k = s := by
    have : k * s + k - 1 = k * s + (k - 1) := by omega
    rw [this, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt (by omega : k - 1 < k), add_zero]
  have hcf : IsCliqueFactor J k s c := by
    refine ⟨fun i => ?_, fun u v hne hcol => ?_⟩
    · have h := hfc.2 i
      rw [Fintype.card_fin, hdiv, hceil] at h
      exact h.elim id id
    · by_contra hnadj
      exact heq.1 u v ⟨hne, hnadj⟩ hcol
  have hout : (cliqueFactorOp k s hk hs J).output = some c := by
    unfold cliqueFactorOp ColoringRun.output ColoringRun.finalState
    exact extractColoring_withArray (fun st => by
      simp only [OpTrace.eval, stepOp]
      exact extractColoring_withFrame (fun st2 => by
        rw [strictOreOp_extract_any hn hk Jᶜ st2, hcEq]))
  have hsteps : (cliqueFactorOp k s hk hs J).steps ≤ 400010 * k * (k * s) ^ 2 ∧
      k * s ≤ (cliqueFactorOp k s hk hs J).steps := by
    rw [ColoringRun.steps_eq]
    unfold cliqueFactorOp; dsimp only
    have hleA := withArray_stepCost_le 2 ((k * s) ^ 2)
      (OpTrace.step (.wordOps ((k * s) ^ 2))
        (OpTrace.withFrame 3 (strictOreOp (k * s) k hn hk Jᶜ).inputWords
          (strictOreOp (k * s) k hn hk Jᶜ).trace))
    have hgeA := withArray_stepCost_ge 2 ((k * s) ^ 2)
      (OpTrace.step (.wordOps ((k * s) ^ 2))
        (OpTrace.withFrame 3 (strictOreOp (k * s) k hn hk Jᶜ).inputWords
          (strictOreOp (k * s) k hn hk Jᶜ).trace))
    have hinner : (OpTrace.step (.wordOps ((k * s) ^ 2))
        (OpTrace.withFrame 3 (strictOreOp (k * s) k hn hk Jᶜ).inputWords
          (strictOreOp (k * s) k hn hk Jᶜ).trace)).stepCost =
        ((k * s) ^ 2 + 1) + (2 + (strictOreOp (k * s) k hn hk Jᶜ).steps) := by
      simp only [OpTrace.stepCost, OpTrace.withFrame, ColoringRun.steps_eq]
      omega
    rw [hinner] at hleA hgeA
    have hsubK : (strictOreOp (k * s) k hn hk Jᶜ).steps ≤ 400000 * (k * (k * s) ^ 2) := by
      have h1 := hsubSteps.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (min_le_left k (k * s))))
      simpa [Nat.mul_assoc] using h1
    have hn2_le : (k * s) ^ 2 ≤ k * (k * s) ^ 2 := Nat.le_mul_of_pos_left _ hk
    have h1_le : 1 ≤ k * (k * s) ^ 2 := le_trans (Nat.one_le_pow 2 (k * s) hn) hn2_le
    have h400 : 400010 * k * (k * s) ^ 2 = 400010 * (k * (k * s) ^ 2) := by ring
    rw [h400]
    constructor <;> omega
  have hall : (cliqueFactorOp k s hk hs J).trace.Balanced
      ((k * s) ^ 2 + ((strictOreOp (k * s) k hn hk Jᶜ).inputWords +
        ((strictOreOp (k * s) k hn hk Jᶜ).peakWords - (strictOreOp (k * s) k hn hk Jᶜ).inputWords))) := by
    have hsubBal := strictOreOp_balanced hn hk Jᶜ
    have hfr := balanced_withFrame (tag := 3) (fw := (strictOreOp (k * s) k hn hk Jᶜ).inputWords) hsubBal
    have hstep : (OpTrace.step (.wordOps ((k * s) ^ 2))
        (OpTrace.withFrame 3 (strictOreOp (k * s) k hn hk Jᶜ).inputWords
          (strictOreOp (k * s) k hn hk Jᶜ).trace)).Balanced
        ((strictOreOp (k * s) k hn hk Jᶜ).inputWords +
          ((strictOreOp (k * s) k hn hk Jᶜ).peakWords - (strictOreOp (k * s) k hn hk Jᶜ).inputWords)) := by
      intro st hmv; simp only [OpTrace.eval, stepOp]; exact hfr _ hmv
    exact balanced_withArray (tag := 2) (words := (k * s) ^ 2) hstep
  have hmem : (cliqueFactorOp k s hk hs J).memValid = true :=
    ColoringRun.memValid_of_balanced (cliqueFactorOp k s hk hs J) hall
  have hpeak : (cliqueFactorOp k s hk hs J).peakWords ≤ 600 * (k * s) ^ 2 := by
    have hp := ColoringRun.peakWords_le_of_balanced (cliqueFactorOp k s hk hs J) hall
    change _ ≤ (k * s + rowVolume J) + ((k * s) ^ 2 +
      ((strictOreOp (k * s) k hn hk Jᶜ).inputWords +
        ((strictOreOp (k * s) k hn hk Jᶜ).peakWords - (strictOreOp (k * s) k hn hk Jᶜ).inputWords))) at hp
    have hinLePeak : (strictOreOp (k * s) k hn hk Jᶜ).inputWords ≤ (strictOreOp (k * s) k hn hk Jᶜ).peakWords :=
      eval_peak_ge (initState _) _
    have hrowJ : rowVolume J ≤ (k * s) ^ 2 := rowVolume_le J
    have hrowC : 2 * Jᶜ.edgeFinset.card ≤ (k * s) ^ 2 := by rw [← rowVolume_eq]; exact rowVolume_le Jᶜ
    have hn_le : k * s ≤ (k * s) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right (k * s) hn
    have h1_le : 1 ≤ (k * s) ^ 2 := Nat.one_le_pow 2 (k * s) hn
    have hsubP : (strictOreOp (k * s) k hn hk Jᶜ).peakWords ≤ 480 * (k * s) ^ 2 := by omega
    omega
  exact ⟨c, hout, hmem, hcf, hsteps.2, hsteps.1, hpeak⟩

/-! ### 2. Corollary 1.3 (`cor:digraph`): Exact v4.0.0 Two-Group Initialization & `O(min(k, n) * n^2)` Time -/

/-- The v4.0.0 two-group vertex list: vertices with `d⁻(v) ≤ d⁺(v)` first, followed by
vertices with `d⁺(v) < d⁻(v)`. -/
def twoGroupList {n : ℕ} (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (D.inDegree v ≤ D.outDegree v)) ++
  (List.finRange n).filter (fun v => decide (D.outDegree v < D.inDegree v))

lemma twoGroupList_nodup {n : ℕ} (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] :
    (twoGroupList D).Nodup := by
  unfold twoGroupList
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange n).filter _, (List.nodup_finRange n).filter _, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have h1 : D.inDegree x ≤ D.outDegree x := by simpa using (List.mem_filter.mp hx).2
  have h2 : D.outDegree x < D.inDegree x := by simpa using (List.mem_filter.mp hy).2
  omega

lemma mem_twoGroupList {n : ℕ} (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] (v : Fin n) :
    v ∈ twoGroupList D := by
  unfold twoGroupList
  rw [List.mem_append, List.mem_filter, List.mem_filter]
  by_cases h : D.inDegree v ≤ D.outDegree v
  · exact Or.inl ⟨List.mem_finRange v, decide_eq_true h⟩
  · exact Or.inr ⟨List.mem_finRange v, decide_eq_true (by omega)⟩

lemma twoGroupList_length {n : ℕ} (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] :
    (twoGroupList D).length = n := by
  have h1 : (twoGroupList D).toFinset = Finset.univ := by
    ext v; simp [mem_twoGroupList]
  rw [← List.toFinset_card_of_nodup (twoGroupList_nodup D), h1, Finset.card_univ, Fintype.card_fin]

/-- Initial vertex position map `twoGroupInitOrd D : Fin n → Fin n` placing group 1
(`d⁻ ≤ d⁺`) strictly before group 2 (`d⁺ < d⁻`). -/
def twoGroupInitOrd {n : ℕ} (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] (v : Fin n) : Fin n :=
  ⟨(twoGroupList D).idxOf v,
    lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (mem_twoGroupList D v)) (twoGroupList_length D)⟩

lemma twoGroupInitOrd_injective {n : ℕ} (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] :
    Function.Injective (twoGroupInitOrd D) := by
  intro u v h
  have hidx : (twoGroupList D).idxOf u = (twoGroupList D).idxOf v := congrArg Fin.val h
  have hu := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_twoGroupList D u))
  have hv := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_twoGroupList D v))
  rw [← hu, ← hv]; congr 1

/-- Every vertex in group 1 (`d⁻ ≤ d⁺`) precedes every vertex in group 2 (`d⁺ < d⁻`). -/
lemma twoGroupInitOrd_lt_of_groups {n : ℕ} (D : LooplessDigraph (Fin n)) [DecidableRel D.adj]
    {u v : Fin n} (hu : D.inDegree u ≤ D.outDegree u) (hv : D.outDegree v < D.inDegree v) :
    (twoGroupInitOrd D u).val < (twoGroupInitOrd D v).val := by
  set g1 := (List.finRange n).filter (fun x => decide (D.inDegree x ≤ D.outDegree x))
  set g2 := (List.finRange n).filter (fun x => decide (D.outDegree x < D.inDegree x))
  have hu1 : u ∈ g1 := List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true hu⟩
  have hv1 : v ∉ g1 := fun hm => by
    have : D.inDegree v ≤ D.outDegree v := by simpa using (List.mem_filter.mp hm).2
    omega
  have h1 : (g1 ++ g2).idxOf u = g1.idxOf u := List.idxOf_append_of_mem hu1
  have h2 : (g1 ++ g2).idxOf v = g1.length + g2.idxOf v := List.idxOf_append_of_notMem hv1
  have hlt : g1.idxOf u < g1.length := List.idxOf_lt_length_of_mem hu1
  change (g1 ++ g2).idxOf u < (g1 ++ g2).idxOf v
  rw [h1, h2]
  omega

/-- **Exact v4.0.0 Charging Inequality (`main.tex:129–132`)**:
With two-group initialization `twoGroupInitOrd D`, every backward arc is charged to its head
if the head is in group 1 (`d⁻ ≤ d⁺`), or to its tail (which is also in group 2!) if the head
is in group 2 (`d⁺ < d⁻`). Hence `totalBackArcs D (twoGroupInitOrd D) ≤ ∑ v, D.mu v`! -/
theorem totalBackArcs_twoGroupInitOrd_le_sum_mu {n : ℕ}
    (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] :
    totalBackArcs D (twoGroupInitOrd D) ≤ ∑ v : Fin n, D.mu v := by
  set ord := twoGroupInitOrd D
  have hsplit : totalBackArcs D ord =
      (∑ u : Fin n, (Finset.univ.filter (fun v => D.adj u v ∧ (ord v).val < (ord u).val ∧
        D.inDegree v ≤ D.outDegree v)).card) +
      (∑ u : Fin n, (Finset.univ.filter (fun v => D.adj u v ∧ (ord v).val < (ord u).val ∧
        D.outDegree v < D.inDegree v)).card) := by
    unfold totalBackArcs
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [mem_filter, mem_union, mem_univ, true_and]
      constructor
      · intro ⟨h1, h2⟩; by_cases hg : D.inDegree v ≤ D.outDegree v
        · exact Or.inl ⟨h1, h2, hg⟩
        · exact Or.inr ⟨h1, h2, by omega⟩
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    · rw [Finset.disjoint_left]; intro v h1 h2
      have a := (mem_filter.mp h1).2.2.2; have b := (mem_filter.mp h2).2.2.2; omega
  have hterm1 : (∑ u : Fin n, (Finset.univ.filter (fun v => D.adj u v ∧ (ord v).val < (ord u).val ∧
      D.inDegree v ≤ D.outDegree v)).card) ≤
      ∑ v : Fin n, (if D.inDegree v ≤ D.outDegree v then D.inDegree v else 0) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hg : D.inDegree v ≤ D.outDegree v
    · rw [ite_eq_left hg]
      have hle : ∑ u : Fin n, (if D.adj u v ∧ (ord v).val < (ord u).val ∧ D.inDegree v ≤ D.outDegree v then 1 else 0) ≤
          ∑ u : Fin n, (if D.adj u v then 1 else 0) :=
        Finset.sum_le_sum fun u _ => by
          by_cases h1 : D.adj u v ∧ (ord v).val < (ord u).val ∧ D.inDegree v ≤ D.outDegree v
          · rw [ite_eq_left h1, ite_eq_left h1.1]
          · rw [ite_eq_right h1]; exact Nat.zero_le _
      have hinEq : D.inDegree v = ∑ u : Fin n, (if D.adj u v then 1 else 0) := by
        rw [LooplessDigraph.inDegree, Finset.card_filter]
      exact hle.trans_eq hinEq.symm
    · rw [ite_eq_right hg]
      have hz : ∀ u : Fin n, (if D.adj u v ∧ (ord v).val < (ord u).val ∧ D.inDegree v ≤ D.outDegree v then 1 else 0) = 0 :=
        fun u => ite_eq_right (fun h => hg h.2.2)
      rw [Finset.sum_congr rfl (fun u _ => hz u), Finset.sum_const_zero]
  have hterm2 : (∑ u : Fin n, (Finset.univ.filter (fun v => D.adj u v ∧ (ord v).val < (ord u).val ∧
      D.outDegree v < D.inDegree v)).card) ≤
      ∑ u : Fin n, (if D.outDegree u < D.inDegree u then D.outDegree u else 0) := by
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hg : D.outDegree u < D.inDegree u
    · rw [ite_eq_left hg]
      unfold LooplessDigraph.outDegree
      exact Finset.card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2.1⟩
    · rw [ite_eq_right hg]
      have hemp : Finset.univ.filter (fun v => D.adj u v ∧ (ord v).val < (ord u).val ∧
          D.outDegree v < D.inDegree v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _ ⟨_, hlt, hv2⟩
        have hlt2 := twoGroupInitOrd_lt_of_groups D (by omega : D.inDegree u ≤ D.outDegree u) hv2
        exact lt_asymm hlt hlt2
      rw [hemp, Finset.card_empty]
  have hsumMu : (∑ v : Fin n, (if D.inDegree v ≤ D.outDegree v then D.inDegree v else 0)) +
      (∑ u : Fin n, (if D.outDegree u < D.inDegree u then D.outDegree u else 0)) =
      ∑ v : Fin n, D.mu v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold LooplessDigraph.mu
    by_cases h : D.inDegree v ≤ D.outDegree v
    · rw [ite_eq_left h, ite_eq_right (by omega), add_zero, min_eq_right h]
    · rw [ite_eq_right h, ite_eq_left (by omega), zero_add, min_eq_left (by omega)]
  omega

/-- Under the directed Ore hypothesis `∀ u v, D.adj u v → D.mu u + D.mu v < 2 * k`,
every vertex satisfies `D.mu v < 2 * k`, hence `∑ v, D.mu v < 2 * k * n` for `n ≥ 1, k ≥ 1`! -/
theorem sum_mu_lt_two_kn {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (D : LooplessDigraph (Fin n)) [DecidableRel D.adj]
    (hmu : ∀ u v : Fin n, D.adj u v → D.mu u + D.mu v < 2 * k) :
    ∑ v : Fin n, D.mu v < 2 * k * n := by
  have hpt : ∀ v : Fin n, D.mu v ≤ 2 * k - 1 := by
    intro v
    by_cases h0 : D.mu v = 0
    · omega
    · have houtPos : 0 < D.outDegree v := by unfold LooplessDigraph.mu at h0; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp houtPos
      have hvw : D.adj v w := (mem_filter.mp hw).2
      have := hmu v w hvw
      omega
  calc ∑ v : Fin n, D.mu v
      ≤ ∑ _v : Fin n, (2 * k - 1) := Finset.sum_le_sum fun v _ => hpt v
    _ = n * (2 * k - 1) := by simp
    _ < 2 * k * n := by
        have : n * (2 * k - 1) + n = 2 * k * n := by
          rw [mul_comm n (2 * k - 1), ← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega

/-- Operational trace-emitting digraph reordering loop: each iteration scans vertices and updates
incident backward counts in `≤ 4 * n + 2` operational steps, stopping when every vertex has
`backInc D ord v ≤ D.mu v`. -/
def reorderLoopOp {n : ℕ} (hn : 1 ≤ n) (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] :
    ℕ → (Fin n → Fin n) → ℕ → (Fin n → Fin n) × ℕ × OpTrace
  | 0, ord, moves => (ord, moves, OpTrace.single (.wordOps 0))
  | fuel + 1, ord, moves =>
    match (List.finRange n).find? (fun v => decide (D.mu v < backInc D ord v)) with
    | none => (ord, moves, OpTrace.single (.wordOps n))
    | some v =>
      let ord' := if D.inDegree v ≤ D.outDegree v then moveToFront hn ord v else moveToBack hn ord v
      let (ordFin, movesFin, trRest) := reorderLoopOp hn D fuel ord' (moves + 1)
      (ordFin, movesFin, OpTrace.step (.wordOps (4 * n)) trRest)

lemma reorderLoopOp_eq_reorderLoop {n : ℕ} (hn : 1 ≤ n)
    (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] :
    ∀ (fuel : ℕ) (ord : Fin n → Fin n) (moves : ℕ),
      let r := reorderLoopOp hn D fuel ord moves
      (r.1, r.2.1) = reorderLoop hn D fuel ord moves ∧
      r.2.2.Balanced 0 ∧
      r.2.2.stepCost ≤ (r.2.1 - moves) * (4 * n + 1) + (n + 1) := by
  intro fuel
  induction fuel with
  | zero =>
      intro ord moves
      refine ⟨rfl, balanced_noAlloc (fun _ _ => ⟨by simp, by simp⟩), ?_⟩
      simp [reorderLoopOp, OpTrace.single, OpTrace.stepCost]
  | succ fuel ih =>
      intro ord moves
      unfold reorderLoopOp reorderLoop
      cases hf : (List.finRange n).find? (fun v => decide (D.mu v < backInc D ord v)) with
      | none =>
          refine ⟨rfl, balanced_noAlloc (fun _ _ => ⟨by simp, by simp⟩), ?_⟩
          simp [OpTrace.single, OpTrace.stepCost]
      | some v =>
          dsimp only
          set ord' := if D.inDegree v ≤ D.outDegree v then moveToFront hn ord v else moveToBack hn ord v
          have hrec := ih ord' (moves + 1)
          cases hres : reorderLoopOp hn D fuel ord' (moves + 1) with
          | mk oF rest =>
            rcases rest with ⟨mF, trF⟩
            rw [hres] at hrec
            dsimp only at hrec ⊢
            have hmGe : moves + 1 ≤ mF := by
              have hmono : ∀ (f : ℕ) (o : Fin n → Fin n) (m : ℕ), m ≤ (reorderLoop hn D f o m).2 := by
                intro f
                induction f with
                | zero => intro _ m; exact le_rfl
                | succ f ihf =>
                    intro o m
                    unfold reorderLoop
                    cases (List.finRange n).find? (fun x => decide (D.mu x < backInc D o x)) with
                    | none => exact le_rfl
                    | some x => exact (Nat.le_succ m).trans (ihf _ (m + 1))
              have := hmono fuel ord' (moves + 1)
              rw [← hrec.1] at this; exact this
            refine ⟨hrec.1, ?_, ?_⟩
            · intro st hmv; simp only [OpTrace.eval, stepOp]; exact hrec.2.1 _ hmv
            · simp only [OpTrace.stepCost]
              have h1 := hrec.2.2
              have hsub : mF - moves = (mF - (moves + 1)) + 1 := by omega
              rw [hsub, Nat.add_mul, one_mul]
              omega

/-- Verified end-move sequence certificate for `reorderLoop`: the returned `(ord', moves')`
is obtained from the initial injective ordering `ord` by exactly `moves' - moves` valid
end-move steps (`SpecGate.ValidReorderSeq`), each strictly decreasing total backward arcs. -/
theorem reorderLoop_validReorderSeq {n : ℕ} (hn : 1 ≤ n)
    (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] :
    ∀ (fuel : ℕ) (ord : Fin n → Fin n) (moves : ℕ),
      Function.Injective ord →
      let r := reorderLoop hn D fuel ord moves
      moves ≤ r.2 ∧ SpecGate.ValidReorderSeq D (r.2 - moves) ord r.1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro ord moves hinj
      simp only [reorderLoop, Nat.sub_self]
      exact ⟨le_rfl, SpecGate.ValidReorderSeq.refl hinj⟩
  | succ fuel ih =>
      intro ord moves hinj
      unfold reorderLoop
      cases hf : (List.finRange n).find? (fun v => decide (D.mu v < backInc D ord v)) with
      | none =>
          simp only [Nat.sub_self]
          exact ⟨le_rfl, SpecGate.ValidReorderSeq.refl hinj⟩
      | some v =>
          dsimp only
          have hgt : D.mu v < backInc D ord v := by simpa using List.find?_some hf
          by_cases hio : D.inDegree v ≤ D.outDegree v
          · rw [ite_eq_left hio]
            set ord1 := moveToFront hn ord v
            have hinj1 : Function.Injective ord1 := moveToFront_inj hn hinj v
            have hdec := totalBackArcs_moveToFront hn D hinj v
            have hmu : D.mu v = D.inDegree v := by unfold LooplessDigraph.mu; omega
            have hstep : SpecGate.IsEndMoveStep D ord ord1 :=
              ⟨hinj, hinj1, v, hgt, Or.inl (by simp [ord1, moveToFront]),
                fun x y hx hy => moveToFront_lt_iff hn hinj hx hy,
                by change totalBackArcs D (moveToFront hn ord v) < totalBackArcs D ord; omega⟩
            have hrec := ih ord1 (moves + 1) hinj1
            refine ⟨by omega, ?_⟩
            have heq : (reorderLoop hn D fuel ord1 (moves + 1)).2 - moves =
                ((reorderLoop hn D fuel ord1 (moves + 1)).2 - (moves + 1)) + 1 := by omega
            rw [heq]
            exact SpecGate.ValidReorderSeq.step hstep hrec.2
          · rw [ite_eq_right hio]
            set ord1 := moveToBack hn ord v
            have hinj1 : Function.Injective ord1 := moveToBack_inj hn hinj v
            have hdec := totalBackArcs_moveToBack hn D hinj v
            have hmu : D.mu v = D.outDegree v := by unfold LooplessDigraph.mu; omega
            have hstep : SpecGate.IsEndMoveStep D ord ord1 :=
              ⟨hinj, hinj1, v, hgt, Or.inr (by simp [ord1, moveToBack]; omega),
                fun x y hx hy => moveToBack_lt_iff hn hinj hx hy,
                by change totalBackArcs D (moveToBack hn ord v) < totalBackArcs D ord; omega⟩
            have hrec := ih ord1 (moves + 1) hinj1
            refine ⟨by omega, ?_⟩
            have heq : (reorderLoop hn D fuel ord1 (moves + 1)).2 - moves =
                ((reorderLoop hn D fuel ord1 (moves + 1)).2 - (moves + 1)) + 1 := by omega
            rw [heq]
            exact SpecGate.ValidReorderSeq.step hstep hrec.2

/-- **Computable Operational v4.0.0 Solver for Corollary 1.3 (`cor:digraph`)**:
- `n ≤ k`: direct singleton partition in `2 * n` steps and `n + 1` words.
- `k < n`: initializes two degree-defined groups (`totalBackArcs < 2 * k * n`), runs `reorderLoopOp`
  for `< 2 * k * n` moves at `O(n)` steps per move, then runs `strictOreOp` on `backArcGraph D ord`,
  delivering full **`O(min(k, n) * n ^ 2)`** operational time! -/
def digraphOp (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] :
    ColoringRun n k × ℕ × (Fin n → Fin n) :=
  if hnk : n ≤ k then
    let c : Fin n → Fin k := fun v => Fin.castLE hnk v
    (ColoringRun.mk (n + 1) (OpTrace.step (.wordOps (n - 1)) (OpTrace.emitColoring c)), 0, id)
  else
    let initOrd := twoGroupInitOrd D
    let (ord, moves, trReord) := reorderLoopOp hn D (2 * k * n) initOrd 0
    let sub := strictOreOp n k hn (by omega) (backArcGraph D ord)
    let trInit := OpTrace.step (.wordOps (n ^ 2)) trReord
    (ColoringRun.mk (n + n ^ 2)
      (trInit.append (OpTrace.withFrame 4 sub.inputWords sub.trace)), moves, ord)

theorem digraphOp_spec (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (D : LooplessDigraph (Fin n)) [DecidableRel D.adj]
    (hmu : ∀ u v : Fin n, D.adj u v → D.mu u + D.mu v < 2 * k) :
    let res := digraphOp n k hn hk D
    let run := res.1
    let moves := res.2.1
    let ord := res.2.2
    ∃ (c : Fin n → Fin k) (ord₀ : Fin n → Fin n),
      run.output = some c ∧
      run.memValid = true ∧
      IsEquitableAcyclicPartition D k c ∧
      SpecGate.ValidReorderSeq D moves ord₀ ord ∧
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
      (n ≤ k → moves = 0 ∧ run.steps = 2 * n ∧ run.peakWords = n + 1) := by
  unfold digraphOp
  by_cases hnk : n ≤ k
  · rw [dite_eq_left hnk]
    dsimp only
    let c : Fin n → Fin k := fun v => Fin.castLE hnk v
    let run0 : ColoringRun n k :=
      ColoringRun.mk (n + 1) (OpTrace.step (.wordOps (n - 1)) (OpTrace.emitColoring c))
    have hAcyc : IsEquitableAcyclicPartition D k c := by
      refine ⟨fun i v m _ hp => ?_, fun i j => ?_⟩
      · cases hp with
        | step _ _ hvw => exact D.loopless v hvw
        | @cons _ w _ _ hv hvw hrest =>
            have hcw : c w = i := by
              cases hrest with
              | step h _ _ => exact h
              | cons h _ _ => exact h
            have hval : (c v).val = (c w).val := congrArg Fin.val (hv.trans hcw.symm)
            have heq : v = w := Fin.ext hval
            exact D.loopless v (heq ▸ hvw)
      · have hle1 : ∀ col : Fin k, (colorClass c col).card ≤ 1 := fun col =>
          Finset.card_le_one.mpr fun u hu v hv => by
            have h1 := (mem_filter.mp hu).2; have h2 := (mem_filter.mp hv).2
            have hval : (c u).val = (c v).val := congrArg Fin.val (h1.trans h2.symm)
            exact Fin.ext hval
        have := hle1 i; have := hle1 j; omega
    have hout : run0.output = some c := by
      unfold ColoringRun.output ColoringRun.finalState run0
      simp only [OpTrace.eval, stepOp]; exact extractColoring_emitColoring c _
    have hsteps : run0.steps = 2 * n := by
      rw [ColoringRun.steps_eq]; simp [run0, OpTrace.stepCost, emitColoring_stepCost]; omega
    have hbal : run0.trace.Balanced 0 := by
      intro s hmv; simp only [run0, OpTrace.eval, stepOp]; exact emitColoring_balanced c _ hmv
    have hmem : run0.memValid = true := ColoringRun.memValid_of_balanced run0 hbal
    have hpeak : run0.peakWords = n + 1 := by
      have h1 := ColoringRun.peakWords_le_of_balanced run0 hbal
      have h2 := eval_peak_ge (initState (n + 1)) run0.trace
      change n + 1 ≤ run0.peakWords at h2; change run0.peakWords ≤ n + 1 + 0 at h1; omega
    have hmin : min k n = n := min_eq_right hnk
    have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    have h2n_le : 2 * n ≤ 400020 * min k n * n ^ 2 := by
      rw [hmin]
      calc 2 * n ≤ 2 * (n * n ^ 2) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right n hn2)
           _ = 2 * n * n ^ 2 := by ring
           _ ≤ 400020 * n * n ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    exact ⟨c, id, hout, hmem, hAcyc, SpecGate.ValidReorderSeq.refl Function.injective_id,
      Function.injective_id, by nlinarith, fun hlt => (by omega : False).elim,
      show n ≤ run0.steps by omega,
      show run0.steps ≤ 400020 * min k n * n ^ 2 by rw [hsteps]; exact h2n_le,
      fun _ => ⟨rfl, hsteps, hpeak⟩⟩
  · rw [dite_eq_right hnk]
    dsimp only
    have hkn : k < n := by omega
    have hmin : min k n = k := min_eq_left hkn.le
    set initOrd := twoGroupInitOrd D
    have hinitLt : totalBackArcs D initOrd < 2 * k * n :=
      (totalBackArcs_twoGroupInitOrd_le_sum_mu D).trans_lt (sum_mu_lt_two_kn hn (by omega) D hmu)
    have hreOp := reorderLoopOp_eq_reorderLoop hn D (2 * k * n) initOrd 0
    have hreSpec := reorderLoop_spec hn D (2 * k * n) initOrd 0
      (twoGroupInitOrd_injective D) hinitLt.le
    have hreSeq := reorderLoop_validReorderSeq hn D (2 * k * n) initOrd 0 (twoGroupInitOrd_injective D)
    cases hres1 : reorderLoopOp hn D (2 * k * n) initOrd 0 with
    | mk ord rest =>
      rcases rest with ⟨moves, trReord⟩
      rw [hres1] at hreOp
      dsimp only at hreOp ⊢
      rw [← hreOp.1] at hreSpec hreSeq
      dsimp only at hreSpec hreSeq
      obtain ⟨hinj, hback_le, hmoves_le⟩ := hreSpec
      have hseq : SpecGate.ValidReorderSeq D moves initOrd ord := by simpa using hreSeq.2
      have hmovesLt : moves < 2 * k * n := lt_of_le_of_lt (by omega : moves ≤ totalBackArcs D initOrd) hinitLt
      set Gback := backArcGraph D ord
      have hdeg_le : ∀ v : Fin n, Gback.degree v ≤ D.mu v := by
        intro v
        classical
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : Gback.neighborFinset v ⊆
            Finset.univ.filter (fun u => D.adj v u ∧ (ord u).val < (ord v).val) ∪
            Finset.univ.filter (fun u => D.adj u v ∧ (ord v).val < (ord u).val) := by
          intro u hu
          rw [SimpleGraph.mem_neighborFinset] at hu
          simp only [mem_union, mem_filter, mem_univ, true_and]
          exact hu
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (hback_le v))
      have hOreB : HasOreDegreeLe Gback (2 * k - 1) := by
        intro x y hxy
        have hdx := hdeg_le x; have hdy := hdeg_le y
        rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := hmu x y h1; omega
        · have := hmu y x h1; omega
      obtain ⟨c, hsubOut, _, heq, _, hsubGe, hsubSteps, _, _⟩ :=
        strictOreOp_spec n k hn (by omega) Gback hOreB
      have hcEq : (if hnk' : n ≤ k then fun v => Fin.castLE hnk' v
          else (strictOreSpace n k hn (by omega) Gback).1) = c := by
        have h1 := strictOreOp_extract_any hn (by omega : 1 ≤ k) Gback
          (initState (strictOreOp n k hn (by omega) Gback).inputWords)
        change (strictOreOp n k hn (by omega) Gback).output = _ at h1
        rw [hsubOut] at h1
        exact Option.some.inj h1.symm
      have hfwdAll : ∀ u v : Fin n, D.adj u v → c u = c v → (ord u).val < (ord v).val := by
        intro u v huv hcol
        have hne : u ≠ v := fun h => D.loopless u (h ▸ huv)
        have hord_ne : (ord u).val ≠ (ord v).val := fun h => hne (hinj (Fin.ext h))
        by_contra hnot
        exact heq.1 u v (Or.inl ⟨huv, by omega⟩) hcol
      have hAcyc : IsEquitableAcyclicPartition D k c := by
        refine ⟨fun i => ?_, heq.2⟩
        have hpath_lt : ∀ {u w : Fin n} {m : ℕ},
            DigraphPathIn D {x : Fin n | c x = i} u w m → (ord u).val < (ord w).val := by
          intro u w m hp
          induction hp with
          | step hu hv huv => exact hfwdAll _ _ huv (hu.trans hv.symm)
          | @cons u' v' w' m' hu huv hrest ih =>
            have hv : c v' = i := by
              cases hrest with | step hv' _ _ => exact hv' | cons hv' _ _ => exact hv'
            exact lt_trans (hfwdAll u' v' huv (hu.trans hv.symm)) ih
        intro v m _ hp
        exact lt_irrefl (ord v).val (hpath_lt hp)
      let run1 : ColoringRun n k :=
        ColoringRun.mk (n + n ^ 2)
          ((OpTrace.step (.wordOps (n ^ 2)) trReord).append
            (OpTrace.withFrame 4 (strictOreOp n k hn (by omega) Gback).inputWords
              (strictOreOp n k hn (by omega) Gback).trace))
      have hout : run1.output = some c := by
        unfold ColoringRun.output ColoringRun.finalState run1
        rw [eval_append]
        exact extractColoring_withFrame (fun st2 => by
          rw [strictOreOp_extract_any hn (by omega : 1 ≤ k) Gback st2, hcEq])
      have hbal1 : run1.trace.Balanced
          ((strictOreOp n k hn (by omega) Gback).inputWords +
            ((strictOreOp n k hn (by omega) Gback).peakWords -
              (strictOreOp n k hn (by omega) Gback).inputWords)) := by
        have htrInit : (OpTrace.step (.wordOps (n ^ 2)) trReord).Balanced 0 := by
          intro st hmv; simp only [OpTrace.eval, stepOp]; exact hreOp.2.1 _ hmv
        have hfr := balanced_withFrame (tag := 4)
          (fw := (strictOreOp n k hn (by omega) Gback).inputWords)
          (strictOreOp_balanced hn (by omega : 1 ≤ k) Gback)
        simpa [run1] using balanced_append htrInit hfr
      have hmem1 : run1.memValid = true := ColoringRun.memValid_of_balanced run1 hbal1
      have hstepsLe : run1.steps ≤ 400020 * min k n * n ^ 2 ∧ n ≤ run1.steps := by
        rw [ColoringRun.steps_eq]
        unfold run1 OpTrace.withFrame
        simp only [stepCost_append, OpTrace.stepCost]
        have hsubEq : (strictOreOp n k hn (by omega) Gback).trace.stepCost =
            (strictOreOp n k hn (by omega) Gback).steps := (ColoringRun.steps_eq _).symm
        rw [hsubEq, hmin]
        have htrRe : trReord.stepCost ≤ moves * (4 * n + 1) + (n + 1) := by
          simpa using hreOp.2.2
        have hreBnd : moves * (4 * n + 1) ≤ 10 * (k * n ^ 2) := by
          have h1 : 4 * n + 1 ≤ 5 * n := by omega
          calc moves * (4 * n + 1) ≤ (2 * k * n) * (5 * n) := Nat.mul_le_mul hmovesLt.le h1
               _ = 10 * (k * n ^ 2) := by ring
        have hn_le_n2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right n hn
        have hn2_le_kn2 : n ^ 2 ≤ k * n ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
        have h1_le : 1 ≤ k * n ^ 2 := le_trans (Nat.one_le_pow 2 n hn) hn2_le_kn2
        have hsubK : (strictOreOp n k hn (by omega) Gback).steps ≤ 400000 * (k * n ^ 2) := by
          rw [hmin] at hsubSteps; simpa [Nat.mul_assoc] using hsubSteps
        have h400 : 400020 * k * n ^ 2 = 400020 * (k * n ^ 2) := by ring
        rw [h400]
        constructor <;> omega
      exact ⟨c, initOrd, hout, hmem1, hAcyc, hseq, hinj, hmovesLt,
        fun _ => ⟨fun u v hu hv => twoGroupInitOrd_lt_of_groups D hu hv, hback_le, hfwdAll⟩,
        hstepsLe.2, hstepsLe.1, fun h => (hnk h).elim⟩

end KKMS.DigraphOp
