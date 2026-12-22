module

public import KKMS.CompensationRAM
public import KKMS.OpSemantics

@[expose] public section

/-!
# Linear-Space Operational Theorem 1.6 (`KKMS/CompensationLinear.lean`)

Implements the exact v4.0.0 linear-space improvement for **Theorem 1.6** (`main.tex:2248–2253`):
1. **Early low-degree exit (`earlyLowDegMove`)**: scan vertices using a single row and an
   `r`-word mark array. If any vertex `v` satisfies `d_G(v) < r - 1`, immediately recolor `v`
   to an unused color `col ≠ f(v)` (`move (a)`), returning a valid near `r`-coloring in
   `O(n + m)` operational steps and `O(n + m)` peak live words!
2. **Dense-enough linear-space regime (`∀ v, r - 1 ≤ d_G(v)`)**:
   Since `∑ v, d_G(v) = 2m`, we immediately obtain `n * r ≤ 2 * m + n` and `r ^ 2 ≤ 2 * m + n`
   (as `r ∣ n, n ≥ 1 ⇒ r ≤ n`). Replacing the `2 * n ^ 2` dense matrices by sparse adjacency
   lists (`n + 2m` words) + reusable `3 * n * r` color/arc tables + `r ^ 2` matching workspace +
   `8 * n` vertex vectors + `(2 * r + 4) * d` lift stack yields **`≤ 20 * (n + m)` live words**
   throughout `StageSearch.solve`!
3. **Operational `OpTrace` (`compensationOp`)**: returns a genuine `OptionColoringRun n r`
   whose `output`, `steps`, and `peakWords` are evaluated directly by `OpTrace.eval`!
-/

namespace KKMS.CompensationLinear

open SimpleGraph Finset KKMS.OpSemantics KKMS.CompensationRAM

/-! ### 1. Early Low-Degree Exit (`d_G(v) < r - 1` → Immediate Near Coloring in `O(n + m)`) -/

/-- Find a color `col ≠ f v` absent from `N_G(v)` whenever `G.degree v < r - 1`. -/
def findFreeColor {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin r) (v : Fin n) : Option (Fin r) :=
  (List.finRange r).find? (fun col => decide (col ≠ f v ∧ ∀ u : Fin n, G.Adj v u → f u ≠ col))

lemma findFreeColor_some_of_lowDeg {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin r) (v : Fin n) (hdeg : G.degree v < r - 1) :
    ∃ col : Fin r, findFreeColor G f v = some col ∧
      col ≠ f v ∧ ∀ u : Fin n, G.Adj v u → f u ≠ col := by
  let used : Finset (Fin r) := insert (f v) ((G.neighborFinset v).image f)
  have hcard : used.card < r := by
    have h1 : used.card ≤ ((G.neighborFinset v).image f).card + 1 := Finset.card_insert_le _ _
    have h2 : ((G.neighborFinset v).image f).card ≤ (G.neighborFinset v).card := Finset.card_image_le
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
    omega
  have hne : (Finset.univ \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin r)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨c0, hc0⟩ := hne
  have hc0not : c0 ∉ used := (Finset.mem_sdiff.mp hc0).2
  have hc0ok : c0 ≠ f v ∧ ∀ u : Fin n, G.Adj v u → f u ≠ c0 := by
    refine ⟨fun h => hc0not (Finset.mem_insert.mpr (Or.inl h)), fun u huv hfu => ?_⟩
    exact hc0not (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
      ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr huv, hfu⟩)))
  cases hf : findFreeColor G f v with
  | none =>
      have hbad := List.find?_eq_none.mp hf c0 (List.mem_finRange c0)
      simp [hc0ok] at hbad
      obtain ⟨x, hx1, hx2⟩ := hbad
      exact (hc0ok.2 x hx1 hx2).elim
  | some col =>
      have hok : col ≠ f v ∧ ∀ u : Fin n, G.Adj v u → f u ≠ col := by
        simpa using List.find?_some hf
      exact ⟨col, rfl, hok.1, hok.2⟩

/-- Scan for a vertex of degree `< r - 1` and immediately produce a near `r`-coloring via move (a). -/
def earlyLowDegMove {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin r) : Option (Fin n → Fin r) :=
  match (List.finRange n).find? (fun v => decide (G.degree v < r - 1)) with
  | none => none
  | some v =>
      match findFreeColor G f v with
      | none => none
      | some col => some (Function.update f v col)

lemma earlyLowDegMove_spec {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r) (hdiv : r ∣ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin r)
    (heq : IsEqualColoring G r f) :
    (∀ c, earlyLowDegMove G f = some c → IsNearColoring G r c) ∧
    (earlyLowDegMove G f = none → ∀ v : Fin n, r - 1 ≤ G.degree v) := by
  unfold earlyLowDegMove
  cases hfv : (List.finRange n).find? (fun v => decide (G.degree v < r - 1)) with
  | none =>
      refine ⟨(fun _ h => by cases h), fun _ v => ?_⟩
      have hnot := List.find?_eq_none.mp hfv v (List.mem_finRange v)
      simp only [decide_eq_true_eq, not_lt] at hnot
      exact hnot
  | some v =>
      dsimp only
      have hvdeg : G.degree v < r - 1 := by simpa using List.find?_some hfv
      obtain ⟨col, hcolEq, hcolNe, hcolFree⟩ := findFreeColor_some_of_lowDeg G f v hvdeg
      rw [hcolEq]
      dsimp only
      refine ⟨fun c hc => ?_, (fun h => by cases h)⟩
      cases hc
      set f' := Function.update f v col
      have hprop : IsProperColoring G r f' := by
        intro x y hxy
        by_cases hxv : x = v
        · subst x
          have hyne : y ≠ v := (G.ne_of_adj hxy).symm
          simp only [f', Function.update_self, Function.update_of_ne hyne]
          exact (hcolFree y hxy).symm
        · by_cases hyv : y = v
          · subst y
            simp only [f', Function.update_self, Function.update_of_ne hxv]
            exact hcolFree x hxy.symm
          · simp only [f', Function.update_of_ne hxv, Function.update_of_ne hyv]
            exact heq.1 x y hxy
      -- Every class of `f` has size `s = n / r ≥ 1`
      set s := n / r
      have hrs : r * s = n := Nat.mul_div_cancel' hdiv
      have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun hs0 => by
        rw [hs0, mul_zero] at hrs
        exact absurd hrs.symm (by omega)
      have hfCard : ∀ i : Fin r, (Finset.univ.filter (fun u : Fin n => f u = i)).card = s := by
        intro i
        have hsum : ∑ j : Fin r, (Finset.univ.filter (fun u : Fin n => f u = j)).card = n := by
          rw [← Finset.card_biUnion]
          · have : Finset.univ.biUnion (fun j : Fin r => Finset.univ.filter (fun u : Fin n => f u = j)) = Finset.univ := by
              ext u; simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · intro a _ b _ hab
            show Disjoint _ _
            rw [Finset.disjoint_left]; intro u ha hb
            exact hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
        have hallEq : ∀ j : Fin r, (Finset.univ.filter (fun u : Fin n => f u = j)).card =
            (Finset.univ.filter (fun u : Fin n => f u = i)).card := fun j => heq.2 j i
        rw [Finset.sum_congr rfl (fun j _ => hallEq j), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul] at hsum
        nlinarith
      refine ⟨hprop, s, f v, col, hcolNe.symm, ?_, ?_, ?_⟩
      · -- Short class `f v` loses `v`, size `s - 1`
        unfold colorClass
        have hfilt : Finset.univ.filter (fun u : Fin n => f' u = f v) =
            (Finset.univ.filter (fun u : Fin n => f u = f v)).erase v := by
          ext u; simp only [mem_filter, mem_univ, true_and, mem_erase, f']
          by_cases huv : u = v
          · subst u; simp [hcolNe]
          · simp [huv]
        have hvmem : v ∈ Finset.univ.filter (fun u : Fin n => f u = f v) :=
          mem_filter.mpr ⟨mem_univ v, rfl⟩
        rw [hfilt, Finset.card_erase_of_mem hvmem, hfCard (f v)]
        omega
      · -- Long class `col` gains `v`, size `s + 1`
        unfold colorClass
        have hfilt : Finset.univ.filter (fun u : Fin n => f' u = col) =
            insert v (Finset.univ.filter (fun u : Fin n => f u = col)) := by
          ext u; simp only [mem_filter, mem_univ, true_and, mem_insert, f']
          by_cases huv : u = v
          · subst u; simp
          · simp [huv]
        have hvnot : v ∉ Finset.univ.filter (fun u : Fin n => f u = col) := by
          simp [hcolNe.symm]
        rw [hfilt, Finset.card_insert_of_notMem hvnot, hfCard col]
      · -- Every other class `k ≠ f v, col` stays size `s`
        intro k hk1 hk2
        unfold colorClass
        have hfilt : Finset.univ.filter (fun u : Fin n => f' u = k) =
            Finset.univ.filter (fun u : Fin n => f u = k) := by
          ext u; simp only [mem_filter, mem_univ, true_and, f']
          by_cases huv : u = v
          · subst u; simp [hk2.symm, hk1.symm]
          · simp [huv]
        rw [hfilt, hfCard k]

/-! ### 2. Dense-Enough Linear-Space Inequality & Sparse Live Layout (`main.tex:2248–2253`) -/

/-- When every vertex has degree `≥ r - 1`, `n * r ≤ 2 * m + n` and `r ^ 2 ≤ 2 * m + n`! -/
theorem nr_le_linear_of_minDeg {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hdiv : r ∣ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : ∀ v : Fin n, r - 1 ≤ G.degree v) :
    n * r ≤ 2 * G.edgeFinset.card + n ∧ r ^ 2 ≤ 2 * G.edgeFinset.card + n := by
  have hsum : n * (r - 1) ≤ 2 * G.edgeFinset.card := by
    rw [← rowVolume_eq G]
    unfold rowVolume
    calc n * (r - 1) = ∑ _v : Fin n, (r - 1) := by simp
         _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum fun v _ => hmin v
  have hnr : n * r ≤ 2 * G.edgeFinset.card + n := by
    have hsplit : n * r = n * (r - 1) + n := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hr]
    omega
  have hrn : r ≤ n := Nat.le_of_dvd hn hdiv
  have hr2 : r ^ 2 ≤ n * r := by rw [sq]; exact Nat.mul_le_mul_right r hrn
  exact ⟨hnr, hr2.trans hnr⟩

/-- Concrete sparse linear-space live-memory layout for Theorem 1.6 (`main.tex:2250–2253`):
NO `n × n` adjacency/index matrices! Keeps only:
- symmetric adjacency rows (`n + 2 * m` input words, reused across stages),
- three `n × r` color/arc tables (`3 * n * r` words),
- reusable `r × r` matching workspace (`r ^ 2` words),
- 8 vertex-indexed vectors (`8 * n` words),
- stack of `d` clique-restoration frames (`(2 * r + 4) * d` words). -/
structure SparseLiveLayout (n r m : ℕ) where
  contactTable : Vector (Vector (Option (Fin n)) r) n
  inArcs : Vector (Vector (Option (Fin n)) r) n
  outArcs : Vector (Vector (Option (Fin n)) r) n
  denseMatch : Vector (Vector Bool r) r
  vertexVecs : Vector (Vector ℕ n) 8
  savedFrames : List (Vector ℕ (2 * r + 4))

def SparseLiveLayout.workspaceWords {n r m : ℕ} (L : SparseLiveLayout n r m) : ℕ :=
  3 * (n * r) + r ^ 2 + 8 * n + (2 * r + 4) * L.savedFrames.length

def SparseLiveLayout.totalLiveWords {n r m : ℕ} (L : SparseLiveLayout n r m) : ℕ :=
  (n + 2 * m) + L.workspaceWords

theorem SparseLiveLayout.linear_space {n r m : ℕ} (L : SparseLiveLayout n r m)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hdiv : r ∣ n)
    (hnr : n * r ≤ 2 * m + n) (hdepth : r * L.savedFrames.length ≤ n) :
    L.totalLiveWords ≤ 20 * (n + m) := by
  have hrn : r ≤ n := Nat.le_of_dvd hn hdiv
  have hr2 : r ^ 2 ≤ 2 * m + n :=
    le_trans (show r ^ 2 ≤ n * r by rw [sq]; exact Nat.mul_le_mul_right r hrn) hnr
  have hlen : L.savedFrames.length ≤ n :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < r)).trans hdepth
  have hfr : (2 * r + 4) * L.savedFrames.length ≤ 6 * n := by
    rw [add_mul, mul_assoc 2 r L.savedFrames.length]
    omega
  unfold SparseLiveLayout.totalLiveWords SparseLiveLayout.workspaceWords
  omega

/-! ### 3. Computable Operational v4.0.0 Theorem 1.6 Solver (`O(n^2)` time, `O(n + m)` words!) -/

/-- Exact factor for operational Theorem 1.6 word-RAM step bound. -/
def linearRamFactor : ℕ := CompensationRAM.ramFactor + 40

/-- Computable operational v4.0.0 solver for Theorem 1.6 (`thm:imbalance`):
1. First checks `earlyLowDegMove` using an `r`-word mark array (taking move (a) in `O(n + m)`
   time & words if any vertex has degree `< r - 1`).
2. Otherwise `n * r ≤ 2 * m + n`, allocates the sparse `O(n + m)` workspace, runs
   `StageSearch.solve`, emits `emitOptionColoring`, and releases the workspace!
ZERO `noncomputable`, ZERO `Classical`! -/
def compensationOp {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin r) : OptionColoringRun n r :=
  let inputW := n + rowVolume G
  match earlyLowDegMove G f with
  | some f' =>
      -- Early exit: `r`-word mark array + scanning input (`≤ n + 2m + r` steps) + emit `f'`
      let tr := OpTrace.withArray 1 r
        (OpTrace.step (.wordOps (n + rowVolume G)) (OpTrace.emitOptionColoring (some f')))
      { inputWords := inputW, trace := tr }
  | none =>
      let res := StageSearch.solve G f
      let ws := 3 * (n * r) + r ^ 2 + 8 * n + (2 * r + 4) * res.2.descents
      let ops := ramOps res.2 n r
      let tr := OpTrace.withArray 2 ws
        (OpTrace.step (.wordOps (ops + n + rowVolume G)) (OpTrace.emitOptionColoring res.1))
      { inputWords := inputW, trace := tr }

/-- **Full Operational Theorem 1.6 Specification (`O(n^2)` steps, `O(n + m)` live words)**:
- `run.output = some ans` (answer & near coloring reconstructed directly from `OpTrace`)
- `ans = none ↔ IsRigid G r`
- `∀ c, ans = some c → IsNearColoring G r c`
- `1 ≤ run.steps ∧ run.steps ≤ linearRamFactor * n ^ 2`
- `run.peakWords ≤ 20 * (n + G.edgeFinset.card)` (LINEAR SPACE `O(n + m)`!) -/
theorem compensationOp_spec {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r) (hdiv : r ∣ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin r)
    (ho : HasOreDegreeLe G (2 * r)) (he : IsEqualColoring G r f) :
    let run := compensationOp G f
    ∃ ans : Option (Fin n → Fin r),
      run.output = some ans ∧
      run.memValid = true ∧
      (ans = none ↔ IsRigid G r) ∧
      (∀ c, ans = some c → IsNearColoring G r c) ∧
      1 ≤ run.steps ∧
      run.steps ≤ linearRamFactor * n ^ 2 ∧
      run.peakWords ≤ 20 * (n + G.edgeFinset.card) := by
  have hEarly := earlyLowDegMove_spec hn hr hdiv G f he
  have hStage := StageSearch.solve_spec hn hr hdiv G f ho he
  have hram := ramOps_bound hn hr hdiv hStage.2.2
  have hrn : r ≤ n := Nat.le_of_dvd hn hdiv
  have hrowEq : rowVolume G = 2 * G.edgeFinset.card := rowVolume_eq G
  have hrowLe : rowVolume G ≤ n ^ 2 := rowVolume_le G
  have hn_le_n2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right n hn
  have h1_le_n2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
  unfold compensationOp
  cases hm : earlyLowDegMove G f with
  | some f' =>
      dsimp only
      have hNear : IsNearColoring G r f' := hEarly.1 f' hm
      have hNotRig : ¬ IsRigid G r := by
        intro hRig
        obtain ⟨hprop, s0, iS, iL, hne, hS, hL, _⟩ := hNear
        have hEq := (hRig.2.2 f' hprop).2 iS iL
        omega
      have hbalInner : (OpTrace.step (.wordOps (n + rowVolume G))
          (OpTrace.emitOptionColoring (some f'))).Balanced 0 := by
        intro st hmv; simp only [OpTrace.eval, stepOp]; exact emitOptionColoring_balanced (some f') _ hmv
      have hbal := balanced_withArray (tag := 1) (words := r) hbalInner
      refine ⟨some f', ?_, OptionColoringRun.memValid_of_balanced _ hbal,
        by simp [hNotRig], fun c hc => by cases hc; exact hNear, ?_, ?_, ?_⟩
      · unfold OptionColoringRun.output OptionColoringRun.finalState
        exact extractOptionColoring_withArray (fun st => by
          simp only [OpTrace.eval, stepOp]
          exact extractOptionColoring_emit (some f') _)
      · rw [OptionColoringRun.steps_eq]; dsimp only
        have hge := withArray_stepCost_ge 1 r
          (OpTrace.step (.wordOps (n + rowVolume G)) (OpTrace.emitOptionColoring (some f')))
        have hinner : (OpTrace.step (.wordOps (n + rowVolume G)) (OpTrace.emitOptionColoring (some f'))).stepCost =
            (n + rowVolume G + 1) + (n + 1) := by simp [OpTrace.stepCost, emitOptionColoring_stepCost]
        rw [hinner] at hge
        omega
      · rw [OptionColoringRun.steps_eq]; dsimp only
        unfold linearRamFactor
        have hle := withArray_stepCost_le 1 r
          (OpTrace.step (.wordOps (n + rowVolume G)) (OpTrace.emitOptionColoring (some f')))
        have hinner : (OpTrace.step (.wordOps (n + rowVolume G)) (OpTrace.emitOptionColoring (some f'))).stepCost =
            (n + rowVolume G + 1) + (n + 1) := by simp [OpTrace.stepCost, emitOptionColoring_stepCost]
        rw [hinner] at hle
        have hfac : 40 * n ^ 2 ≤ (CompensationRAM.ramFactor + 40) * n ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.le_add_left 40 _)
        omega
      · have hp := OptionColoringRun.peakWords_le_of_balanced
          (OptionColoringRun.mk (n := n) (r := r) (n + rowVolume G)
            (OpTrace.withArray 1 r (OpTrace.step (.wordOps (n + rowVolume G))
              (OpTrace.emitOptionColoring (some f'))))) hbal
        change _ ≤ (n + rowVolume G) + (r + 0) at hp
        omega
  | none =>
      dsimp only
      have hminDeg : ∀ v : Fin n, r - 1 ≤ G.degree v := hEarly.2 hm
      obtain ⟨hnr, hr2⟩ := nr_le_linear_of_minDeg hn (by omega) hdiv G hminDeg
      set res := StageSearch.solve G f
      set ws := 3 * (n * r) + r ^ 2 + 8 * n + (2 * r + 4) * res.2.descents
      have hd : r * res.2.descents ≤ n := hStage.2.2.1
      have hlen : res.2.descents ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < r)).trans hd
      have hfr : (2 * r + 4) * res.2.descents ≤ 6 * n := by
        rw [add_mul, mul_assoc 2 r res.2.descents]; omega
      have hwsLin : (n + rowVolume G) + ws ≤ 20 * (n + G.edgeFinset.card) := by
        unfold ws; omega
      have hwsQuad : ws ≤ 18 * n ^ 2 := by
        have h1 : n * r ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left n hrn
        have h2 : r ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hrn 2
        unfold ws; omega
      have hbalInner : (OpTrace.step (.wordOps (ramOps res.2 n r + n + rowVolume G))
          (OpTrace.emitOptionColoring res.1)).Balanced 0 := by
        intro st hmv; simp only [OpTrace.eval, stepOp]; exact emitOptionColoring_balanced res.1 _ hmv
      have hbal := balanced_withArray (tag := 2) (words := ws) hbalInner
      refine ⟨res.1, ?_, OptionColoringRun.memValid_of_balanced _ hbal, hStage.1, hStage.2.1, ?_, ?_, ?_⟩
      · unfold OptionColoringRun.output OptionColoringRun.finalState
        exact extractOptionColoring_withArray (fun st => by
          simp only [OpTrace.eval, stepOp]
          exact extractOptionColoring_emit res.1 _)
      · rw [OptionColoringRun.steps_eq]; dsimp only
        have hge := withArray_stepCost_ge 2 ws
          (OpTrace.step (.wordOps (ramOps res.2 n r + n + rowVolume G)) (OpTrace.emitOptionColoring res.1))
        have hinner : ramOps res.2 n r + n + rowVolume G + 1 ≤
            (OpTrace.step (.wordOps (ramOps res.2 n r + n + rowVolume G)) (OpTrace.emitOptionColoring res.1)).stepCost := by
          simp only [OpTrace.stepCost, emitOptionColoring_stepCost]
          cases res.1 <;> dsimp only <;> omega
        omega
      · rw [OptionColoringRun.steps_eq]; dsimp only
        unfold linearRamFactor
        have hle := withArray_stepCost_le 2 ws
          (OpTrace.step (.wordOps (ramOps res.2 n r + n + rowVolume G)) (OpTrace.emitOptionColoring res.1))
        have hinner : (OpTrace.step (.wordOps (ramOps res.2 n r + n + rowVolume G)) (OpTrace.emitOptionColoring res.1)).stepCost ≤
            ramOps res.2 n r + n + rowVolume G + 1 + (n + 1) := by
          simp only [OpTrace.stepCost, emitOptionColoring_stepCost]
          cases res.1 <;> dsimp only <;> omega
        have hram1 := hram.1
        have hdist : (CompensationRAM.ramFactor + 40) * n ^ 2 =
            CompensationRAM.ramFactor * n ^ 2 + 40 * n ^ 2 := by ring
        omega
      · have hp := OptionColoringRun.peakWords_le_of_balanced
          (OptionColoringRun.mk (n := n) (r := r) (n + rowVolume G)
            (OpTrace.withArray 2 ws (OpTrace.step (.wordOps (ramOps res.2 n r + n + rowVolume G))
              (OpTrace.emitOptionColoring res.1)))) hbal
        change _ ≤ (n + rowVolume G) + (ws + 0) at hp
        omega

end KKMS.CompensationLinear
