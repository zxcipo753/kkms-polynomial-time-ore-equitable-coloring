module

public import KKMS.Spec
public import KKMS.ResourceSpec
public import KKMS.OpSemantics
public import KKMS.SpecGate

@[expose] public section

/-!
# Independent v4.1.0 Spec-Gate (`KKMS/SpecGateV4.lean`)

Imports ONLY pure textbook & accounting specifications (`KKMS.Spec`, `KKMS.ResourceSpec`,
`KKMS.OpSemantics`, `KKMS.SpecGate`) and ZERO internal proof modules.

Each gate below pairs:
1. **Unconditional mathematical & computable functional correctness** (zero external
   mathematical hypotheses; all 20 top-level solvers satisfy `Lean.isNoncomputable == false`
   and reconstruct outputs via `OpSemantics.OpTrace.eval`), including:
   - Verified end-move reordering history (`ValidReorderSeq`) for Corollary 1.3,
   - Verified ≤ 3-vertex shift path (`ValidShiftSeq`) and displacement bound for Lemma 10.2,
   - Generalized arbitrary-hole insertion (`Lemma8_5_MoveHoleOpStmt`) for Lemma 8.5,
   - Zero `r = 4, 5` exemption on Theorem 1.7(iv),
   - Full Section 10 coverage (Theorem 1.9(i)–(ii), Edge Corollary, Lemmas 10.1–10.2).
2. **Memory-valid structured accounting bounds** (`run.memValid = true`, strict positive
   allocations, LIFO tag-checked frees, zero saturating underflow, and explicit step/peak-word
   inequalities matching the manuscript's abstract resource recurrences).

**Scope boundary**: These gates verify mathematical correctness of the computable Lean 4
solvers together with their emitted structured accounting traces (`OpTrace` / `CallTree`).
Correspondence between abstract accounting charges and an imperative adjacency-list word-RAM
machine is established by the analysis in the manuscript text.
-/

namespace KKMS.SpecGate

open SimpleGraph KKMS KKMS.OpSemantics

/-- One valid end-move step in the Corollary 1.3 directed reordering reduction:
from an injective ordering `ord`, moves a vertex `v` having strictly more than `D.mu v`
incident backward arcs to either end (`0` or `n - 1`), preserving relative order of all
other vertices and strictly decreasing the total number of backward arcs. -/
def IsEndMoveStep {n : ℕ} (D : LooplessDigraph (Fin n)) [DecidableRel D.adj]
    (ord ord' : Fin n → Fin n) : Prop :=
  Function.Injective ord ∧ Function.Injective ord' ∧
  ∃ v : Fin n,
    D.mu v < (Finset.univ.filter (fun u => D.adj v u ∧ (ord u).val < (ord v).val)).card +
      (Finset.univ.filter (fun u => D.adj u v ∧ (ord v).val < (ord u).val)).card ∧
    ((ord' v).val = 0 ∨ (ord' v).val + 1 = n) ∧
    (∀ x y : Fin n, x ≠ v → y ≠ v → ((ord' x).val < (ord' y).val ↔ (ord x).val < (ord y).val)) ∧
    (∑ x : Fin n, (Finset.univ.filter (fun y => D.adj x y ∧ (ord' y).val < (ord' x).val)).card) <
    (∑ x : Fin n, (Finset.univ.filter (fun y => D.adj x y ∧ (ord y).val < (ord x).val)).card)

/-- A verified `m`-step sequence of end-moves transforming an injective initial ordering `ord₀`
into the terminal ordering `ord`. -/
inductive ValidReorderSeq {n : ℕ} (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] :
    ℕ → (Fin n → Fin n) → (Fin n → Fin n) → Prop where
  | refl {ord : Fin n → Fin n} (hinj : Function.Injective ord) : ValidReorderSeq D 0 ord ord
  | step {m : ℕ} {ord ord1 ord2 : Fin n → Fin n}
      (hstep : IsEndMoveStep D ord ord1)
      (hrest : ValidReorderSeq D m ord1 ord2) :
      ValidReorderSeq D (m + 1) ord ord2

/-- A verified `k`-shift insertion sequence transforming a coloring `f` of `G - hole` into
a coloring `c` of `G` along vertex chain `path = [w₁, ..., wₖ]`:
- `finish`: assigns `hole` a color `col` unused on `N_G(hole)` (`0` further shifts);
- `shift`: moves the hole from `hole` to `nxt ≠ hole` by copying `f nxt` into `hole`
  (valid because no other neighbor of `hole` carries color `f nxt`), then continues from `nxt`. -/
inductive ValidShiftSeq {n r : ℕ} (G : SimpleGraph (Fin n)) :
    Fin n → (Fin n → Fin r) → List (Fin n) → (Fin n → Fin r) → Prop where
  | finish {hole : Fin n} {f : Fin n → Fin r} {col : Fin r}
      (hfree : ∀ w : Fin n, G.Adj hole w → f w ≠ col) :
      ValidShiftSeq G hole f [] (Function.update f hole col)
  | shift {hole nxt : Fin n} {f c : Fin n → Fin r} {rest : List (Fin n)}
      (hne : nxt ≠ hole)
      (huniq : ∀ w : Fin n, w ≠ nxt → G.Adj hole w → f w ≠ f nxt)
      (hrest : ValidShiftSeq G nxt (Function.update f hole (f nxt)) rest c) :
      ValidShiftSeq G hole f (nxt :: rest) c

/-- **Theorem 1.1**: Equitable `k`-coloring under `Θ(G) ≤ 2k - 1`, with memory-valid
structured accounting `O(min(k, n) n^2)` steps and `O(n + m)` live words. -/
def Theorem1_1_StrictOreOpStmt : Prop :=
  ∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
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
        (n ≤ k → run.steps = 2 * n ∧ run.peakWords = n + 1)

/-- **Corollary 1.2**: `K_s`-factor under `d_J(u) + d_J(v) ≥ 2(n - k) - 1`, with memory-valid
structured accounting `O(k n^2)` steps and `O(n^2)` live words. -/
def Corollary1_2_CliqueFactorOpStmt : Prop :=
  ∃ (alg : ∀ (k s : ℕ), 1 ≤ k → 1 ≤ s →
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
        run.peakWords ≤ 600 * (k * s) ^ 2

/-- **Corollary 1.3**: Directed Ore condition OHS 1 with verified two-group initial order
`ord₀`, verified `moves`-step end-move sequence (`ValidReorderSeq D moves ord₀ ord`,
`moves < 2kn`), terminal backward-incidence bound `≤ D.mu v`, monochromatic forward arcs,
and `O(min(k, n) n^2)` structured accounting steps. -/
def Corollary1_3_DigraphOHS1OpStmt : Prop :=
  ∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 2 ≤ k →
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
        (n ≤ k → moves = 0 ∧ run.steps = 2 * n ∧ run.peakWords = n + 1)

/-- **Theorem 1.5**: Exact decision & obstruction equivalence at equality `Θ(G) ≤ 2r` (`r ≥ 3`),
with memory-valid linear structured accounting `O(n + m)` steps and words. -/
def Theorem1_5_LinearDecisionOpStmt : Prop :=
  ∃ (alg : ∀ (n _r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], DecisionRun),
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
        (n ≤ r → run.steps ≤ 40 * n ∧ run.peakWords ≤ 4 * n)

/-- **Theorem 1.6 (Linear Space)**: Rigidity certification or near `r`-coloring from any equal
`r`-coloring, with memory-valid structured accounting `O(n^2)` steps and `O(n + m)` live words. -/
def Theorem1_6_CompensationLinearOpStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
        run.peakWords ≤ 20 * (n + G.edgeFinset.card)

/-- **Theorem 1.7 (Textbook Domain, ZERO `r = 4 ∨ r = 5` exemption)**:
Across all four regimes `(i) r = 3`, `(ii) r = 4`, `(iii) r = 5 ∧ Δ ≤ 5`, and
`(iv) n ≤ r` or small/strict ordinary components, delivers exact construction/obstruction
equivalence, optional `ComponentReport`, `run.memValid = true`, and structured accounting
bounds (`O(n^2)`, `O(n^3)`, `O(n^4)`, and `O(r n^2)` on ALL `r ≥ 3` in regime (iv)). -/
def Theorem1_7_FullConstructionOpStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
          run.steps ≤ (20 * CompensationBudget.factor + 208) * r * n ^ 2)

/-- **Theorem 1.8 (Computable Fixed-Palette Construction, ALL `r ≥ 3`)**:
For ALL `r ≥ 3` and ALL `G` with `G.maxDegree ≤ r`, returns a memory-valid `OptionColoringRun`
compiled from the actual executed recursive `CallTree`s with tightened bounds
`O(M^{18}(1 + rM)^{r - 3})`, `O_r(n^{r + 15})`, `516 n^6` words, and connected-input
`n^{O(1 + s log r)}`. -/
def Theorem1_8_FixedPaletteOpStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
            run.steps ≤ 5 * (2 * n) ^ 18 * (1 + (2 * n) ^ 3) ^ (((n + r - 1) / r) * q)))

/-- **Theorem 1.9(i) (`n ≤ 2r + 1`)**: Linear structured accounting `O(n + m)` steps & words
(with exact `2n + 2` steps and `n + 1` words on the `n ≤ r` branch). -/
def Theorem1_9_SmallOrderOpStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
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
        run.peakWords ≤ 64 * (n + G.edgeFinset.card + 1)

/-- **Theorem 1.9(ii) (`n > 2r`, `h < n / 16`)**: Clique-only obstruction equivalence and
memory-valid structured accounting `O(n + m + r h^2)` steps (`O(n + m)` when `h ≤ r`) and
`O(n + m)` words. -/
def Theorem1_9_SparseHeavyOpStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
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
        run.peakWords ≤ 256 * (n + G.edgeFinset.card + 1)

/-- **Theorem 1.9(ii) Edge-Count Corollary**: Whenever `n > 2r`, `r ≥ 3`, `Θ(G) ≤ 2r`, and
`512 m < r n`, automatically `16 h < n` and structured accounting gives `O(n + m^2 / r)`
steps and `O(n + m)` words. -/
def Theorem1_9_EdgeCorollaryOpStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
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
        run.peakWords ≤ 256 * (n + G.edgeFinset.card + 1)

/-- **Lemma 10.1 (`lem:load`)**: Proper `r`-coloring on `h > r ≥ 3`, `Θ(F) ≤ 2r`, `K_{r+1}`-free
with every class of size `≤ ⌈h / (r + 1)⌉ + ⌊h / (r + 1)⌋ < 3h / r` and memory-valid
structured accounting `O(r h^2)` steps and `O(h + |E(F)|)` words. -/
def Lemma10_1_LoadOpStmt : Prop :=
  ∃ (alg : ∀ (h r : ℕ), r < h → 3 ≤ r →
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
        run.peakWords ≤ 200 * (h + F.edgeFinset.card + 1)

/-- **Lemma 10.2 (`lem:triple`, Verified ≤ 3-Shift Sequence & Exact Displacement)**:
At `n = 2r + 1` (`r ≥ 3`, `Θ(G) ≤ 2r`, `K_{r+1}`-free), inserting a vertex `v` of degree `≤ r`
into an equal `r`-coloring `f` of `G - v` produces an equitable `r`-coloring `c` via a
**verified shift sequence `ValidShiftSeq G v f path c`** of length `path.length = shifts ≤ 3`,
displacing at most `shifts ≤ 3` vertices of `G - v` (`((Finset.univ.erase v).filter (c · ≠ f ·)).card ≤ shifts`),
with memory-valid linear structured accounting `O(n + m)` steps and words. -/
def Lemma10_2_ThreeShiftOpStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
        run.peakWords ≤ 16 * (n + G.edgeFinset.card + 1)

/-- **Generalized Lemma 8.1 (`lem:pair`)**: For `r < n ≤ 2r`, `r ≥ 1`, any admissible graph `G`
with `Θ(G) ≤ 2r` is equitably `r`-colored with memory-valid linear structured accounting
`O(n + m)` steps and words. -/
def Lemma8_1_LinearPairOpStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ), 1 ≤ r →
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
        run.peakWords ≤ 16 * (n + G.edgeFinset.card + 1)

/-- **Generalized Lemma 8.5 (`lem:hole`, Arbitrary Prescribed Hole)**:
For any `n ≥ 1`, `r ≥ 3`, subset `V ⊆ univ`, prescribed hole `h0 ∈ V` (without requiring
`deg(h0) ≤ r`), `Θ(G[V]) ≤ 2r`, `K_{r+1}`-free `G[V]`, and proper `r`-coloring `c` of
`V \ {h0}`, computes a proper `r`-coloring `c'` of `V` and a color `col : Fin r` whose
class gains `+1` vertex while all other class sizes on `V` are unchanged, with memory-valid
linear structured accounting `O(n + m)` steps and words. -/
def Lemma8_5_MoveHoleOpStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
        run.peakWords ≤ 16 * (n + G.edgeFinset.card + 1)

end KKMS.SpecGate
