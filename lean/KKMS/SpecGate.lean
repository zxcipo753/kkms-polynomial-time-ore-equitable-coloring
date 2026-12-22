module

public import KKMS.Spec
public import KKMS.ResourceSpec

@[expose] public section

/-!
# Independent Historical & Core Spec-Gate (`KKMS/SpecGate.lean`)

This module imports only the textbook and resource specifications (zero internal proof modules) and states the
headline theorems, corollaries, and propositions directly in textbook terms (with v4.1.0 memory-valid structured
accounting gates in `KKMS/SpecGateV4.lean`). The resource-bound clauses below certify formally proved abstract
resource/recurrence inequalities; imperative adjacency-list word-RAM execution correspondence is proved in the
manuscript text.
- **Theorem 1.1** (`Theorem1_StrictOreStmt`, `Theorem1_StrictOreExistenceStmt`):
  Deterministic `O(n^3)`-time (`StrictCost.Valid n`, uniformly in `k`) equitable `k`-coloring
  under `Θ(G) ≤ 2k - 1`, resolving the KKMS conjecture.
- **Corollary 1.4** (`Corollary1_4_CliqueFactorStmt`):
  Deterministic `O(n^3)`-time `K_s`-factor under `d_J(u) + d_J(v) ≥ 2(n - k) - 1`.
- **Corollary 1.5** (`Corollary1_5_DigraphOHS1Stmt`):
  Deterministic polynomial-time equitable acyclic partition under directed Ore condition OHS 1.
- **Proposition 1.6** (`Proposition1_6_SharpnessStmt`):
  Sharpness of `Θ(G) ≤ 2k - 1` via `K_{k+1}` and `K_{m, 2k - m}` (including trees `K_{1, 2k - 1}`).
- **Theorem 1.2** (`Theorem1_2_DecisionStmt`):
  Deterministic `O(n^3)`-time (`DecisionCost.Valid n`) exact decision of equitable
  `r`-colorability under `Θ(G) ≤ 2r` (`r ≥ 3`), including the exact obstruction criterion.
- **Theorem 1.3** (`Theorem1_3_ConstructionStmt`):
  Deterministic `O(n^20)`-time (`EqualityCost.Valid n`) construction or exact negative
  decision at equality `Θ(G) ≤ 2r` for (i) `r = 3`, (ii) `r = 4, Δ ≤ 4`, and (iii) ordinary
  components of order `≤ 2r` or strict Ore degree `< 2r`, with full biclique compensation.
- **Theorem 9.1** (`Theorem9_1_ImbalanceStmt`):
  Deterministic polynomial-time rigidity recognition or near `r`-coloring construction from
  any equal `r`-coloring under `Θ(G) ≤ 2r`, `r ≥ 3`.
- **Proposition 7.10** (`Proposition7_10_LimitExampleStmt`):
  The 12-vertex connected `K_4`-free graph with `Δ = 4, Θ = 8` ruling out fixed-vacancy
  3-class repair while admitting an equal 4-coloring after shifting vertex `6` into `S`.
-/

namespace KKMS.SpecGate

open SimpleGraph KKMS

/-- **Theorem 1.1 (Strict Ore bound — Constructive `O(n^3)` Algorithm, Uniform in `k`)**:
For every `n ≥ 1`, `k ≥ 1`, and simple graph `G` on `Fin n` with `Θ(G) ≤ 2k - 1`, a
deterministic algorithm computes a proper equitable `k`-coloring `c : Fin n → Fin k`
(satisfying both `|c⁻¹(i)| ≤ |c⁻¹(j)| + 1` and `|c⁻¹(i)| ∈ {⌊n/k⌋, ⌈n/k⌉}`) together with
verified cubic accounting (`StrictCost.Valid n`: `N < 2n`, `probes ≤ 512 N^3`,
`work ≤ 1024 N^3`, uniformly in `k`). -/
def Theorem1_StrictOreStmt : Prop :=
  ∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (Fin n → Fin k) × StrictCost),
    ∀ (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k),
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * k - 1) →
      let res := alg n k hn hk G
      IsEquitableColoring G k res.1 ∧
      IsEquitableColoringFloorCeil G k res.1 ∧
      res.2.Valid n

/-- **Theorem 1.1 (Universe-Polymorphic Existence on Arbitrary Finite Vertex Types)**. -/
def Theorem1_StrictOreExistenceStmt.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ},
    1 ≤ k →
    HasOreDegreeLe G (2 * k - 1) →
    ∃ c : V → Fin k, IsEquitableColoring G k c

/-- **Corollary 1.4 (Cubic-Time `K_s`-Factor)**:
For `n = k * s` (`k, s ≥ 1`), if every distinct nonadjacent pair `u, v` in `J` satisfies
`d_J(u) + d_J(v) ≥ 2 (n - k) - 1`, a deterministic algorithm finds a `K_s`-factor of `J`
with verified `O(n^3)` work (`StrictCost.Valid n` on the complement plus `n^2` complementation). -/
def Corollary1_4_CliqueFactorStmt : Prop :=
  ∃ (alg : ∀ (k s : ℕ), 1 ≤ k → 1 ≤ s →
      ∀ (J : SimpleGraph (Fin (k * s))) [DecidableRel J.Adj],
      (Fin (k * s) → Fin k) × StrictCost),
    ∀ (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s),
      ∀ (J : SimpleGraph (Fin (k * s))) [DecidableRel J.Adj],
      (∀ u v : Fin (k * s), u ≠ v → ¬ J.Adj u v →
        J.degree u + J.degree v + 1 ≥ 2 * (k * s - k)) →
      let res := alg k s hk hs J
      IsCliqueFactor J k s res.1 ∧ res.2.Valid (k * s)

/-- **Corollary 1.5 (Directed Ore Condition OHS 1)**:
For every loopless digraph `D` on `Fin n` (`n ≥ 1`), `k ≥ 2`, if `μ(x) + μ(y) < 2k` on every
arc `x → y`, a deterministic algorithm finds an equitable partition into `k` acyclic induced
subdigraphs using at most `n^2` vertex reordering moves and an `O(n^3)` equitable coloring
(`StrictCost.Valid n`). -/
def Corollary1_5_DigraphOHS1Stmt : Prop :=
  ∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 2 ≤ k →
      ∀ (D : LooplessDigraph (Fin n)) [DecidableRel D.adj],
      (Fin n → Fin k) × ℕ × StrictCost),
    ∀ (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k),
      ∀ (D : LooplessDigraph (Fin n)) [DecidableRel D.adj],
      (∀ x y : Fin n, D.adj x y → D.mu x + D.mu y < 2 * k) →
      let res := alg n k hn hk D
      IsEquitableAcyclicPartition D k res.1 ∧
      res.2.1 ≤ n ^ 2 ∧
      res.2.2.Valid n

/-- **Proposition 1.6 (Sharpness of Theorem 1.1)**:
For every `k ≥ 1`, the bound `Θ(G) ≤ 2k - 1` is sharp on connected graphs (both `K_{k+1}`
and `K_{m, 2k - m}` for every odd `m` with `1 ≤ m < 2k`), and in particular on trees of
order `2k` (the star `K_{1, 2k - 1}`). -/
def Proposition1_6_SharpnessStmt : Prop :=
  ∀ k : ℕ, 1 ≤ k →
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
     ¬ EquitablyColorable (completeBipartiteGraph (Fin 1) (Fin (2 * k - 1))) k)

/-- Exact structural obstruction predicate of Theorem 1.2:
either a `K_{r+1}` component exists, or removing all `t` odd-shore biclique components
leaves `R` with `t = 1`, `r ∣ |V(R)|`, and `R` rigid. -/
def HasEqualityObstruction {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : Prop :=
  (∃ C : G.ConnectedComponent, IsCliqueException G r C) ∨
    ((∃! C : G.ConnectedComponent, IsOddShoreBiclique G r C) ∧
      ∃ (_ : Fintype (ordinaryVertexSet G r)),
        IsRigid (G.induce (ordinaryVertexSet G r)) r)

/-- **Theorem 1.2 (Exact `O(n^3)` Decision at Equality)**:
For every `n ≥ 1`, `r ≥ 3`, and simple graph `G` on `Fin n` with `Θ(G) ≤ 2r`, a
deterministic algorithm decides equitable `r`-colorability in `O(n^3)` time
(`DecisionCost.Valid n`), returning `false` if and only if `HasEqualityObstruction G r`. -/
def Theorem1_2_DecisionStmt : Prop :=
  ∃ (alg : ∀ (n : ℕ) (_ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Bool × DecisionCost),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * r) →
      let res := alg n r G
      (res.1 = true ↔ EquitablyColorable G r) ∧
      (res.1 = false ↔ HasEqualityObstruction G r) ∧
      res.2.Valid n

/-- **Theorem 1.3 (Deterministic Polynomial-Time Construction at Equality)**:
For `n ≥ 1`, `r ≥ 3`, and `Θ(G) ≤ 2r`, a deterministic algorithm with verified `O(n^20)`
accounting (`EqualityCost.Valid n`) constructs an equitable `r`-coloring or correctly decides
that none exists (returning `none ↔ ¬ EquitablyColorable G r`) across all three guaranteed
domains:
(i) `r = 3`,
(ii) `r = 4` and `G.maxDegree ≤ 4`,
(iii) arbitrary `r ≥ 3` where every ordinary component has order `≤ 2r` or strict Ore degree
`< 2r`,
including full compensation for any number of odd-shore biclique components. -/
def Theorem1_3_ConstructionStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
      res.2.Valid n

/-- **Theorem 9.1 (Constructing Compensation from an Equal Coloring)**:
Given an equal `r`-coloring of a graph `G` with `Θ(G) ≤ 2r` and `r ≥ 3`, a deterministic
polynomial-time algorithm either certifies that `G` is rigid (`none`) or constructs a near
`r`-coloring (`some c'`), with verified polynomial accounting (`EqualityCost.Valid n`). -/
def Theorem9_1_ImbalanceStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (Fin n → Fin r) → Option (Fin n → Fin r) × EqualityCost),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (f : Fin n → Fin r),
      HasOreDegreeLe G (2 * r) →
      IsEqualColoring G r f →
      let res := alg n r G f
      (res.1 = none ↔ IsRigid G r) ∧
      (∀ c', res.1 = some c' → IsNearColoring G r c') ∧
      res.2.Valid n

/-- **Proposition 7.10 (12-Vertex Limit Example for Fixed-Vacancy Three-Class Repair)**:
`limitExampleGraph` is connected, `K_4`-free, has `Δ = 4` and `Θ = 8`, its initial coloring
`limitExampleInitColor` is a near 4-coloring, no equal 4-coloring agrees with
`limitExampleInitColor` on `X = {6,7,8}` or on `Y = {9,10,11}`, yet an equal 4-coloring
exists (obtained by shifting vertex `6` into `S`). -/
def Proposition7_10_LimitExampleStmt : Prop :=
  limitExampleGraph.Connected ∧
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
  (∃ c : Fin 12 → Fin 4, IsEqualColoring limitExampleGraph 4 c)


/-! ### Fast Equitable Coloring under the Strict Ore Bound and Algorithms at Equality

The original gates above retain their names for compatibility. The following numbering
is that of the supplied manuscript. -/

/-- Theorem 1.1. One run supplies the labeling, old cubic counters, indexed work and
linear workspace. The edge count refers to the unpadded graph. -/
def Theorem1_1_StrictOreSpaceStmt : Prop :=
  ∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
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
        res.2.time.pairChecks ≤ res.2.popBudget k

/-- Corollary 1.2. The complement is allowed an additional n² slots and operations. -/
def Corollary1_2_CliqueFactorSpaceStmt : Prop :=
  ∃ (alg : ∀ (k s : ℕ), 1 ≤ k → 1 ≤ s →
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
        n ^ 2 + res.2.indexedWork n k ≤ 4801 * k * n ^ 2

/-- Corollary 1.3. The ordering is part of the witness, so the graph charged to
the coloring step is determined by the input arcs and that ordering. -/
def Corollary1_3_DigraphOHS1Stmt : Prop :=
  ∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 2 ≤ k →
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
        res.2.1 ≤ n ^ 2 ∧ res.2.2.2.Valid n k back

/-- Every edge attains the threshold, and each example really has an edge. -/
def AttainsOre {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) : Prop :=
  (∃ u v, G.Adj u v) ∧ ∀ u v, G.Adj u v → G.degree u + G.degree v = b

def Proposition1_4_SharpnessStmt : Prop :=
  Proposition1_6_SharpnessStmt ∧
    ∀ k : ℕ, 1 ≤ k →
      AttainsOre (completeGraph (Fin (k + 1))) (2 * k) ∧
      (∀ m : ℕ, Odd m → 1 ≤ m → m < 2 * k →
        AttainsOre (completeBipartiteGraph (Fin m) (Fin (2 * k - m))) (2 * k)) ∧
      AttainsOre (completeBipartiteGraph (Fin 1) (Fin (2 * k - 1))) (2 * k)

/-- Theorem 1.5. The same Boolean answers the coloring and obstruction queries. -/
def Theorem1_5_LinearDecisionStmt : Prop :=
  ∃ (alg : ∀ (n _r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Bool × LinearDecisionCost),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * r) →
      let res := alg n r G
      (res.1 = true ↔ EquitablyColorable G r) ∧
      (res.1 = false ↔ HasEqualityObstruction G r) ∧
      res.2.Valid n r G.edgeFinset.card

/-- The displayed equal coloring after the vacancy shift in Section 8. -/
def shiftedColor (v : Fin 12) : Fin 4 :=
  match v.val with
  | 0 | 1 | 6 => 0
  | 2 | 3 | 4 => 1
  | 7 | 8 | 11 => 2
  | _ => 3

def Proposition8_10_LimitExampleStmt : Prop :=
  Proposition7_10_LimitExampleStmt ∧ IsEqualColoring limitExampleGraph 4 shiftedColor ∧
  colorClass shiftedColor 0 = {0,1,6} ∧ colorClass shiftedColor 1 = {2,3,4} ∧
  colorClass shiftedColor 2 = {7,8,11} ∧ colorClass shiftedColor 3 = {5,9,10} ∧
  limitExampleGraph.Adj 0 7 ∧ limitExampleGraph.degree 0 = 4 ∧ limitExampleGraph.degree 7 = 4

/-- Section 7. The returned solver's actual descent count and the total
area of n by r tables across the stages. Internal search operations are
still subject to the original EqualityCost bound. -/
def Theorem1_6_CompensationStagesStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (Fin n → Fin r) → Option (Fin n → Fin r) × EqualityCost),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r → r ∣ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin r),
      HasOreDegreeLe G (2 * r) → IsEqualColoring G r f →
      let res := alg n r G f
      (res.1 = none ↔ IsRigid G r) ∧
      (∀ c, res.1 = some c → IsNearColoring G r c) ∧
      res.2.Valid n ∧ r * res.2.descents ≤ n ∧
      (res.2.descents + 1) * (n * r) ≤ 2 * n ^ 2

/-- Theorem 1.7(iv). The computational domain on which this is guaranteed
is stated in KKMS.ChainGate, after the reduction driver has been defined. -/
def ReductionChainResult {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ)
    (res : Option (Fin n → Fin r) × EqualityCost) : Prop :=
  (res.1.isSome ↔ EquitablyColorable G r) ∧
  (∀ c, res.1 = some c → IsEquitableColoring G r c) ∧ res.2.Valid n

/-- Decision and identification of the exceptional bicliques in the
maximum-degree setting of Theorem 1.8. -/
def Theorem1_8_FixedDecisionStmt : Prop :=
  ∃ (alg : ∀ (n _r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Bool × LinearDecisionCost),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ r →
      let res := alg n r G
      (res.1 = true ↔ EquitablyColorable G r) ∧
      (res.1 = false ↔ HasEqualityObstruction G r) ∧
      res.2.Valid n r G.edgeFinset.card ∧
      ∀ C : G.ConnectedComponent, IsOddShoreBiclique G r C ↔
        Odd r ∧ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin r) (Fin r))

/-- A component vertex set and, for a biclique, its two shores. -/
abbrev ComponentReport (n : ℕ) :=
  Finset (Fin n) × Option (Finset (Fin n) × Finset (Fin n))

def ValidReport {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (e : ComponentReport n) : Prop :=
  ∃ C : G.ConnectedComponent, (∀ v, v ∈ e.1 ↔ v ∈ C.supp) ∧
    match e.2 with
    | none => IsCliqueException G r C ∧ e.1.card = r + 1 ∧
        ∀ u ∈ e.1, ∀ v ∈ e.1, u ≠ v → G.Adj u v
    | some (A, B) => IsOddShoreBiclique G r C ∧ e.1 = A ∪ B ∧
        Disjoint A B ∧ Odd A.card ∧ 1 ≤ A.card ∧ A.card < 2 * r ∧
        A.card + B.card = 2 * r ∧ (∀ a ∈ A, e.1.filter (G.Adj a) = B) ∧
        (∀ b ∈ B, e.1.filter (G.Adj b) = A) ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

/-- The optional component report in Theorem 1.7. This query is independent
of the existence and compensation queries. -/
def Theorem1_7_ComponentReportStmt : Prop :=
  ∃ (alg : ∀ (n _r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Option (ComponentReport n)),
    ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * r) →
      (alg n r G = none ↔ IsAdmissible G r) ∧
      ∀ e, alg n r G = some e → ValidReport G r e

/-- Section 7. The complete coloring contract together with quadratic
bounds on the indexed stages, matching probes, cycles and workspace. -/
def Theorem1_6_CompensationSearchStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (Fin n → Fin r) → Option (Fin n → Fin r) × CompensationBudget),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r → r ∣ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin r),
      HasOreDegreeLe G (2 * r) → IsEqualColoring G r f →
      let res := alg n r G f
      (res.1 = none ↔ IsRigid G r) ∧
      (∀ c, res.1 = some c → IsNearColoring G r c) ∧ res.2.Valid n r ∧
      res.2.work n r ≤ CompensationBudget.factor * n ^ 2 ∧
      res.2.words n r ≤ 20 * n ^ 2

/-- The five-color exit with one accessible class. A near result includes a
witness for a new move into its short class. -/
def Theorem1_7_SoloFiveStmt : Prop :=
  ∃ (alg : ∀ (n _s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Finset (Fin n) → Option (Fin n → Fin 5)),
    ∀ (n s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)),
      n = 5 * s → G.maxDegree ≤ 5 → G.CliqueFree 5 →
      S.card + 1 = s → (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
      (∀ x ∉ S, ∃ z ∈ S, G.Adj x z) →
      ∃ g, alg n s G S = some g ∧ (IsEqualColoring G 5 g ∨
        (IsNearColoring G 5 g ∧ (colorClass g 0).card + 1 = s ∧
          ∃ x, g x ≠ 0 ∧ ∀ y ∈ colorClass g 0, ¬ G.Adj x y))

/-- The initial move test, exact accessible set and child capacity at a
stalled phase. This gate concerns one phase, before payer exchanges. -/
def Theorem1_8_AccessPhaseStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
        ∀ x ∈ P, ∀ k ∈ A, ∃ y ∈ colorClass f k, G.Adj x y)

/-- Maximum matching and the exposed-set bound on the contact graph in Section 9. -/
def Theorem1_8_ContactMatchingStmt : Prop :=
  ∃ (alg : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
        (∀ x ∈ Z, p x ∈ D ∧ G.Adj (p x) x) → Set.InjOn p (↑Z : Set (Fin n)) → Z.card ≤ Y.card

/-- Theorem 1.1 word-RAM refinement: deterministic equitable `k`-coloring under
`Θ(G) ≤ 2k - 1` with explicit primitive RAM operations `≤ 400000 * min k n * n ^ 2`
and simultaneous live space `≤ 192 * (n + m + 1)` words (`2n` ops, `n + 1` words for `n ≤ k`). -/
def Theorem1_1_StrictOreRAMStmt : Prop :=
  ∃ (alg : ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (Fin n → Fin k) × ℕ × ℕ),
    ∀ (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasOreDegreeLe G (2 * k - 1) →
      let res := alg n k hn hk G
      IsEquitableColoring G k res.1 ∧ IsEquitableColoringFloorCeil G k res.1 ∧
        res.2.1 ≤ 400000 * min k n * n ^ 2 ∧
        res.2.2 ≤ 192 * (n + G.edgeFinset.card + 1) ∧
        (n ≤ k → res.2.1 = 2 * n ∧ res.2.2 = n + 1)

/-- Theorem 1.6 word-RAM refinement: quadratic `O(n^2)` time and `O(n^2)` live words
(uniformly in `r`) to certify rigidity or construct a near `r`-coloring from any equal coloring. -/
def Theorem1_6_CompensationRAMStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (Fin n → Fin r) → Option (Fin n → Fin r) × ℕ × ℕ),
    ∀ (n r : ℕ), 1 ≤ n → 3 ≤ r → r ∣ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin r),
      HasOreDegreeLe G (2 * r) → IsEqualColoring G r f →
      let res := alg n r G f
      (res.1 = none ↔ IsRigid G r) ∧
      (∀ c, res.1 = some c → IsNearColoring G r c) ∧
      res.2.1 ≤ (20 * CompensationBudget.factor + 32) * n ^ 2 ∧
      res.2.2 ≤ 20 * n ^ 2

/-- Theorem 1.7 full low-degree polynomial construction at equality `Θ(G) ≤ 2r` across all four
regimes `(i) r = 3` (`O(n^2)`), `(ii) unrestricted r = 4` (`O(n^3)`), `(iii) r = 5 ∧ Δ ≤ 5`
(`O(n^4)`), and `(iv) n ≤ r` (`O(n)`) or small/strict ordinary components (`O(rn^2)` for ALL
`r ≥ 3`, with zero `r = 4 ∨ r = 5` exemption!), with arbitrary biclique compensation, optional
component report, and `O(n^2)` live words. -/
def Theorem1_7_FullConstructionStmt : Prop :=
  ∃ (alg : ∀ (n r : ℕ), 3 ≤ r → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
        res.2.2.1 ≤ (20 * CompensationBudget.factor + 208) * r * n ^ 2)

/-- Theorem 1.8 full unconditional fixed-palette construction for ALL `r ≥ 3` and ALL graphs `G`
with `Δ(G) ≤ r`: exact decision (`none ↔ HasEqualityObstruction`), odd-shore `K_{r,r}`
characterization, `O(n)` time & space for `n ≤ r`, and tightened v4.0.0 `O(M^{18}(1 + rM)^{r - 3})`
(`O_r(n^{r + 15})`) time / `O(n^6)` words for `r < n`. -/
def Theorem1_8_FullConstructionStmt : Prop :=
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
        res.2.2 ≤ 516 * n ^ 6)

end KKMS.SpecGate
