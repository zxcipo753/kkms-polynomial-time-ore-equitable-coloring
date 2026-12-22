module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-!
# Textbook Specification for `Cubic-Time Equitable Coloring under the Strict Ore Bound and Polynomial-Time Equality Algorithms`

This standalone specification module imports ONLY Mathlib (zero internal proof modules) and
defines every textbook concept appearing in the headline theorems, corollaries, and
propositions of the manuscript:
1. Proper, equitable, equal, and near `k`-colorings on finite `SimpleGraph V`.
2. Ore degree bound `HasOreDegreeLe G b` (`∀ u v, G.Adj u v → d(u) + d(v) ≤ b`).
3. Exceptional components (`K_{r+1}` and odd-shore bicliques `K_{m, 2r - m}` with odd `m`),
   admissibility, and rigidity (`IsRigid G r`).
4. Clique factors (`IsCliqueFactor J k s`) and loopless digraphs (`LooplessDigraph V`) with
   minimum semi-degree `μ(v) = min(d⁺(v), d⁻(v))` and equitable acyclic partitions.
5. Exact deterministic complexity accounting structures (`StrictCost`, `DecisionCost`,
   `EqualityCost`) matching Tables 1, 2, and 4 and Section 10 of the manuscript.
-/

namespace KKMS

open SimpleGraph

/-! ### 1. Graph Coloring, Ore Degree, Equality, Rigidity, and Admissibility -/

/-- The color class `c⁻¹(i)` of a map `c : V → Fin k`. -/
def colorClass {V : Type*} [Fintype V] {k : ℕ} (c : V → Fin k) (i : Fin k) : Finset V :=
  Finset.univ.filter (fun v => c v = i)

/-- A map `c : V → Fin k` is a proper `k`-coloring of `G`. -/
def IsProperColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ u v : V, G.Adj u v → c u ≠ c v

/-- Exact textbook definition of an equitable `k`-coloring of a finite simple graph:
a proper coloring `c : V → Fin k` whose color-class sizes differ by at most `1`. -/
def IsEquitableColoring {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (c : V → Fin k) : Prop :=
  IsProperColoring G k c ∧
    ∀ i j : Fin k, (colorClass c i).card ≤ (colorClass c j).card + 1

/-- Equivalent floor/ceiling formulation from Theorem 1.1:
`|c⁻¹(i)| ∈ {⌊n/k⌋, ⌈n/k⌉}` for every `i ∈ Fin k`. -/
def IsEquitableColoringFloorCeil {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (c : V → Fin k) : Prop :=
  IsProperColoring G k c ∧
    ∀ i : Fin k,
      (colorClass c i).card = Fintype.card V / k ∨
      (colorClass c i).card = (Fintype.card V + k - 1) / k

/-- Existence of an equitable `k`-coloring of `G`. -/
def EquitablyColorable {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsEquitableColoring G k c

/-- Computable decidability of adjacency on `completeBipartiteGraph α β`. -/
instance instDecidableRelCompleteBipartiteGraph {α β : Type*} :
    DecidableRel (completeBipartiteGraph α β).Adj := fun u v =>
  match u, v with
  | Sum.inl _, Sum.inl _ => isFalse (by simp [completeBipartiteGraph])
  | Sum.inl _, Sum.inr _ => isTrue (by simp [completeBipartiteGraph])
  | Sum.inr _, Sum.inl _ => isTrue (by simp [completeBipartiteGraph])
  | Sum.inr _, Sum.inr _ => isFalse (by simp [completeBipartiteGraph])

/-- Exact textbook Ore-degree bound `Θ(G) ≤ b`: every edge `uv` satisfies
`d_G(u) + d_G(v) ≤ b`. -/
def HasOreDegreeLe {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) : Prop :=
  ∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ b

/-- An equal `r`-coloring: a proper `r`-coloring in which all `r` classes have equal size. -/
def IsEqualColoring {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (c : V → Fin r) : Prop :=
  IsProperColoring G r c ∧
    ∀ i j : Fin r, (colorClass c i).card = (colorClass c j).card

/-- A near `r`-coloring: a proper `r`-coloring with one short class `iS` of size `s - 1`,
one large class `iL` of size `s + 1`, and all remaining classes of size `s`. -/
def IsNearColoring {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (c : V → Fin r) : Prop :=
  IsProperColoring G r c ∧
    ∃ (s : ℕ) (iS iL : Fin r), iS ≠ iL ∧
      (colorClass c iS).card + 1 = s ∧
      (colorClass c iL).card = s + 1 ∧
      ∀ j : Fin r, j ≠ iS → j ≠ iL → (colorClass c j).card = s

/-- Rigidity at order divisible by `r`: `G` has order divisible by `r`, is properly
`r`-colorable, and every proper `r`-coloring of `G` has equal class sizes.
Note: the empty graph of order `0` is rigid for every `r`. -/
def IsRigid {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : Prop :=
  r ∣ Fintype.card V ∧
    (∃ c : V → Fin r, IsProperColoring G r c) ∧
    ∀ c : V → Fin r, IsProperColoring G r c → IsEqualColoring G r c

/-- A connected component `C` of `G` is a clique `K_{r+1}`. -/
def IsCliqueException {V : Type*} (G : SimpleGraph V) (r : ℕ)
    (C : G.ConnectedComponent) : Prop :=
  Nonempty (G.induce C.supp ≃g completeGraph (Fin (r + 1)))

/-- A connected component `C` of `G` is an odd-shore biclique `K_{m, 2r - m}` with odd `m`
and `1 ≤ m < 2r`. -/
def IsOddShoreBiclique {V : Type*} (G : SimpleGraph V) (r : ℕ)
    (C : G.ConnectedComponent) : Prop :=
  ∃ m : ℕ, Odd m ∧ 1 ≤ m ∧ m < 2 * r ∧
    Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin m) (Fin (2 * r - m)))

/-- A connected component is exceptional if it is `K_{r+1}` or an odd-shore biclique. -/
def IsExceptionalComponent {V : Type*} (G : SimpleGraph V) (r : ℕ)
    (C : G.ConnectedComponent) : Prop :=
  IsCliqueException G r C ∨ IsOddShoreBiclique G r C

/-- A finite simple graph is `r`-admissible if `Θ(G) ≤ 2r` and it has no exceptional
component. -/
def IsAdmissible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) : Prop :=
  HasOreDegreeLe G (2 * r) ∧
    ∀ C : G.ConnectedComponent, ¬ IsExceptionalComponent G r C

/-- The set of vertices belonging to ordinary (non-odd-shore-biclique) components of `G`. -/
def ordinaryVertexSet {V : Type*} (G : SimpleGraph V) (r : ℕ) : Set V :=
  {v : V | ¬ IsOddShoreBiclique G r (G.connectedComponentMk v)}

/-! ### 2. Clique Factors and Loopless Digraphs (Corollaries 1.4 and 1.5) -/

/-- A partition `f : V → Fin k` is a `K_s`-factor of `J` if each class has size `s` and
forms a clique in `J`. -/
def IsCliqueFactor {V : Type*} [Fintype V] (J : SimpleGraph V) (k s : ℕ)
    (f : V → Fin k) : Prop :=
  (∀ i : Fin k, (colorClass f i).card = s) ∧
    ∀ u v : V, u ≠ v → f u = f v → J.Adj u v

/-- A loopless directed graph on vertex set `V`. -/
structure LooplessDigraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v : V, ¬ adj v v

/-- Out-degree of vertex `v` in a finite loopless digraph. -/
def LooplessDigraph.outDegree {V : Type*} [Fintype V]
    (D : LooplessDigraph V) [DecidableRel D.adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun w => D.adj v w)).card

/-- In-degree of vertex `v` in a finite loopless digraph. -/
def LooplessDigraph.inDegree {V : Type*} [Fintype V]
    (D : LooplessDigraph V) [DecidableRel D.adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun u => D.adj u v)).card

/-- Minimum semi-degree `μ(v) = min(d⁺(v), d⁻(v))` (Corollary 1.5). -/
def LooplessDigraph.mu {V : Type*} [Fintype V]
    (D : LooplessDigraph V) [DecidableRel D.adj] (v : V) : ℕ :=
  min (D.outDegree v) (D.inDegree v)

/-- Directed walk of length `m` inside a vertex subset `S`. -/
inductive DigraphPathIn {V : Type*} (D : LooplessDigraph V) (S : Set V) :
    V → V → ℕ → Prop
  | step {u v : V} : u ∈ S → v ∈ S → D.adj u v → DigraphPathIn D S u v 1
  | cons {u v w : V} {m : ℕ} :
      u ∈ S → D.adj u v → DigraphPathIn D S v w m → DigraphPathIn D S u w (m + 1)

/-- The induced subdigraph on `S` is acyclic (contains no directed cycle of length `≥ 1`). -/
def IsAcyclicOn {V : Type*} (D : LooplessDigraph V) (S : Set V) : Prop :=
  ∀ v : V, ∀ m : ℕ, 1 ≤ m → ¬ DigraphPathIn D S v v m

/-- An equitable partition of `V` into `k` acyclic induced subdigraphs of `D`. -/
def IsEquitableAcyclicPartition {V : Type*} [Fintype V]
    (D : LooplessDigraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  (∀ i : Fin k, IsAcyclicOn D {v : V | c v = i}) ∧
    ∀ i j : Fin k, (colorClass c i).card ≤ (colorClass c j).card + 1

/-! ### 3. Deterministic Complexity Accounting Structures (Tables 1, 2, 4 & Section 10) -/

/-- Exact counter ledger for the strict Ore cubic-time algorithm (Table 2, Lemma 5.3). -/
structure StrictCost where
  paddedN : ℕ
  nodes : ℕ
  widths : ℕ
  crossings : ℕ
  gains : ℕ
  fullShifts : ℕ
  shortRounds : ℕ
  rounds : ℕ
  moves : ℕ
  shifts : ℕ
  steps : ℕ
  pairChecks : ℕ
  shortCharge : ℕ
  probes : ℕ
  work : ℕ
  deriving DecidableEq, Repr

/-- Exact validation predicate matching Table 2 and `Counts.validate` of the manuscript,
uniform in the palette `k`. -/
def StrictCost.Valid (c : StrictCost) (n : ℕ) : Prop :=
  let N := c.paddedN
  N < 2 * n ∧
  c.nodes ≤ 2 * N ∧
  c.widths ≤ 2 * N ∧
  c.crossings ≤ N ^ 2 ∧
  c.gains ≤ 3 * N ^ 2 ∧
  c.fullShifts ≤ c.gains ∧
  c.shortRounds ≤ 24 * N ^ 2 ∧
  c.rounds ≤ 32 * N ^ 2 ∧
  c.moves ≤ c.rounds ∧
  c.moves ≤ c.shifts ∧
  c.shifts ≤ 80 * N ^ 2 ∧
  c.steps ≤ 12 * N ∧
  c.pairChecks ≤ c.shortCharge ∧
  c.shortCharge ≤ 24 * N ^ 3 ∧
  c.probes ≤ 512 * N ^ 3 ∧
  c.work ≤ 1024 * N ^ 3

/-- Exact counter ledger for the `O(n^3)` equality decision algorithm (Section 10). -/
structure DecisionCost where
  templateTrials : ℕ
  scans : ℕ
  probes : ℕ
  deriving DecidableEq, Repr

/-- Exact validation predicate matching Section 10 (`Ledger.validate_decision`):
`T ≤ 2^30 n`, `S ≤ 4 n`, `P ≤ n S + ⌊n^3 / 2⌋ + 11 T` (`O(n^3)` uniformly in `r`). -/
def DecisionCost.Valid (c : DecisionCost) (n : ℕ) : Prop :=
  c.templateTrials ≤ 2 ^ 30 * n ∧
  c.scans ≤ 4 * n ∧
  c.probes ≤ n * c.scans + n ^ 3 / 2 + 11 * c.templateTrials

/-- Exact counter ledger for equality construction (Table 4 & Theorem 1.3). -/
structure EqualityCost where
  reductions : ℕ
  pairAugmentations : ℕ
  strictCalls : ℕ
  insertions : ℕ
  threeColorChildren : ℕ
  nearRepairs : ℕ
  movePaths : ℕ
  circuitStarts : ℕ
  vacancyShifts : ℕ
  fourAccessCalls : ℕ
  cleaningExchanges : ℕ
  replacementBicliques : ℕ
  triangleRemovals : ℕ
  candidateEdits : ℕ
  orientTransitions : ℕ
  rigidityCalls : ℕ
  templateTrials : ℕ
  descents : ℕ
  endpointRotations : ℕ
  portRecolorings : ℕ
  switchStates : ℕ
  probes : ℕ
  scans : ℕ
  wordOps : ℕ
  deriving DecidableEq, Repr

/-- Exact validation predicate matching Table 4 (`M = 2 n`) plus the `O(n^20)` word bound. -/
def EqualityCost.Valid (c : EqualityCost) (n : ℕ) : Prop :=
  let M := 2 * n
  c.reductions ≤ M ∧
  c.pairAugmentations ≤ M ∧
  c.strictCalls ≤ M ∧
  c.insertions ≤ M ^ 2 ∧
  c.threeColorChildren ≤ M ^ 2 ∧
  c.nearRepairs ≤ c.insertions ∧
  c.movePaths ≤ c.nearRepairs ∧
  c.circuitStarts ≤ M ^ 3 ∧
  c.vacancyShifts ≤ M ^ 3 ∧
  c.fourAccessCalls ≤ 2 * M ^ 2 ∧
  c.cleaningExchanges ≤ M ^ 4 ∧
  c.replacementBicliques ≤ c.cleaningExchanges ∧
  c.triangleRemovals ≤ M ^ 3 ∧
  c.candidateEdits ≤ 64 * M ^ 8 ∧
  c.orientTransitions ≤ 256 * M ^ 11 ∧
  c.rigidityCalls ≤ 16 * M ^ 3 ∧
  c.templateTrials ≤ 2 ^ 42 * M ^ 6 ∧
  c.descents ≤ M ∧
  c.endpointRotations ≤ c.descents ∧
  c.portRecolorings ≤ c.descents ∧
  c.switchStates ≤ 16 * M ^ 7 ∧
  c.probes ≤ 2 ^ 50 * M ^ 12 ∧
  c.scans ≤ 2 ^ 50 * M ^ 12 ∧
  c.wordOps ≤ 2 ^ 60 * M ^ 20

/-! ### 4. Explicit 12-Vertex Limit Example Graph (Proposition 7.10) -/

/-- The 12-vertex `K_4`-free graph of Proposition 7.10 with `Δ = 4`, `Θ = 8`,
and initial near 4-coloring `S = {0,1}`, `L = {2,3,4,5}`, `X = {6,7,8}`, `Y = {9,10,11}`. -/
def limitExampleAdj (u v : Fin 12) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  -- Join {2,3,4} completely to {0,7,9,10}
  ((a = 0 ∧ (b = 2 ∨ b = 3 ∨ b = 4)) ∨
   ((a = 2 ∨ a = 3 ∨ a = 4) ∧ (b = 7 ∨ b = 9 ∨ b = 10)) ∨
   -- Edge 07
   (a = 0 ∧ b = 7) ∨
   -- Triangles {1,5,8} and {1,5,11}
   (a = 1 ∧ (b = 5 ∨ b = 8 ∨ b = 11)) ∨
   (a = 5 ∧ (b = 8 ∨ b = 11)) ∨
   -- Edges {6,9}, {6,11}
   (a = 6 ∧ (b = 9 ∨ b = 11)))

/-- The 12-vertex simple graph of Proposition 7.10. -/
def limitExampleGraph : SimpleGraph (Fin 12) where
  Adj u v := limitExampleAdj u v = true
  symm := ⟨fun u v h => by
    simpa [limitExampleAdj, Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun u h => by
    simp [limitExampleAdj] at h
    omega⟩

instance : DecidableRel limitExampleGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (limitExampleAdj u v = true))

/-- Initial near 4-coloring of `limitExampleGraph`:
`S = {0,1}` (color 0), `L = {2,3,4,5}` (color 1), `X = {6,7,8}` (color 2),
`Y = {9,10,11}` (color 3). -/
def limitExampleInitColor (v : Fin 12) : Fin 4 :=
  if v.val < 2 then 0
  else if v.val < 6 then 1
  else if v.val < 9 then 2
  else 3

end KKMS
