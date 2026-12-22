# Fast Equitable Coloring under the Strict Ore Bound and Algorithms at Equality

[![Lean 4 Quadruple-Kernel Verified](https://img.shields.io/badge/Lean%204-4%2F4%20Kernels%20%2B%20nanoda__bin%20(33%2C048%20decls)-brightgreen)](lean/audit/VERIFICATION_SUMMARY.md) [![Zero Sorry / Zero Custom Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-blue)](lean/COVERAGE.md)

**Version 4.1.0** · December 14, 2026 · [MIT](LICENSE)

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)

[Paper](main.pdf) · [Manuscript source](main.tex) · [Lean 4 formalization](lean/) · [Lean 4 coverage ledger](lean/COVERAGE.md) · [4-kernel audit summary](lean/audit/VERIFICATION_SUMMARY.md) · [Standalone implementation and finite tests](verify_kkms_ore_polytime.py) · [Sparse construction](sparse.py) · [Citation metadata](CITATION.cff)

An equitable coloring partitions a finite simple graph into independent classes whose sizes differ by at most one, counting empty classes. The Ore degree $\Theta$ is the largest sum of endpoint degrees on an edge, or zero on an edgeless graph. For order $rs$, an equal coloring has all classes of size $s$. A near coloring has one class of size $s-1$, one of size $s+1$ and all others of size $s$.

## Deterministic guarantees

Let $n$ and $m$ be the order and edge count, and $M=2n$. Set $h=|\{v:16d_G(v)\ge r\}|$. The table uses $1\le k<n$ or $3\le r<n$. The decision and construction results at equality include disconnected graphs. Construction includes a correct negative answer whenever no equitable coloring exists.

| Hypothesis | Output | Word operations | Words of space |
|---|---|---:|---:|
| $\Theta\le 2k-1$ | Equitable $k$-coloring | $O(kn^2)$ | $O(n+m)$ |
| $n=ks$, nonedge degree sums at least $2(n-k)-1$ in $J$ | $K_s$-factor of $J$ | $O(kn^2)$ | $O(n^2)$ |
| $\Theta\le 2r$ | Exact decision | $O(n+m)$ | $O(n+m)$ |
| $\Theta\le 2r$, equal coloring supplied | Rigidity or near coloring | $O(n^2)$ | $O(n+m)$ |
| $r=3$, $\Theta\le 6$ | Construction | $O(n^2)$ | $O(n^2)$ |
| $r=4$, $\Theta\le 8$ | Construction | $O(n^3)$ | $O(n^2)$ |
| $r=5$, $\Delta\le 5$ | Construction | $O(n^4)$ | $O(n^2)$ |
| $\Theta\le 2r$, ordinary components reduce to base cases | Construction | $O(rn^2)$ | $O(n^2)$ |
| $\Delta\le r$ | Construction | $O(M^{18}(1+rM)^{r-3})$ | $O(n^6)$ |
| $\Theta\le 2r$, $n\le 2r+1$ | Construction | $O(n+m)$ | $O(n+m)$ |
| $\Theta\le 2r$, $n>2r$, $h<n/16$ | Construction | $O(n+m+rh^2)$ | $O(n+m)$ |
| Same, $h\le r$ | Construction | $O(n+m)$ | $O(n+m)$ |

The strict algorithm resolves [Kierstead, Kostochka, Mydlarz and Szemeredi, Conjecture 5](https://doi.org/10.1007/s00493-010-2483-5) with the same time bound they gave under $\Delta<k$. It stores the active padding clique once per current node. Each padding row skips its owner in that shared list. The scan cost is unchanged and the total storage is $O(n+m)$ words. Complementation costs $O(n^2)$ time and words and needs no padding. The directed OHS 1 reduction and coloring together take $O(\min(k,n)n^2)$ time.

The word-RAM bounds use indexed rows and deterministic scans. Edge lists and adjacency lists can be checked in $O(n+m)$ time. Reading a full adjacency matrix adds $O(n^2)$ time. For promised coloring and decision inputs with palette at least $n$, distinct labels take $O(n)$ time and words with empty classes implicit. The Python edge-list routines read and validate the edges even on that branch.

## Decision, compensation and construction

A component is exceptional if it is $K_{r+1}$ or a complete bipartite graph of order $2r$ with odd shores. All others are ordinary. A graph is admissible if it satisfies $\Theta\le 2r$ and has no exceptional component.

1. A clique of order $r+1$ rules out proper coloring. Otherwise remove all $t$ exceptional bicliques, leaving $R$.
2. The only remaining negative case has exactly one such biclique, the order of $R$ divisible by $r$, and $R$ rigid. Rigidity means every proper $r$-coloring has equal sizes. The empty graph is rigid.
3. An odd-shore biclique contributes a singleton, a triple and $r-2$ pairs. Two or more such components can cancel their deviations. A single one can compensate unequal totals on $R$ or a near coloring constructed from equal totals on a nonrigid $R$.

Section 6 uses the [Ore rigidity theorem](https://doi.org/10.1016/j.jctb.2008.06.007) and [basic graph classification](https://doi.org/10.1007/s00493-010-2420-7) of Kierstead and Kostochka. Each fixed template tries a root once. A clique pivot either removes a whole clique or ends the test. A live minimum-degree check pays for the one possible failed pivot. General positive decisions outside the constructive domains use the [Wu and Peng Ore existence theorem](https://doi.org/10.5281/zenodo.25160806). At maximum degree at most $r$, the [Peng and Wu existence theorem](https://doi.org/10.5281/zenodo.25153755) also suffices. Section 9 constructs the ordinary colorings in this range without an equitable existence oracle.

Section 7 starts with a supplied equal coloring. Section 8 starts from the graph alone. Its reduction chain uses the first eligible high vertex or clique and stops at order $r$, order $2r$ or a strict Ore bound. In particular the reduction guarantee covers graphs in which each ordinary component has order at most $2r$ or Ore degree below $2r$. The implementation continues on supported residual instances.

Section 9 gives $O_r(n^{r+15})$ time for each fixed palette under $\Delta\le r$, and also $n^{O(1+s\log r)}$ for connected admissible inputs with $s=\lceil n/r\rceil\ge2$ under this bound. The exponent in the first bound depends on the palette. See [Wu and Peng on bounded clique number](https://doi.org/10.5281/zenodo.25155498) for a different regime.

Section 10 completes the linear algorithm through $n=2r+1$. At $2r+1$, leave a hole of degree at most $r$ so the rest admits a pairing. At most three shifts suffice before forming the unique triple. The four-color example requires three shifts for its specified pairing. For $n>2r$ and $h<n/16$, only a clique component of order $r+1$ prevents a coloring. Odd-shore components need no separate treatment in this branch. The initial proper coloring uses the strict algorithm with one extra color and Lemma 8.5. Each donor in a full class can move at most once. This differs from the degree-ordered displacement for strict inputs in [Wu and Peng, Theorem 2B](https://doi.org/10.5281/zenodo.25141386). The bound $h\le32m/r$ yields $O(n+m^2/r)$ time when $m<rn/512$.

For the single-hole walk, [Kostochka and Nakprasit, Theorem 2](https://doi.org/10.1016/j.tcs.2005.09.031) gives the prescribed count extension under the maximum-degree hypothesis. Section 8.4 treats conflicting edge insertions under the Ore bound and sums the work over the insertion sequence. The local exchanges in Sections 8.5, 8.9, 8.11 and 8.12 adapt [Peng and Wu, Lemmas 2.1, 2.2, 3.2 and 3.3](https://doi.org/10.5281/zenodo.24989368).

## Formal verification in Lean 4

The [`lean/`](lean/) directory contains a self-contained Lean 4 formalization (`leanprover/lean4:v4.35.0`, Mathlib revision `56a00585`) of all headline theorems, corollaries, propositions, and algorithmic lemmas of the paper, with **zero external mathematical hypotheses** (the Kierstead–Kostochka Ore existence theorem `KKOre.kierstead_kostochka_ore` is proved internally across the 42 SHA-256-locked `lean/KKOre/` files).

- **Footprint & Gates**: `147` Lean files (`105` `KKMS` + `42` `KKOre`), `165,702` lines (`source_sha256`: `9d7a97bd33a6e6a2792d2ceab911a334920dc1e910fdfa673138440190536e5f`), `45` closed headline specification gates in `KKMS.MainTheorem.verified_bundle.{u}` (each paired with an exact `*_rfl` proposition readback), and `390` registered audit targets.
- **Axiom & Construct Hygiene**: `0 sorry`, `0 admit`, `0 custom axioms`, `0 native_decide`, `0 sorryAx`, `0 unsafe`, `0 implemented_by`, `0 extern`, `0 partial`, `0 opaque`, and `0` linter disables. All `390/390` targets depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Computability & Execution**: All `20/20` top-level functional solvers satisfy `Lean.isNoncomputable = false` and execute concretely via `#eval`.
- **Quadruple-Kernel Verification (4/4 PASS)**:
  1. `lake --wfail build KKMS` — `0` errors, `0` warnings (`1,482` build jobs).
  2. `leanchecker --from-export` — PASS (`Lean default kernel accepts the solution`).
  3. `leanchecker-paranoid --from-export` — PASS (`Lean default kernel accepts the solution`).
  4. Independent Rust kernel `nanoda_bin` — PASS (`Checked 33048 declarations with no errors`; raw NDJSON export SHA-256 `c6d7539db3229c613196b185da95cf2b12cdbb4a0c66eee070067392c847d6f9`, gzip archive SHA-256 `cd5317d1e435d10a08df2f715e27313edc4a69875adb5cea36c6859a97228885`).
- **Scope Boundary**: Lean 4 formally proves mathematical correctness, genuine computability of the functional solvers, and bounds on memory-valid structured accounting traces (`OpSemantics.OpTrace`) and executed `CallTree` recurrences over `SimpleGraph (Fin n)` with `[DecidableRel G.Adj]`. Imperative adjacency-list memory layout, input parsing, and end-to-end word-RAM time and space complexity are established analytically in the manuscript and exercised by the Python reference implementations. See [`lean/COVERAGE.md`](lean/COVERAGE.md) and [`lean/audit/VERIFICATION_SUMMARY.md`](lean/audit/VERIFICATION_SUMMARY.md) for the complete theorem-by-theorem ledger and kernel logs.

To replay the static audit or full quadruple-kernel verification locally (requiring Lean `v4.35.0`, `leanexport`, `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin`):

```sh
cd lean && python3 check_lean.py --threads 8
```

## Build

Run `tectonic main.tex` in this directory. The bibliography is included in the source. No additional figures, data or external bibliographic database are required.

## Python interface

Use Python 3 and the standard library. Give one pair of distinct integer endpoints per undirected edge. Reversed duplicates are rejected. Vertices and colors are **zero-based**. Label vectors follow vertex order. Add one to a returned color for the paper's $[k]$ or $[r]$ convention.

| Entry point | Contract |
|---|---|
| `strict(n, edges, k)` | Returns equitable labels under the strict promise. |
| `decision(n, e, r)` | Returns a Boolean on the whole equality domain. |
| `compensate(g, f, r)` | Takes adjacency rows and a proper equal label vector. Returns near labels, or `None` if rigid. Build the rows with `rows(n, edges)`. |
| `exact(n, edges, r)` | Base construction for Theorems 1.7 and 1.8. Returns labels or `None` on a negative decision. A positive input outside the supported residual cases can raise `OutOfDomain`. |
| `sparse(n, edges, r)` from `sparse.py` | Theorem 1.9. Returns labels or `None` for an obstruction. For $n>2r+1$ and $16h\ge n$ it may raise `OutOfDomain` without testing equity. |
| `factor(n, e, k)` | Takes edges of $J$ and the number of cliques. Returns a list of vertex sets. Requires positive $n$, $k$ dividing $n$ and the stated nonedge bound. |
| `OutOfDomain` | The requested routine does not handle this instance. This exception is not a negative decision. |
| `Rejected` | An explicit input, certificate, invariant or budget check failed. |

The optional component report of Theorem 1.7 can be obtained from the component scan. `classify(g, r)` returns ordinary components and pairs of odd shores, or `(None, [])` for a forbidden clique. To list that clique, select a component of size $r+1$ with all degrees $r$ from `comps(g, range(len(g)))`. A single biclique report alone does not certify failure.

```python
from verify_kkms_ore_polytime import (
    OutOfDomain, Rejected, compensate, decision, exact, factor, rows, strict,
)

cycle = [(i, (i + 1) % 6) for i in range(6)]
labels = strict(6, cycle, 3)
near = compensate(rows(6, cycle), labels, 3)
complete = [(i, j) for i in range(6) for j in range(i + 1, 6)]
pairs = factor(6, complete, 3)

star = [(0, i) for i in range(1, 6)]
both = star + [(u + 6, v + 6) for u, v in star]
print(decision(6, star, 3), decision(12, both, 3))  # False True
print(exact(6, star, 3))                           # None
labels = exact(12, both, 3)
```

## Reproduction

### Small orders and few vertices of large degree

Run `python3 -B -W error check_sparse.py` from this directory. Compare the result with [the recorded output](sparse_checks.json). This script imports the local solver, so execute it with the script directory on the module path. No third-party packages are required.

- The matching oracle branches on leaving the least remaining vertex single or pairing it with each possible nonneighbor. It compares all 76,990 eligible labeled inputs with $3\le r<n\le 2r$ through six vertices, including 60 negative cases. The extra trials at $(n,r)=(6,3),(7,4)$ require length five.
- Given three fixed pairs and a hole of degree at most three, the test considers all $2^{18}$ choices of the other edges. Of these 75,861 satisfy the hypotheses of Lemma 10.2. The four-color example is checked by exploring all walks of length at most two and verifying a three-shift completion. The eleven-vertex example below is tested separately.
- With vertex 0 uncolored the script tests 141,152 valid graph, palette and coloring triples through order five, with palettes three and four. It checks every old count, totality and every edge, and adds a triangular prism for the circuit branch.
- Of 298 construction tests, 22 have forbidden cliques, 66 have regular or star components with isolated vertices, 18 use a star near a size threshold, 12 force two destinations, and 180 use randomly relabeled graphs with high-degree vertices. These cases force 96 donor displacements in total. The random generator uses seed 751273.

The two entry points test different hypotheses. For example take $K_{4,6}$ with sides $0,\ldots,3$ and $4,\ldots,9$, remove edge $(3,9)$ and add $(9,10)$. Add 166 isolated vertices. With $r=5$ the graph has $n=177$ and $h=11$. The component-based `exact` raises `OutOfDomain` on the eleven-vertex component. The routine `sparse` uses the full order and returns a coloring. On just the original eleven vertices, `sparse` now applies the $2r+1$ case and also succeeds.

The base `exact` routine retains the matrix implementation for the divisible pair case. The linear matching procedure is in `sparse`. The base `compensate` routine can build histograms before searching for a missing color. For the linear-space word-RAM bound, first check for a row of degree below $r-1$ as in Section 7. Python sets, temporary copies and diagnostic counters illustrate mathematical operations. Execution times and memory consumption in Python do not certify the indexed bounds.

### Base constructions

The archived base checks used Python 3.13.5 and 3.12.14. To reproduce them run both commands from this directory with either interpreter. No third-party packages or external data are needed.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_kkms_ore_polytime.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_kkms_ore_polytime.py
```

All four recorded runs exited 0 with zero stderr bytes and byte-identical JSON on stdout. The result had `status: "PASS"` and `ast_audit: [0, 0, 0, 0]`. The four counts cover `assert` statements, true division, floating-point or complex literals, and calls named `float`, `complex`, `eval`, `exec`, `compile` or `__import__`. The largest resident sizes observed in the two modes were 72.53 MiB on 3.13.5 and 80.31 MiB on 3.12.14. These figures describe whole interpreter runs in the test environment and do not measure the word-RAM space bound.

| Archived file | SHA-256 |
|---|---|
| Original `verify_kkms_ore_polytime.py` (4,856 lines, 173,753 bytes) | `9093ff04886f50b81eafa578a19e264fff8823c4bd7ce80ecbe64187a4e1c9ba` |
| [Raw JSON stdout](verification.json) (10,017 bytes, including the final newline) | `31fe35211a7f79ca586ed8c40efcaa7721e905f01193b55c44c7b899d4356648` |

The accompanying script corrects a comment on the 28-vertex circulant. Its SHA-256 is `bbceddfa9d58ae145d4b819f59679cc72820b5f1e00fd77184a9c63e736d783c`. Its parsed syntax tree agrees with that of the archived script. [Checksums](SHA256SUMS.txt) cover the supplied files.

### Recorded checks

| Test family | Coverage |
|---|---:|
| All labeled graphs of orders 1 through 6 | 33,867 |
| Strict runs on those graphs | 129,067 |
| Active subsets of a padding clique of order 0 through 8 | 511 |
| Equality runs with an independent partition oracle | 144,721, including 60 negatives and 0 disagreements |
| Independent compensation comparisons | 47,167 |
| Rooted clique checks against exhaustive omissions | 661,978 |
| Nonclique templates and single-edge deletions | 10 and 168 |
| Additional strict and equality stress inputs | 1,068 and 993 |
| Complement factors and direct compensation cases | 40 (32 with $k<n$ and 8 with $k=n$) and 20 |
| Three-color near states in the specified six-vertex family | 1,008 |
| Four-color near states | 34,552, including 5,364 with maximum degree five |
| Five-color tests | 2,400 seeded near states, 5 special cases and 120 construction inputs |
| Dense maximum-degree constructions, $r=3,\ldots,9$ | 506 |
| Planted near states at the same palettes | 350 (20, 30, 40, 50, 60, 70, 80) |
| Additional `exact` constructions at $r=6,7$ | 4, including disconnected compensation at seven |
| Vacancy shifts in Lemma 9.7 | 14 (12 new short class, 1 intermediate class, 1 retained contact case) |
| Integer descent identity checks | 2,560 |
| Negative controls | 31 |

The small sweep uses strict palettes from $\lfloor\Theta/2\rfloor+1$ through $n+1$ and eligible equality palettes from 3 through $\max(3,n+1)$. Restricted-growth words enumerate balanced partitions independently of the decision procedure. The rooted clique tests compare the chosen omissions in order. The four further maximum-degree examples include two modified bicliques, a six-regular bipartite circulant on 18 vertices and one $K_{7,7}$ together with a seven-regular bipartite circulant on 28 vertices. Two controls check `OutOfDomain` on positive Ore inputs at five and six colors.

### What the padding test checks

For every subset of the dummy vertices of a clique of order zero through eight, `padding_test` compares the implicit rows to those of an explicit induced graph, including the row lengths, order and inactive vertices. It also checks that every active dummy row uses the same backing tuple. The witness graphs have a fixed three-vertex path as their original part.

### What the shift tests check

After shifting the vacancy, `finish_after_shift` inspects all payer contacts in the current partition. If a payer misses a class, it recomputes a route to the vacancy, inserts the payer and balances the remaining side. The check runs before making a new helper or retesting the old root. The group check also requires the contacts assumed by the counting argument.

The 30-vertex case moves vertex 4 out of a class and makes that class available to vertex 19. In a 35-vertex case the same payer still sees the new short class but loses its sole contact in an intermediate class. A third case keeps the contacts and must continue to the two-color search. Eleven further cases use $2\le b\le12$ inaccessible colors. All fourteen call the near-coloring repair directly. They do not establish that the top-level insertion order produces those exact states. The suite does not enumerate all possible deletion histories, prescribed replays or collisions between requests.

The JSON separates test counts, calls, cumulative counters, per-call maxima and maximum-degree experiments. Selected counters include 1,135,477 strict candidate pops and 6,623 clique descents in compensation. These are finite checks of answers, witnesses and selected loop bounds. The all-orders proofs and word-RAM costs are in the manuscript.

### Comparing the two storage schemes

The separate [padding comparison](compare_padding.py) loads two independent copies of the solver and substitutes explicit clique rows for the shared rows in one copy. All coloring decisions use the same algorithm and scan order. The comparison checks the entire label vector and independently checks the label range, edge constraints and class sizes. The explicit reference is used only for testing.

```sh
python3 -I -B -W error compare_padding.py
```

[Recorded result](padding_comparison.json) from Python 3.13.5 and Python 3.12.14 with optimization enabled on the latter. Both returned byte-identical output. The 129,343 comparisons comprise the 129,067 strict runs on orders one through six, 240 seeded cases of orders 7 through 65, and 36 edgeless graphs or paths with $n=ks+1$, $s\in\{1,2,3\}$ and $k\in\{4,12,30,64,128,256\}$. There were 55,479 calls with nonempty padding, including 33,246 with $k-1$ padding vertices. These counts overlap the main suite. The general space proof is in Section 5.2 and the proof of Theorem 1.1.
