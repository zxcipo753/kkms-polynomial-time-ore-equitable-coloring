# Fast Equitable Coloring under the Strict Ore Bound and Algorithms at Equality

Qian Peng and Peiwei Wu

[Paper](main.pdf) · [Source](main.tex) · [Python implementation](verify_kkms_ore_polytime.py) · [Small and sparse instances](sparse.py) · [Lean coverage](lean/COVERAGE.md)

The [archived paper](https://doi.org/10.5281/zenodo.25539967) predates the one-matching argument in Lemma 9.2 and the fixed-palette time bound in Proposition 9.12. Both arguments are included here. The accompanying Lean sources and their [recorded check](lean/audit/lean_audit_report.json) cover the original schedule.

## Reading the paper

For the strict bound, Sections 2–4 complete a color class at a cut. Section 5 analyzes the whole recursion tree. At equality, Section 6 decides whether a coloring exists, Section 7 starts with an equal coloring and Sections 8–10 construct colorings from the graph under different hypotheses. Section 11 separates finite checks and formal statements from the word-RAM analysis.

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
| $\Delta\le r$, fixed $r$ | Construction (Proposition 9.12) | $O_r(n^{r-1})$ | $O(n^6)$ |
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

For fixed $r$, Section 9 improves the direct $O_r(n^{r+15})$ estimate to $O_r(n^{r-1})$ under $\Delta\le r$, and gives $n^{O(1+s\log r)}$ for connected admissible inputs with $s=\lceil n/r\rceil\ge2$ under this bound. The fixed-palette proof counts continuing exchanges over all unsuccessful requests for one helper at a saved state. Its exponent still depends on $r$. See [Wu and Peng on bounded clique number](https://doi.org/10.5281/zenodo.25155498) for a different regime.

Section 10 completes the linear algorithm through $n=2r+1$. At $2r+1$, leave a hole of degree at most $r$ so the rest admits a pairing. At most three shifts suffice before forming the unique triple. The four-color example requires three shifts for its specified pairing. For $n>2r$ and $h<n/16$, only a clique component of order $r+1$ prevents a coloring. Odd-shore components need no separate treatment in this branch. The initial proper coloring uses the strict algorithm with one extra color and Lemma 8.5. Each donor in a full class can move at most once. This differs from the degree-ordered displacement for strict inputs in [Wu and Peng, Theorem 2B](https://doi.org/10.5281/zenodo.25141386). The bound $h\le32m/r$ yields $O(n+m^2/r)$ time when $m<rn/512$.

For the single-hole walk, [Kostochka and Nakprasit, Theorem 2](https://doi.org/10.1016/j.tcs.2005.09.031) gives the prescribed count extension under the maximum-degree hypothesis. Section 8.4 treats conflicting edge insertions under the Ore bound and sums the work over the insertion sequence. The local exchanges in Sections 8.5, 8.9, 8.11 and 8.12 adapt [Peng and Wu, Lemmas 2.1, 2.2, 3.2 and 3.3](https://doi.org/10.5281/zenodo.24989368).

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

## Reproducing the comparisons

From this directory, use Python 3 with the standard library. The reference outputs here were obtained with CPython 3.13.5. The sparse tests import the local modules. Run them without isolated mode.

```sh
python3 -I -B -W error verify_kkms_ore_polytime.py > base.out
python3 -O -I -B -W error verify_kkms_ore_polytime.py > optimized.out
python3 -B -W error check_sparse.py > sparse.out
python3 -I -B -W error compare_padding.py > padding.out
cmp base.out verification.json
cmp optimized.out verification.json
cmp sparse.out sparse_checks.json
cmp padding.out padding_comparison.json
```

The base program retains a matrix implementation for the pair case. The linear pair algorithm is in `sparse.py`. The compensation reference can build histograms before looking for a missing color. The space bound of Section 7 first tests for a vertex of degree below $r-1$. Python sets, copies, recursion and counters illustrate the constructions. They do not implement the indexed cost model or the amortized schedule of Proposition 9.12.

The functions have different domains. For instance, delete $(3,9)$ from $K_{4,6}$ on shores $0,\ldots,3$ and $4,\ldots,9$, then add $(9,10)$. At $r=5$, `sparse` handles these eleven vertices directly and also succeeds after adding 166 isolates. With the isolates, `exact` can still encounter an unsupported eleven-vertex component.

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
| One inaccessible class in Lemma 9.2 | Six near colorings with one to three helpers |
| Integer descent identity checks | 2,560 |
| Negative controls | 31 |

The small sweep uses strict palettes from $\lfloor\Theta/2\rfloor+1$ through $n+1$ and eligible equality palettes from 3 through $\max(3,n+1)$. Restricted-growth words enumerate balanced partitions independently of the decision procedure. The rooted clique tests compare the chosen omissions in order. The four further maximum-degree examples include two modified bicliques, a six-regular bipartite circulant on 18 vertices and one $K_{7,7}$ together with a seven-regular bipartite circulant on 28 vertices. Two controls check `OutOfDomain` on positive Ore inputs at five and six colors.

### What the padding test checks

For every subset of the dummy vertices of a clique of order zero through eight, `padding_test` compares the implicit rows to those of an explicit induced graph, including the row lengths, order and inactive vertices. It also checks that every active dummy row uses the same backing tuple. The witness graphs have a fixed three-vertex path as their original part.

### What the shift tests check

After shifting the vacancy, `finish_after_shift` inspects all payer contacts in the current partition. If a payer misses a class, it recomputes a route to the vacancy, inserts the payer and balances the remaining side. The check runs before making a new helper or retesting the old root. The group check also requires the contacts assumed by the counting argument.

The 30-vertex case moves vertex 4 out of a class and makes that class available to vertex 19. In a 35-vertex case the same payer still sees the new short class but loses its sole contact in an intermediate class. A third case keeps the contacts and must continue to the two-color search. Eleven further cases use $2\le b\le12$ inaccessible colors. All fourteen call the near-coloring repair directly. They do not establish that the top-level insertion order produces those exact states. The suite does not enumerate all possible deletion histories, prescribed replays or collisions between requests.

### The matching and replay tests

In the one-inaccessible-class tests, each leaf has an unbalanced complete bipartite component. Depending on the extra edges, a helper endpoint either removes a double contact or supplies a new representative. The entries `single_switch`, `one_matching` and `contact_switch` in [the base results](verification.json) count events. A single instance can cause several events. The two-inaccessible-class tests reach prescribed replay. They give no evidence on the length of a succession of saved-order improvements.

[The padding comparison](compare_padding.py) substitutes explicit clique rows for shared rows in a second copy of the solver. The [results](padding_comparison.json) record cases on which the returned vectors agree and all edge and class-size checks pass. [The sparse checks](check_sparse.py) use a matching recursion for small orders, test insertion at a fixed hole and exercise the final displacements. See [their results](sparse_checks.json) for the denominators.

## Formal statements and file integrity

See [the coverage guide](lean/COVERAGE.md) for the statement map, toolchain, recorded proof checks and limitations. `SHA256SUMS.txt` gives checksums for all other files, relative to this directory. Check them with `shasum -a 256 -c SHA256SUMS.txt` before building or running the examples.

The project [license](LICENSE) is accompanied by the [Apache license](lean/KKOre/LICENSE) for the files bearing that notice in `lean/KKOre`. The attribution and source revision for the adapted equitable-coloring definitions are in [the source header](lean/KKOre/EquitableColoring.lean).
