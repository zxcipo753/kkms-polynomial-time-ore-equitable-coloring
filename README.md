# Cubic-Time Equitable Coloring under the Strict Ore Bound and Polynomial-Time Equality Algorithms

**Version 2.0.0** · December 12, 2026 · MIT

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, [email](mailto:qianpeng@student.unimelb.edu.au)) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Standalone implementation](verify_kkms_ore_polytime.py)

An equitable coloring is proper and its class sizes differ by at most one, counting empty classes. The Ore degree Θ is the maximum endpoint degree sum over the edges, or zero for an edgeless graph.

| Promise on an n-vertex simple graph | Deterministic result | Word time | Words of space |
|---|---|---:|---:|
| Θ ≤ 2k − 1, k ≥ 1 | Equitable k-coloring | O(n³) | O(n²) |
| Θ ≤ 2r, r ≥ 3 | Exact decision | O(n³) | O(n²) |
| Θ ≤ 6, r = 3 | Coloring or correct negative | O(n²⁰) | O(n⁴) |
| Δ ≤ 4, r = 4 | Coloring or correct negative | O(n²⁰) | O(n⁴) |
| Θ ≤ 2r, r ≥ 3, ordinary components reduce to Section 6 base cases | Coloring or correct negative | O(n²⁰) | O(n⁴) |

The strict algorithm resolves KKMS Conjecture 5 uniformly in the palette size. For n = ks it also constructs a clique factor of order-s cliques in the complement. The last row includes inputs where every ordinary component has order at most 2r or satisfies Θ < 2r.

## Exact decision at equality

For every n ≥ 1 and r ≥ 3 under Θ ≤ 2r, `decision` takes deterministic O(n³) time and O(n²) words. A clique of order r + 1 forces a negative answer. Otherwise remove the t complete bipartite components of order 2r with odd shores. The answer is negative exactly when t = 1, the remaining order is divisible by r, and every proper r-coloring of the remainder has equal class sizes. The empty remainder is rigid.

Sections 8 and 10 give the algorithm and proof. A degree above r rules out rigidity. For r in {3, 4, 5}, each fixed connected template tries each surviving root once. Deletion cannot create an induced copy at a failed root. With the restricted rows available this takes O(n) time and O(n) additional space. For cliques, a vertex of degree r − 1 has only its closed neighborhood as a candidate. At degree r the omitted neighbor must belong to every missing pair in the neighborhood. Intersecting those pairs yields at most two candidates per vertex. Listing them once costs O(nr²), and scanning them for deletion costs O(nr). The decision code uses an adjacency matrix, ordered lists and indexed flags throughout.

Kierstead and Kostochka give the [disconnected criterion and rigidity characterization](https://doi.org/10.1016/j.jctb.2008.06.007) in Theorems 10 and 22 and Lemma 23. Their [maximum-degree classification](https://doi.org/10.1007/s00493-010-2420-7) supplies Theorem 4, Proposition 1, Lemmas 1 and 8, Corollary 3 and Figures 1–3. Section 8 proves proper r-colorability separately by low-degree deletion, Brooks' theorem and reverse greedy insertion. The negative answers require no equitable existence theorem. For positive answers beyond Theorem 1.3 we use the [main theorem of Wu and Peng, Section 1](https://doi.org/10.5281/zenodo.25112948) only for equitable colorings of ordinary components. When Δ ≤ r, [Peng and Wu, Theorem A, Section 1](https://doi.org/10.5281/zenodo.25111901) suffices. Section 9 constructs the imbalance needed for compensation.

## Python interface

Use Python 3 and the standard library. Supply a positive integer order, one pair of distinct integer endpoints per edge on vertices `0, ..., n-1`, and an integer palette in the stated range. The solvers reject repeated undirected edges. Returned label lists follow vertex order and use labels starting at 1. Palettes at least n use distinct labels with empty classes implicit.

```python
from verify_kkms_ore_polytime import (
    Counts, Ledger, equitable, decision, exact,
    verify_classes, verify_obstruction,
)

edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]
counts = Counts()
colors = equitable(6, edges, 3, counts=counts)
verify_classes(6, edges, 3, colors)

# A single odd-shore biclique fails. Two copies compensate.
star = [(0, v) for v in range(1, 6)]
both = star + [(u + 6, v + 6) for u, v in star]
print(decision(6, star, 3), decision(12, both, 3))  # False True
ledger = Ledger()
colors = exact(12, both, 3, log=ledger)
verify_classes(12, both, 3, colors)
tag = exact(12, both, 3, report=True)
verify_obstruction(12, both, 3, tag)
```

| Entry point | Contract |
|---|---|
| `equitable(n, edges, k, counts=None)` | Returns labels under the strict promise. |
| `decision(n, edges, r, log=None)` | Returns a Boolean on the entire equality domain in deterministic cubic time and quadratic space. |
| `exact(n, edges, r, report=False, log=None)` | Returns labels or `None` for a true negative. Outside the guaranteed domains an affirmative instance can raise `ConstructionGap` when the sufficient repair search is exhausted. |
| `exact(..., report=True)` | Returns an exceptional component when present, as `("clique", vertices)` or `("odd", shore1, shore2)`. Otherwise construction has the same scope. A biclique report alone can occur on a colorable graph. |

Use a fresh `Counts()` for each strict call and a fresh `Ledger()` for each equality call if recording events. `Rejected` signals a failed input, certificate, invariant or budget check. Preserve the edge list for separate certificate checks if the solver consumes a one-shot iterable.

## Reproduction

Run both commands from this directory. No packages or data files are required.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_kkms_ore_polytime.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_kkms_ore_polytime.py
```

The recorded runs both exited 0 with empty stderr and byte-identical stdout. The SHA-256 of stdout was `ecc6b29a2dc0075b91f8ea0b89cca6a3f361805ac240a8bad34bcb43f42fec74`.

The sweep covers every labeled simple graph of orders 1 through 6. Strict palettes range from ⌊Θ/2⌋ + 1 through n + 1. Equality palettes run from 3 through max(3, n + 1) subject to Θ ≤ 2r. At these orders the ordinary components need only the singleton or pairing base cases.

- An independent restricted-growth enumeration precomputes all balanced partitions up to permutation of the colors. A partition is proper exactly when its within-class pairs avoid the input edges. This test calls neither `classify` nor `decision`. It agreed with `decision` on all 144,721 instances, including all 60 negatives. The suite also checked their component reports.
- The clique test compared the candidate sets with brute-force r-subsets on all 141,872 cases with Δ ≤ r, including 108,005 with r ≤ n. In 44 cases a forbidden clique of order r + 1 triggered the required rejection. Taking the union over single-vertex deletions from that clique recovers all r-cliques. There were zero disagreements. The ten fixed template profiles use independent-set masks only in the tests.
- Starting from equal colorings, `imbalance` completed one component descent, six clique descents and one square descent. The word `0123102301231023` on the square of the 16-cycle forced one endpoint rotation. Each port outcome occurred once, covering a free recoloring, even and odd paths, reaching the second port and dropping the added edge, and branching after even and odd prefixes. Every lifted near coloring was checked.
- Two regressions enter through `try_moves`. With one accessible class, nine exchanges reached eight replacement bicliques and used one three-color child. Adding four diamonds and edges (14,19), (14,23), (14,27) to the twelve-vertex example gave a 28-vertex graph with Δ = 5 and Θ = 8. The generic search repaired it with one vacancy shift and 3,355 candidate edits.
- A control injected `ConstructionGap` after three pair augmentations on a six-vertex path. It observed one successful ledger validation before the same exception propagated. This checks the exit path and supplies no example of natural exhaustion.

| Counter group | Scope |
|---|---|
| Strict | `Counts.validate` uses padded order N. Private tests, probes and weighted event charges have ceilings 24N³, 512N³ and 1024N³. Section 5 bounds the remaining word operations separately. The displayed maxima are coordinatewise. |
| Decision | `Ledger.validate_decision` checks at most one rigidity call, T ≤ 2³⁰n template trials, S ≤ 4n row scans and P ≤ nS + ⌊n³/2⌋ + 11T probes. |
| Construction | `Ledger.validate` uses M = 2n, including on `ConstructionGap`. Additional runs count outer calls. Three-color children validate their own ledgers. The branch regressions are reported separately. |
| Four-color near tests | Access counts correspond to one, two and three accessible classes. A repair can restart with increased access. |

### Recorded counter report

```text
PASS
AST eval/exec/compile/__import__ 0/0/0/0
semantic and budget negative controls 34
injected ConstructionGap / validated before propagation 1 1
labeled graphs 33867 runs 129067 shifts 46663 probes 31012981
quota instances 1164 tight-edge charge checked
adversarial and seeded runs 531 max nodes/rounds/shifts/steps/probes 42 173 166 370 13756666
batch moves / short exchanges / openings / peels / backups 3 13 12 158 1
strict stress probes / rounds / full shifts / short rounds / private tests / work 49344032 6514 1159 4823 26 279776848
equality labeled graphs / runs / CLW / tight 33867 144721 141872 16183
equality YES / clique NO / parity NO / augmentations 144661 44 16 285956
partition oracle / NO / disagreements 144721 60 0
clique lists / r <= n / forbidden / disagreements 141872 108005 44 0
rigid template profiles 10
five-color mutual-switch search states 2
direct tests of triple repair, circuit, imbalance, square, ports and vacancy passed
branches component/clique/square/turn 1 6 1 1 ports free/even/odd/drop/branch-even/odd 1 1 1 1 1 1
cleanings / replacements / vacancy shifts / edits 9 8 1 3355
equality additional runs / seeded subset / NO / reports 943 560 70 171
clique removals / folds / edge additions / near / paths / candidates / DP transitions 109 20 71352 9820 9811 8 364
strict calls / circuit uses / template visits / switch trials 18 83 55144 0
four-color near tests / seeded / constructed 7447 7444 3
access calls by count / children / cleanings / triangles / matchings 2471 2582 2599 2471 1 4 1
```

These are finite checks. The all-orders correctness and complexity arguments are in the manuscript. The general construction problem at equality remains open for r ≥ 4 under the Ore promise and r ≥ 5 under the maximum-degree promise.

## Public files

| File | Contents |
|---|---|
| [main.pdf](main.pdf) | Manuscript |
| [main.tex](main.tex) | Editable manuscript source |
| [verify_kkms_ore_polytime.py](verify_kkms_ore_polytime.py) | Algorithms, validators and finite suite |
| [README.md](README.md) | Usage and reproduction |
| [CITATION.cff](CITATION.cff) | Citation metadata |
| [.zenodo.json](.zenodo.json) | Deposit metadata |
| [LICENSE](LICENSE) | MIT license |
