# A Polynomial-Time Algorithm for Equitable Coloring under the Strict Ore Degree Bound

**Qian Peng and Peiwei Wu**  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the preprint](main.pdf) | [LaTeX source](main.tex) | [Python implementation](verify_kkms_ore_polytime.py)

## Theorem

Let $G$ be a finite simple graph on $n\ge 1$ vertices and $k\ge 1$ an integer. If $d_G(u)+d_G(v)\le 2k-1$ for every edge $uv$, the algorithm deterministically finds a proper $k$-coloring with each class of size $\lfloor n/k\rfloor$ or $\lceil n/k\rceil$. It uses $O(n^7)$ word operations and $O(n^2)$ words of space, uniformly in $k$. This resolves [KKMS Conjecture 5](https://doi.org/10.1007/s00493-010-2483-5).

When $n=ks$, complementation gives a $K_s$-factor algorithm for graphs in which every nonedge has degree sum at least $2(n-k)-1$. At edge degree sum $2k$, both $K_{k+1}$ and $K_{1,2k-1}$ obstruct equitable $k$-coloring.

The algorithm completes each cut before recursing on disjoint vertex sets. For two full parts it fills a shared class with prescribed quotas. For a part shorter than one class it uses incidence trees to find a removable class or a clique that can be restored after recursion.

## Reproduce

From the repository directory, run the standalone verifier with Python 3 and the standard library. Both commands print identical results beginning with ``AST eval/exec/compile/__import__ 0/0/0/0`` and ending in ``PASS``.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_kkms_ore_polytime.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_kkms_ore_polytime.py
```

The suite checks 129,067 outputs on all 33,867 labeled graphs of orders 1 through 6, then 477 constructed or seeded instances. It also checks 1,164 quota instances, a tight-edge charge, 102,399 finite arithmetic cases and 76 Newton coefficients for four polynomial inequalities. It rejects 12 negative controls and exhausts all color assignments on eight equality examples. Sections 2 through 5 prove the construction and resource bounds, and Section 6 explains the checks.

Build the manuscript and its embedded diagram with Tectonic.

```sh
tectonic main.tex
```

## Use the algorithm

```python
from verify_kkms_ore_polytime import Counts, equitable

edges = [(0, 1), (0, 2), (3, 4), (3, 5), (6, 7), (6, 8)]
counts = Counts()
colors = equitable(10, edges, 2, counts)
print(colors)
```

Supply each undirected edge once, with endpoints in ``range(n)``. The returned list gives one label in ``1,...,k`` per vertex. The optional fourth argument collects the operation counts in Table 1.

## Files

| File | Contents |
| --- | --- |
| [main.pdf](main.pdf) | Typeset preprint |
| [main.tex](main.tex) | Complete manuscript, figure and bibliography |
| [verify_kkms_ore_polytime.py](verify_kkms_ore_polytime.py) | Algorithm, operation counters and checks |
| [README.md](README.md) | Overview and reproduction instructions |
| [CITATION.cff](CITATION.cff) | Citation metadata and preferred preprint citation |
| [.zenodo.json](.zenodo.json) | Preprint deposit metadata |
| [LICENSE](LICENSE) | MIT license |
