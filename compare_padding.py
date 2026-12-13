"""Compare strict colorings using shared and explicit padding rows (MIT).
Run separately from the main finite verification suite.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
import json
from pathlib import Path
from random import Random


def load_solver(name):
    path = Path(__file__).with_name("verify_kkms_ore_polytime.py")
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


shared = load_solver("shared_rows")
explicit = load_solver("explicit_rows")


def reference_rows(g, N, vertices):
    """Materialize the padding clique for the comparison run only."""
    n = len(g)
    rows = g + [[y for y in range(n, N) if y != x] for x in range(n, N)]
    return explicit.induced(rows, vertices)


def cases():
    for n in range(1, 7):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if (bits >> i) & 1]
            low = minimum_palette(edges)
            for k in range(low, n+2):
                yield "small", n, edges, k
    rng = Random(77645)
    for _ in range(240):
        n = rng.randint(7, 65)
        pairs = list(combinations(range(n), 2))
        edges = rng.sample(pairs, rng.randint(0, len(pairs)))
        low = minimum_palette(edges)
        yield "seeded", n, edges, rng.randint(low, max(low, n-1))
    # Here the padding size equals k-1 in each instance.
    for k in (4, 12, 30, 64, 128, 256):
        for s in (1, 2, 3):
            n = k*s+1
            yield "extreme", n, [], k
            yield "extreme", n, [(i, i+1) for i in range(n-1)], k


def minimum_palette(edges):
    degrees = Counter(x for e in edges for x in e)
    return max((degrees[x]+degrees[y] for x, y in edges), default=0)//2+1


def main():
    explicit.strict_rows = reference_rows
    counts = Counter()
    for family, n, edges, k in cases():
        answer = shared.strict(n, edges, k)
        reference = explicit.strict(n, edges, k)
        sizes = Counter(answer)
        if (answer != reference or len(answer) != n
                or any(not 0 <= c < k for c in answer)
                or any(answer[x] == answer[y] for x, y in edges)
                or any(sizes[i] not in (n//k, (n+k-1)//k) for i in range(k))):
            raise ValueError((family, n, edges, k, answer, reference))
        counts[family] += 1
        counts["total"] += 1
        if k < n and n % k:
            counts["padded"] += 1
            counts["maximal_padding"] += int((-n) % k == k-1)
    if counts != Counter(small=129067, seeded=240, extreme=36, total=129343,
                         padded=55479, maximal_padding=33246):
        raise ValueError(counts)
    print(json.dumps({"status": "PASS", "cases": counts}, sort_keys=True))


if __name__ == "__main__":
    main()
