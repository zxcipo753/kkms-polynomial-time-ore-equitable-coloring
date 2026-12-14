"""Targeted independent checks for Theorem 1.9 and Lemma 8.5."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random
import json
from sparse import sparse, _insert, _last


def require(condition):
    if not condition:
        raise ValueError('failed test')


def graph(n, edges):
    g = [[] for _ in range(n)]
    for x, y in edges:
        g[x].append(y)
        g[y].append(x)
    return g


def verify(n, edges, r, f):
    require(len(f) == n and all(0 <= v < r for v in f))
    require(all(f[u] != f[v] for u, v in edges))
    cnt = Counter(f)
    require(all(cnt[i] in (n//r, (n+r-1)//r) for i in range(r)))


def matching_number(g):
    # DP over all choices for the least remaining vertex, including a singleton.
    @lru_cache(None)
    def rec(vs):
        if len(vs) < 2:
            return 0
        best = rec(vs[1:])
        for i, v in enumerate(vs[1:], 1):
            if v not in g[vs[0]]:
                best = max(best, 1 + rec(vs[1:i]+vs[i+1:]))
        return best
    return rec(tuple(range(len(g))))


def check_pairs():
    result, log = Counter(), Counter()
    for n in range(4, 7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            e = [xy for j, xy in enumerate(pairs) if (mask >> j) & 1]
            g = graph(n, e)
            ore = max((len(g[x])+len(g[y]) for x, y in e), default=0)
            ans = matching_number(g)
            for r in range(3, n):
                if ore > 2*r:
                    continue
                f = sparse(n, e, r, log)
                require((f is None) == (ans < n-r))
                if f is not None:
                    verify(n, e, r, f)
                else:
                    result['negative'] += 1
                result['tested'] += 1
    for n, r, key in [(6, 3, 'five_two'), (7, 4, 'five_many')]:
        P = list(range(4, n))
        e = list(combinations(P, 2)) + list(product(P, [1, 3]))
        before = log[key]
        verify(n, e, r, sparse(n, e, r, log))
        require(log[key] == before+1)
    return dict(result, planted=2, paths=log)


def check_holes():
    log, count = Counter(), 0
    # All proper partially colored inputs with one fixed hole, up to five vertices.
    # The root may be fixed by relabeling. Check counts without fixing the added label.
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            e = [xy for j, xy in enumerate(pairs) if (mask >> j) & 1]
            g = graph(n, e)
            ore = max((len(g[x])+len(g[y]) for x, y in e), default=0)
            for r in (3, 4):
                if ore > 2*r or any(all(y in g[x] for x, y in combinations(w, 2))
                                    for w in combinations(range(n), r+1)):
                    continue
                for word in product(range(r), repeat=n-1):
                    if any(word[x-1] == word[y-1] for x, y in e if x):
                        continue
                    f = [-1]+list(word)
                    _insert(g, f, 0, r, log)
                    require(all(0 <= i < r for i in f) and all(f[x] != f[y] for x, y in e))
                    require(all(f.count(i) >= word.count(i) for i in range(r)))
                    count += 1
    e = [(0,1), (1,2), (2,0), (3,4), (4,5), (5,3), (0,3), (1,4), (2,5)]
    f = [-1, 0, 1, 2, 1, 0]
    word = f[1:]
    _insert(graph(6, e), f, 0, 3, log)
    require(all(f[x] != f[y] for x, y in e) and all(f.count(i) >= word.count(i) for i in range(3)))
    require(all(log[k] > 0 for k in ('high_hole', 'route', 'circuit')))
    return dict(tested=count, prism=1, paths=log)


def check_last():
    # Fix one hole and three labeled pairs. The 18 other edges are independent bits.
    log, count = Counter(), 0
    base = [-1, 0, 0, 1, 1, 2, 2]
    pool = [(x, y) for x, y in combinations(range(7), 2) if base[x] != base[y]]
    for mask in range(1 << len(pool)):
        e = [xy for j, xy in enumerate(pool) if (mask >> j) & 1]
        g = graph(7, e)
        if len(g[0]) > 3 or any(len(g[x])+len(g[y]) > 6 for x, y in e):
            continue
        # The only possible forbidden clique must contain the hole.
        if len(g[0]) == 3 and all(y in g[x] for x, y in combinations(g[0], 2)):
            continue
        f = base[:]
        _last(g, f, 0, 3, log)
        verify(7, e, 3, f)
        count += 1
    # K4 minus a matching on the neighbors, K4 on the outside.
    e = [(0, i) for i in range(1, 5)] + [(1,6), (2,5), (3,8), (4,7)]
    e += list(product([1, 2], [3, 4])) + list(combinations(range(5, 9), 2))
    g = graph(9, e)
    f = [-1]+list(range(4))*2
    layer = {(0, tuple(f))}
    for _ in range(3):
        nxt = set()
        for x, a in layer:
            require({a[u] for u in g[x]} == set(range(4)))
            for y in g[x]:
                b = list(a)
                b[x], b[y] = b[y], -1
                nxt.add((y, tuple(b)))
        layer = nxt
    sharp = Counter()
    _last(g, f, 0, 4, sharp)
    verify(9, e, 4, f)
    require(sharp['last_3'] == 1)
    e = [xy for xy in product(range(4), range(4, 10)) if xy != (3, 9)] + [(9, 10)]
    verify(11, e, 5, sparse(11, e, 5))
    return dict(fixed_pairs=count, paths=log, sharp=1, five_color=1)


def check_finish():
    log, counts, rng = Counter(), Counter(), Random(751273)
    # Regular components require no assumption of equitable colorability in isolation.
    for r in range(3, 25):
        for j in range(3):
            t = 2*r+j
            e = list(product(range(r), range(r, 2*r)))
            if j == 1:
                e = [(0, v) for v in range(1, 2*r)]
            if j == 2:
                e = list(combinations(range(r), 2)) + list(combinations(range(r, 2*r), 2))
                e += [(i, i+r) for i in range(r)]
            n = 16*t+1
            verify(n, e, r, sparse(n, e, r, log))
            counts['padded_components'] += 1
        e = list(combinations(range(r+1), 2))
        require(sparse(16*(r+1)+1, e, r, log) is None)
        counts['clique'] += 1
    for r in (33, 49, 65):
        for n in (2*r+1, (11*r-1)//4, (11*r+3)//4, 3*r, 7*r+1, 15*r):
            e = [(0, v) for v in range(1, 2*r)]
            verify(n, e, r, sparse(n, e, r, log))
            counts['star'] += 1
        for q in (3, 4, 5, 8):
            n = r*q
            u = q*(r-2)
            e = [(0, 2)] + list(combinations((u, u+1, u+2), 2))
            p = log['destinations']
            verify(n, e, r, sparse(n, e, r, log))
            require(log['destinations'] >= p+2)
            counts['multiple_destinations'] += 1
    for _ in range(180):
        r = rng.randrange(33, 97)
        n = rng.randrange(2*r+1, 13*r)
        # A prescribed number of hubs, with bounded load at every other vertex.
        h = rng.randrange(1, (n-1)//16+1)
        deg = [0]*n
        e = []
        for x in range(h):
            for y in rng.sample(range(h, n), min(n-h, rng.randrange(2*r-5))):
                if 16*(deg[y]+1) < r:
                    e.append((x, y))
                    deg[y] += 1
        perm = list(range(n))
        rng.shuffle(perm)
        e = [(perm[x], perm[y]) for x, y in e]
        verify(n, e, r, sparse(n, e, r, log))
        counts['hubs'] += 1
    require(all(log[k] > 0 for k in ('odd_top', 'swaps', 'restored', 'insertions')))
    return dict(cases=counts, operations=log)


if __name__ == '__main__':
    print(json.dumps(dict(pairs=check_pairs(), holes=check_holes(), last=check_last(),
                          finish=check_finish(),
                          status='PASS'), sort_keys=True, indent=2))
