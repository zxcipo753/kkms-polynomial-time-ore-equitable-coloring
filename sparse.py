"""Constructive cases in Theorem 1.9. Labels and vertices start at zero.
Use sparse(n, edges, r). None denotes nonexistence on the stated domain.
This is a reference implementation, using the base suite for the strict cut.
"""
from collections import Counter
from itertools import chain
from verify_kkms_ore_polytime import (
    OutOfDomain, check, classify, comps, nb, route, rows, strict, theta, validate,
)


def _pairs(g, r, log):
    n = len(g)
    todo, left, pairs = list(range(n - 1, -1, -1)), [], []
    marks = [[-1] * n for _ in range(3)]

    def mark(u, b):
        for v in g[u]:
            b[v] = u

    while todo and len(pairs) < n - r:
        x, blocked = todo.pop(), marks[0]
        mark(x, blocked)
        aside = []
        while todo and blocked[todo[-1]] == x:
            aside.append(todo.pop())
        if todo:
            pairs.append((x, todo.pop()))
        else:
            left.append(x)
        todo.extend(reversed(aside))
    left.extend(todo)
    # New stamps for the augmentation phase, including previously skipped roots.
    marks = [[-1] * n for _ in range(3)]

    def augment(x, y, a, b):
        for i, (u, v) in enumerate(pairs):
            if a[u] != x and b[v] != y:
                pass
            elif a[v] != x and b[u] != y:
                u, v = v, u
            else:
                continue
            pairs[i] = (x, u)
            pairs.append((v, y))
            log['three'] += 1
            return True
        return False

    a, b, c = marks
    while len(pairs) < n - r:
        x, y = left.pop(), left.pop()
        mark(x, a)
        mark(y, b)
        if augment(x, y, a, b):
            continue
        check(len(pairs) == n - r - 1, 'tight count')
        log['tight'] += 1
        for z in left:
            mark(z, c)
            if augment(x, z, a, c):
                left.remove(z)
                left.append(y)
                break
            if augment(y, z, b, c):
                left.remove(z)
                left.append(x)
                break
        else:
            # U = A union D, V = B union D. For |P|>2 both are D.
            U, V = [], []
            for i, (u, v) in enumerate(pairs):
                for s, t in ((u, v), (v, u)):
                    if a[t] != x:
                        U.append((s, t, i))
                    if b[t] != y:
                        V.append((s, t, i))
            wall = [-1] * n
            for u, up, i in U:
                mark(u, wall)
                match = next(((v, vp, j) for v, vp, j in V
                              if u != v and i != j and wall[v] != u), None)
                if match:
                    v, vp, j = match
                    pairs[i], pairs[j] = (x, up), (vp, y)
                    pairs.append((u, v))
                    log['five_many' if left else 'five_two'] += 1
                    break
            else:
                raise RuntimeError('missing length-five path')
        check(len(pairs) == n - r, 'final augmentation')
    f = [-1] * n
    for i, (u, v) in enumerate(pairs):
        f[u] = f[v] = i
    for i, u in enumerate(left, len(pairs)):
        f[u] = i
    return f


def _last(g, f, v, r, log):
    """Finish r pairs at a hole of degree at most r by at most three shifts."""
    def attempt(path):
        # Each overwritten label is copied to the previous hole.
        for x, y in zip(path, path[1:]):
            f[x], f[y] = f[y], -1
        z = path[-1]
        seen = {f[w] for w in g[z]}
        free = next((c for c in range(r) if c not in seen), -1)
        if free >= 0:
            f[z] = free
            log['last_' + str(len(path)-1)] += 1
            return True
        for x, y in zip(path[:0:-1], path[-2::-1]):
            f[x], f[y] = f[y], -1
        return False

    if attempt([v]):
        return
    for x in g[v]:
        if attempt([v, x]):
            return
    A = set(g[v])
    b = {f[w]: w for w in range(len(g)) if w != v and w not in A}
    gap = None
    for x in g[v]:
        row = set(g[x])
        miss = [y for y in g[v] if y != x and y not in row]
        if len(miss) >= 2:
            w = b[f[x]]
            check(attempt([v, miss[0], w]) or attempt([v, miss[1], w]),
                  'two missing neighbors')
            return
        if miss:
            gap = (x, miss[0])
    check(gap is not None, 'clique neighborhood')
    x, y = gap
    z = next(w for w in g[v] if w != x and w != y)
    check(attempt([v, x, z, y]), 'three shifts')


def _one_more(g, r, log):
    # Choose the hole inside any odd-shore component of order 2r.
    v = next((i for i, row in enumerate(g) if 0 < len(row) <= r), 0)
    keep = [i for i in range(len(g)) if i != v]
    h = [[u - (u > v) for u in g[w] if u != v] for w in keep]
    f = _pairs(h, r, log)
    f.insert(v, -1)
    _last(g, f, v, r, log)
    return f


def _shortest_cycle(g, block):
    best = None
    for cut in block:
        todo = nb(g, cut, block)
        origin = {x: x for x in todo}
        prev = {x: None for x in todo}
        dist = {x: 0 for x in todo}
        crossing = None
        for x in todo:
            for y in g[x]:
                if y == cut or y not in block:
                    continue
                if y not in origin:
                    origin[y], prev[y], dist[y] = origin[x], x, dist[x] + 1
                    todo.append(y)
                elif origin[y] != origin[x]:
                    item = (dist[x] + dist[y] + 1, x, y)
                    if crossing is None or item < crossing:
                        crossing = item
        if crossing and (best is None or crossing[0] + 2 < len(best)):
            def path(u):
                out = []
                while u is not None:
                    out.append(u)
                    u = prev[u]
                return out
            best = [cut] + path(crossing[1])[::-1] + path(crossing[2])
            if len(best) == 3:
                break
    return best


def _ring(g, component):
    # Lemma 8.4. Keep only the current shortest branch and a shortest ear.
    _, cut, branch = min(((len(part), v, part) for v in component
                          for part in comps(g, component - {v})), key=lambda a: a[0])
    block = set(branch) | {cut}
    cycle = _shortest_cycle(g, block)
    if len(cycle) % 2 == 0:
        return cycle
    clique = len(cycle) == 3
    base = set(cycle)
    if clique:
        for x in block - base:
            if len(nb(g, x, base)) == len(base):
                base.add(x)
    outside = block - base
    links = {}
    for x in outside:
        a = nb(g, x, base)
        if len(a) >= 2:
            check(clique, 'shortest odd cycle')
            return [x, a[0], min(base - set(a)), a[1]]
        if a:
            links[x] = a[0]
    ear = None
    for x in links:
        targets = {y for y in links if links[x] != links[y]}
        p = route(g, x, targets, outside)
        if p and (ear is None or len(p) + 2 < len(ear)):
            ear = [links[x]] + p + [links[p[-1]]]
    x, y = ear[0], ear[-1]
    if clique:
        tail = [] if len(ear) % 2 == 0 else [min(base - {x, y})]
    else:
        i = cycle.index(y)
        ring = cycle[i:] + cycle[:i]
        j = ring.index(x)
        tail = ring[1:j]
        if (len(ear) + len(tail)) % 2:
            tail = ring[j + 1:][::-1]
    return ear[1:] + tail + [x]


def _insert(g, f, root, r, log):
    # The adjacency lists describe the current induced graph, including root.
    def missing(u):
        seen = {f[v] for v in g[u]}
        return next((i for i in range(r) if i not in seen), -1)
    free = missing(root)
    if free != -1:
        f[root] = free
        return
    if len(g[root]) > r:
        count = Counter(f[v] for v in g[root])
        y = next(v for v in g[root] if count[f[v]] == 1)
        f[root], f[y] = f[y], -1
        f[y] = missing(y)
        check(f[y] >= 0, 'high hole')
        log['high_hole'] += 1
        return
    comp = set(next(part for part in comps(g, range(len(g))) if root in part))
    low = {u for u in comp if len(g[u]) < r}
    if low:
        steps = route(g, root, low, comp)
        log['route'] += 1
    else:
        ring = _ring(g, comp)
        check(len(ring) % 2 == 0 and len(set(ring)) == len(ring) and
              len(nb(g, ring[0], set(ring))) == 2 and
              all(v in g[u] for u, v in zip(ring, ring[1:] + ring[:1])), 'ring')
        steps = chain(route(g, root, {ring[0]}, comp),
                      (ring[j % len(ring)] for j in range(1, len(ring)*(len(ring)-1)+1)))
        log['circuit'] += 1
    x = root
    for y in steps:
        if x != y:
            f[x], f[y] = f[y], -1
            x = y
        free = missing(x)
        if free != -1:
            f[x] = free
            return
    raise RuntimeError('hole remained blocked')


def _load(g, H, r, log):
    pos = [-1] * len(g)
    for i, x in enumerate(H):
        pos[x] = i
    edges = [(i, pos[y]) for i, x in enumerate(H) for y in g[x] if i < pos[y]]
    h = len(H)
    f = strict(h, edges, r + 1)
    counts = Counter(f)
    omit = min(range(r + 1), key=lambda c: counts[c])
    f = [-1 if j == omit else (omit if j == r else j) for j in f]
    whole = rows(h, edges)
    live = [[v for v in a if f[v] >= 0] if f[x] >= 0 else [] for x, a in enumerate(whole)]
    for x in range(h):
        if f[x] < 0:
            live[x] = whole[x][:]
            for y in live[x]:
                check(f[y] >= 0, 'independent deleted class')
                live[y].append(x)
            _insert(live, f, x, r, log)
            log['insertions'] += 1
    check(max(Counter(f).values()) <= h//(r+1) + (h+r)//(r+1), 'load')
    check(all(f[x] != f[y] for x, y in edges), 'initial coloring')
    return f


class _List:
    """Family of linked lists on distinct integer keys. One sentinel per list."""
    def __init__(self, size):
        self.next = list(range(size))
        self.prev = list(range(size))

    def remove(self, u):
        a, b = self.prev[u], self.next[u]
        self.next[a], self.prev[b] = b, a
        self.next[u] = self.prev[u] = u

    def add(self, u, head):
        a = self.prev[head]
        self.next[a], self.prev[u], self.next[u], self.prev[head] = u, a, head, u


def _finish(g, f, cap, log):
    n, r = len(g), len(cap)
    light = [16*len(a) < r for a in g]
    groups = [[] for _ in cap]
    for x, c in enumerate(f):
        if c >= 0:
            groups[c].append(x)
    todo = [x for x in range(n) if f[x] < 0]
    available = _List(r+1)
    for i in range(r):
        if len(groups[i]) < cap[i]:
            available.add(i, r)
    marks = [-1]*r

    def choose(x, ls):
        for w in g[x]:
            if f[w] >= 0:
                marks[f[w]] = x
        c = ls.next[r]
        while c != r and marks[c] == x:
            c = ls.next[c]
        return c

    for j, x in enumerate(todo):
        c = choose(x, available)
        if c == r:
            break
        groups[c].append(x)
        f[x] = c
        if len(groups[c]) == cap[c]:
            available.remove(c)
    else:
        return
    pool, nonempty = _List(n+r), _List(r+1)

    def add(x):
        c = f[x]
        if pool.next[n+c] == n+c:
            nonempty.add(c, r)
        pool.add(x, n+c)

    def drop(x):
        c = f[x]
        pool.remove(x)
        if pool.next[n+c] == n+c:
            nonempty.remove(c)

    for c, group in enumerate(groups):
        if len(group) == cap[c]:
            for x in group:
                if light[x]:
                    add(x)
    rest = iter(todo[j:])
    for c, group in enumerate(groups):
        if len(group) == cap[c]:
            continue
        log['destinations'] += 1
        restore = []

        def block(x):
            for y in g[x]:
                if pool.next[y] != y:
                    drop(y)
                    restore.append(y)
        for x in group:
            block(x)
        for _ in range(cap[c] - len(group)):
            x = next(rest)
            d = choose(x, nonempty)
            check(d < r, 'no donor')
            y = pool.next[n+d]
            drop(y)
            f[x], f[y] = d, c
            block(y)
            log['swaps'] += 1
        for y in restore:
            add(y)
            log['restored'] += 1


def sparse(n, edges, r, log=None):
    check(type(n) is int and n > 0 and type(r) is int and r >= 3, 'parameters')
    if log is None:
        log = Counter()
    g = rows(n, edges)
    if r >= n:
        return list(range(n))
    check(theta(g) <= 2*r, 'Ore bound')
    other, odd = classify(g, r)
    if other is None or (n <= 2*r and odd):
        return None
    if n <= 2*r:
        f = _pairs(g, r, log)
    elif n == 2*r+1:
        f = _one_more(g, r, log)
    else:
        H = [x for x in range(n) if 16*len(g[x]) >= r]
        if 16*len(H) >= n:
            raise OutOfDomain('large-degree count')
        q, rem = divmod(n, r)
        cap = [q]*(r-rem) + [q+1]*rem
        f = [-1]*n
        if 4*n < 11*r:
            U = [x for x in H if len(g[x]) > r]
            idx = 0
            if len(U) % 2:
                for x in U:
                    near = set(g[x])
                    y = next((v for v in range(n) if len(g[v]) <= r and v not in near), None)
                    if y is not None:
                        f[x] = f[y] = 0
                        idx = 1
                        log['odd_top'] += 1
                        break
                else:
                    raise RuntimeError('complete join')
            U = [x for x in U if f[x] < 0]
            for x, y in zip(U[::2], U[1::2]):
                f[x] = f[y] = idx
                idx += 1
            for x in H:
                if f[x] < 0:
                    f[x] = idx
                    idx += 1
        elif len(H) <= r:
            for c, x in enumerate(H):
                f[x] = c
        else:
            for x, c in zip(H, _load(g, H, r, log)):
                f[x] = c
        _finish(g, f, cap, log)
    validate(g, f, r)
    return f
