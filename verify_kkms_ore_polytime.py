"""Deterministic equitable coloring under strict and equality Ore bounds.
Standalone implementation and finite verification suite; no external data.
MIT License

Copyright (c) 2026 Qian Peng and Peiwei Wu

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
"""
import ast
from itertools import chain as closed_scan, combinations, product
from pathlib import Path
from random import Random


class Rejected(ValueError):
    """A stated input, certificate, invariant, or budget check failed."""


def check(condition, reason):
    if not condition:
        raise Rejected(reason)

import json
from collections import Counter, deque

# Semantic counters for the specified word-RAM loops. Scratch work is charged
# at the sizes allocated, including unvisited entries of reserved blocks.
totals = {}
maxima = {}
calls = Counter()
L = Counter()


def enter():
    global L
    old = L
    L = Counter()
    return old


def leave(old, name):
    global L
    calls[name] += 1
    totals.setdefault(name, Counter()).update(L)
    peak = maxima.setdefault(name, Counter())
    for key, value in L.items():
        peak[key] = max(value, peak[key])
    L = old


def charge(key, value=1):
    L[key] += value


def rows(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        check(type(u) is int and type(v) is int and 0 <= u < n and 0 <= v < n
              and u != v, "edge")
        adj[u].append(v)
        adj[v].append(u)
    mark = [-1]*n
    for u, row in enumerate(adj):
        for v in row:
            check(mark[v] != u, "duplicate")
            mark[v] = u
    charge("input_slots", n+sum(map(len, adj)))
    return adj


def theta(g):
    return max((len(a)+len(g[v]) for a in g for v in a), default=0)


def mask(n, vertices):
    m = bytearray(n)
    for v in vertices:
        m[v] = 1
    return m


def induced(g, vs):
    ok = mask(len(g), vs)
    h = [[] for _ in g]
    for x in vs:
        h[x] = [y for y in g[x] if ok[y]]
    return h


def arcs(g):
    return [(x, y) for x, row in enumerate(g) for y in row if x < y]


def validate(g, f, r, near=False):
    n = len(g)
    check(len(f) == n and all(type(i) is int and 0 <= i < r for i in f), "labels")
    check(all(f[x] != f[y] for x, a in enumerate(g) for y in a), "conflict")
    c = [0]*min(n, r)
    if r > n:
        # The public direct branch uses canonical distinct labels.
        check(f == list(range(n)), "direct labels")
        return
    for i in f:
        c[i] += 1
    s = n//r
    if near:
        check(n == r*s and c.count(s-1) == c.count(s+1) == 1 and
              c.count(s) == r-2, "near")
    else:
        check(max(c)-min(c) <= 1, "equity")


# Strict construction. One permutation of vertices per current node suffices
# for the closed-neighborhood partition, implemented here with block IDs.
def peel(g, vs, k):
    n = len(g)
    block, size = [-1]*n, [0]*n
    for v in vs:
        if len(g[v]) == k-1:
            block[v] = 0
            size[0] += 1
    count = 1
    tmp = [[] for _ in g]
    for x in vs:
        dirty = []
        for y in closed_scan((x,), g[x]):
            b = block[y]
            if b >= 0:
                if not tmp[b]:
                    dirty.append(b)
                tmp[b].append(y)
        for b in dirty:
            if len(tmp[b]) < size[b]:
                for y in tmp[b]:
                    block[y] = count
                size[count] = len(tmp[b])
                size[b] -= size[count]
                count += 1
            tmp[b] = []
    for v in vs:
        b = block[v]
        if b < 0 or size[b] != k-1:
            continue
        size[b] = 0
        x = next(y for y in g[v] if block[y] != b)
        if len(g[x]) == k:
            w = next(y for y in g[x] if block[y] != b)
            return [x]+[y for y in g[x] if block[y] == b], w
    return [], None


class Cut:
    def __init__(self, g, vs, k, s):
        self.g, self.vs, self.k, self.s = g, vs, k, s
        self.d = list(map(len, g))
        buckets = [[] for _ in range(2*k)]
        for x in vs:
            buckets[self.d[x]].append(x)
        seed = [x for j in range(2*k-1, k-1, -1) for x in buckets[j]][:s]
        self.bit = mask(len(g), seed or [buckets[k-1][0]])
        self.p = [len(vs)-sum(self.bit), sum(self.bit)]
        self.d1 = [sum(self.bit[y] for y in row) for row in g]
        self.cross = sum(self.d1[x] for x in vs if not self.bit[x])
        self.head = [-1]*(4*(4*k+1))
        self.nxt, self.prev = [-1]*len(g), [-1]*len(g)
        self.live = bytearray(len(g))
        for x in vs:
            self.put(x)
        self.hot = []
        self.dirty = bytearray(len(g))
        self.seen = bytearray(len(g))
        self.short = -1

    def internal(self, x):
        return self.d1[x] if self.bit[x] else self.d[x]-self.d1[x]

    def key(self, i, low, score):
        return (2*i+int(low))*(4*self.k+1)+score+2*self.k

    def where(self, x):
        return self.key(self.bit[x], self.d[x] < self.k, 2*self.internal(x)-self.d[x])

    def put(self, x):
        j = self.where(x)
        y = self.head[j]
        self.live[x] = 1
        self.prev[x], self.nxt[x] = -1, y
        if y >= 0:
            self.prev[y] = x
        self.head[j] = x

    def take(self, x):
        a, b = self.prev[x], self.nxt[x]
        if a < 0:
            self.head[self.where(x)] = b
        else:
            self.nxt[a] = b
        if b >= 0:
            self.prev[b] = a
        self.live[x] = 0

    def flip(self, x):
        i = self.bit[x]
        self.cross += 2*self.internal(x)-self.d[x]
        self.p[i] -= 1
        self.p[1-i] += 1
        self.take(x)
        self.bit[x] = 1-i
        self.put(x)
        charge("flip_rows", self.d[x]+1)
        for y in self.g[x]:
            self.take(y)
            self.d1[y] += 1-2*i
            self.put(y)
        if self.short >= 0:
            for y in closed_scan((x,), self.g[x]):
                if not self.dirty[y]:
                    self.hot.append(y)
                    self.dirty[y] = 1

    def phi(self):
        a, b = self.p
        return self.s*self.cross-a*b-max(0, self.s-min(a, b))**2

    def top(self, i):
        for score in range(2*self.k, -2*self.k-1, -1):
            for low in (1, 0):
                charge("bucket_tests")
                x = self.head[self.key(i, low, score)]
                if x >= 0:
                    return x, score+self.k-2*(self.p[i]//self.s)
        raise Rejected("empty side")

    def private(self, i):
        # For each current conflicting pair at least one end is dirty.
        while self.hot:
            y = self.hot.pop()
            self.dirty[y] = 0
            charge("dirty_pops")
            if self.d[y] != self.k-1 or self.bit[y] == i or self.d[y]-self.internal(y) != 1:
                continue
            x = next(z for z in self.g[y] if self.bit[z] == i)
            if self.d[x] != self.k:
                continue
            for z in self.g[y]:
                self.seen[z] = 1
            w = -1
            for z in self.g[x]:
                charge("private_tests")
                if (z != y and not self.seen[z] and self.bit[z] != i
                        and self.d[z] == self.k-1 and self.d[z]-self.internal(z) == 1):
                    w = z
                    break
            for z in self.g[y]:
                self.seen[z] = 0
            if w >= 0:
                charge("exchanges")
                return [x, y, w]
        return []

    def batch(self, i, q, limit):
        selected, off = [], []
        idx = 1-self.k+2*q
        for low in (1, 0):
            j = self.key(i, low, idx)
            while len(selected) < limit and self.head[j] >= 0:
                x = self.head[j]
                selected.append(x)
                charge("mark_rows", 1+self.d[x])
                for y in closed_scan((x,), self.g[x]):
                    if self.live[y]:
                        off.append(y)
                        self.take(y)
        for x in reversed(off):
            self.put(x)
        return selected

    def side_lists(self):
        return [[x for x in self.vs if self.bit[x] == i] for i in (0, 1)]

    def reserve(self, i, q, marked):
        t = [x for x in marked if self.d[x] < self.k]
        blocked = cover(self.g, t)
        charged = mask(len(self.g), marked)
        for x in self.vs:
            if self.bit[x] != i or self.d[x] >= self.k:
                continue
            for y in self.g[x]:
                if (self.bit[y] == i and not blocked[x] and not blocked[y]
                        and self.internal(x)+self.internal(y) == 2*q):
                    check(self.d[y] >= self.k and charged[y], "charge")
                    t.append(x)
                    charge("reservations")
                    for z in closed_scan((x,), self.g[x]):
                        blocked[z] = 1
        return t

    def run(self):
        s, k = self.s, self.k
        phi0 = self.phi()
        sr = intervals = 0
        while True:
            charge("rounds")
            old = self.phi()
            full = min(self.p) >= s
            tie = False
            move = []
            if not full:
                i = int(self.p[1] < s)
                sr += 1
                charge("short_rounds")
                check(sr <= 12*s*s and old-phi0 <= s*s, "short budget")
                if self.short < 0:
                    self.short = i
                    intervals += 1
                    self.hot = self.vs[:]
                    self.dirty = mask(len(self.g), self.vs)
                    charge("interval_slots", len(self.g))
                x, h = self.top(i)
                if self.p[i] > 1 and h >= 2:
                    move, tie = [x], h == 2
                else:
                    y, h = self.top(1-i)
                    if h > 0:
                        move = [y]
                    else:
                        move, tie = self.private(i), True
                        if not move:
                            return self.side_lists(), i, []
            else:
                self.short = -1
                q = [a//s for a in self.p]
                rem = [a%s for a in self.p]
                for i in (0, 1):
                    x, h = self.top(i)
                    if s*h-2*rem[i]+1-int(self.p[i] == s) > 0:
                        move = [x]
                        break
                if not move:
                    i = int(rem[1]*2 > s)
                    t = []
                    if 2*rem[i] > s:
                        limit = 2*rem[i]-s+1
                        marks = self.batch(i, q[i], limit)
                        if len(marks) == limit:
                            move = marks
                            charge("batches")
                        else:
                            t = self.reserve(i, q[i], marks)
                    if not move:
                        charge("final_edges", self.cross*s)
                        return self.side_lists(), -1, t
                charge("full_shifts", len(move))
            for v in move:
                self.flip(v)
            delta = self.phi()-old
            check((delta == 0 if tie else delta >= (len(move) if full else s))
                  and intervals <= s+1 and min(self.p) > 0, "potential")
            charge("gain", delta)
            charge("shifts", len(move))


def cover(g, z):
    a = mask(len(g), z)
    for x in z:
        for y in g[x]:
            a[y] = 1
    return a


def select(g, sides, k, s, t):
    # Greedy is the one-sided special case.
    q = [len(row)//s for row in sides]
    f = [len(row)%s for row in sides] if sides[1] else [s, 0]
    z = t[:]
    for i in range(2):
        bit = mask(len(g), sides[i])
        f[i] -= sum(bit[x] for x in t)
    out = cover(g, z)
    force = -1
    while sum(f):
        charge("steps")
        a = [[x for x in row if not out[x]] for row in sides]
        m = sum(f)
        if min(f) == 0 and (force < 0 or f[1-force]):
            i = int(f[0] == 0)
            b = mask(len(g), a[i])
            x = min(a[i], key=lambda v: sum(b[y] for y in g[v]))
        elif force >= 0 and not f[1-force]:
            i, x = force, a[force][0]
        else:
            if force < 0:
                check(sum(map(len, a)) >= k*m, "capacity")
                j = next(j for j in (0, 1) if len(a[j]) >= m+q[j]*(f[j]-1)+k-2)
                i = 1-j
                x = next((v for v in a[i] if len(g[v]) < k), -1)
                if x < 0:
                    force = i
                    charge("independent_side")
            if force >= 0:
                i = 1-force
                w = len(a[force])
                if w >= m+k-2:
                    b = mask(len(g), a[i])
                    x = min(a[i], key=lambda v: sum(b[y] for y in g[v]))
                else:
                    b = mask(len(g), a[force])
                    x = next(v for v in a[i] if sum(b[y] for y in g[v]) <= w-m+1)
        z.append(x)
        f[i] -= 1
        for y in closed_scan((x,), g[x]):
            out[y] = 1
    return z


def short_finish(g, a, b, k, s):
    n = len(g)
    d = list(map(len, g))
    centers = [x for x in a if d[x] == k]
    fixed = [x for x in a if d[x] == k-1]
    pool = [x for x in a if d[x] > k]
    links, private = [[] for _ in g], [[] for _ in g]
    c = mask(n, centers)
    for y in b:
        adj = [v for v in g[y] if c[v]]
        if len(adj) == 1:
            private[adj[0]].append(y)
        for v in adj[1:]:
            links[v].append(adj[0])
            links[adj[0]].append(v)
    trees = []
    done, right = bytearray(n), bytearray(n)
    for x in centers:
        if done[x]:
            continue
        block, hits = [x], []
        done[x] = 1
        for v in block:
            for y in g[v]:
                if not right[y]:
                    hits.append(y)
                    right[y] = 1
            for u in links[v]:
                if not done[u]:
                    block.append(u)
                    done[u] = 1
        if len(hits) == (k-1)*len(block)+1:
            trees.append((next(v for v in block if len(private[v]) >= k-1), hits))
    flex, groups = [], []
    while True:
        charge("steps")
        z = fixed+centers+flex
        if len(z) == s:
            break
        blocked = cover(g, z)
        free = next((y for y in b if d[y] < k-1 and not blocked[y]), -1)
        if free >= 0:
            flex.append(free)
            continue
        extra = [v for v in pool if not blocked[v]]
        if len(z)+len(extra) >= s:
            z.extend(extra[:s-len(z)])
            break
        blocked = cover(g, fixed+flex)
        x = next(v for v, hits in trees if c[v] and not any(blocked[y] for y in hits))
        c[x] = 0
        centers.remove(x)
        charge("openings")
        q = private[x]
        critical = [y for y in q if d[y] == k-1]
        pair = None
        scratch = bytearray(n)
        for y in critical+q:
            for v in g[y]:
                scratch[v] = 1
            w = next((v for v in q if y != v and not scratch[v]), -1)
            if w >= 0:
                pair = y, w
                break
            for v in g[y]:
                scratch[v] = 0
        check(pair is not None, "peel missed")
        if d[y] == k-1:
            fixed.append(y)
            flex.append(w)
        else:
            flex.extend(pair)
            if critical:
                groups.append((q, critical[0]))
                charge("groups")
            else:
                pool.append(x)

    def spare():
        keep = mask(n, fixed+centers+pool)
        present = mask(n, z)
        for q, _ in groups:
            v = next((y for y in q if present[y]), -1)
            if v >= 0:
                keep[v] = 1
        return next(v for v in z if not keep[v])

    check(len(fixed)+len(centers)+len(pool)+len(groups) < s, "spare")
    while True:
        present = mask(n, z)
        x = next((v for v in pool if not present[v] and sum(present[y] for y in g[v]) < 2), -1)
        if x < 0:
            return z
        charge("repairs")
        charge("steps")
        y = next((v for v in g[x] if present[v]), -1)
        z.remove(y if y >= 0 else spare())
        z.append(x)
        present = mask(n, z)
        for q, backup in groups:
            if not any(present[v] for v in q):
                z.remove(spare())
                z.append(backup)
                charge("backups")
                charge("steps")
                break


def strict_budget(n, k):
    check(L["nodes"] <= 2*n and L["width"] <= 2*n, "tree")
    check(L["gain"] <= 3*n*n and L["final_edges"] <= n*n, "edge charge")
    check(L["full_shifts"] <= L["gain"] and L["short_rounds"]*k <= 24*n*n, "round split")
    check(L["rounds"] <= 32*n*n and L["shifts"] <= 80*n*n and L["steps"] <= 12*n,
          "shift budget")
    check(L["interval_slots"] <= 4*n*n and L["dirty_pops"] <= 148*n*n, "queue")
    check(L["private_tests"] <= k*L["dirty_pops"] and
          L["bucket_tests"] <= 20*k*L["rounds"] and
          L["flip_rows"] <= 2*k*L["shifts"] and
          L["mark_rows"] <= 2*k*(L["full_shifts"]+2*n), "buckets")
    work = (k*n*(L["nodes"]+L["steps"])+k*L["dirty_pops"]+
            sum(L[u] for u in ("bucket_tests", "flip_rows", "mark_rows",
                               "interval_slots", "private_tests")))
    check(work <= 1200*k*n*n, "strict work")
    L["charge"] = work


class _PaddingRow:
    """All active padding vertices except the owner, in label order."""
    __slots__ = ("live", "owner")

    def __init__(self, live, owner):
        self.live, self.owner = live, owner

    def __len__(self):
        return len(self.live)-1

    def __iter__(self):
        return (v for v in self.live if v != self.owner)


def strict_rows(g, N, vs):
    """The induced graph of one node. Only input edges have explicit rows."""
    n = len(g)
    if n == N:
        return induced(g, vs)
    ok = mask(N, vs)
    h = [[] for _ in range(N)]
    live = tuple(x for x in range(n, N) if ok[x])
    for x in vs:
        if x < n:
            h[x] = [y for y in g[x] if ok[y]]
        else:
            h[x] = _PaddingRow(live, x)
    return h


def strict(n, edges, k):
    check(type(k) is int and k >= 1 and type(n) is int and n >= 0, "parameters")
    old = enter()
    g = rows(n, edges)
    if k >= n:
        leave(old, "strict_direct")
        return list(range(n))
    check(theta(g) < 2*k, "strict Ore")
    s0 = (n+k-1)//k
    N = k*s0
    f = [-1]*N
    stack = [(list(range(N)), k, s0, 0)]
    while stack:
        vs, j, s, start = stack.pop()
        if j == 0:
            if f[s] == start:
                vs[0], vs[1] = vs[1], vs[0]
            for i, v in enumerate(vs):
                f[v] = start+i
            continue
        charge("nodes")
        h = strict_rows(g, N, vs)
        check(len(vs) == j*s and theta(h) < 2*j, "strict child")
        if j == 1 or s == 1:
            for i, v in enumerate(vs):
                f[v] = start+i%j
            continue
        block, port = peel(h, vs, j)
        if block:
            charge("peels")
            flag = mask(N, block)
            stack.append((block, 0, port, start))
            stack.append(([v for v in vs if not flag[v]], j, s-1, start))
            continue
        charge("width", s)
        if max(map(len, h)) <= j-2:
            sides = [vs, []]
            z = select(h, sides, j, s, [])
        else:
            sides, i, t = Cut(h, vs, j, s).run()
            if i < 0:
                z = select(h, sides, j, s, t)
            else:
                charge("short_stops")
                z = short_finish(h, sides[i], sides[1-i], j, s)
                sides = [vs, []]
        used = mask(N, z)
        if z:
            check(len(z) == s and sum(used) == s and
                  all(not used[y] for x in z for y in h[x]), "class")
            for x in z:
                f[x] = start
            start += 1
        for a in sides:
            child = [x for x in a if not used[x]]
            if child:
                stack.append((child, len(child)//s, s, start))
                start += len(child)//s
    strict_budget(N, k)
    validate(g, f[:n], k)
    leave(old, "strict")
    return f[:n]
def patterns(r):
    # F1,...,F10 in Kierstead and Kostochka, Combinatorica 30 (2010),
    # Figures 1--3. Vertex numbers here are local to each pattern.
    def clique(i, p):
        return list(combinations(range(i, i+p), 2))

    def diamond(i):
        return [e for e in clique(i, 4) if e != (i, i+3)]

    if r == 5:
        return [(10, [(2*j, 2*j+1) for j in range(5)] +
                 [(2*j+a, 2*((j+1)%5)+b) for j in range(5)
                  for a in range(2) for b in range(2)])]
    if r == 4:
        left = clique(0, 4)+[(0, 4), (1, 4), (2, 5), (3, 5)]
        return [(8, diamond(0)+diamond(4)+[(0, 4), (0, 5), (1, 4),
                                            (2, 7), (3, 6), (3, 7)]),
                (8, left+[e for e in clique(4, 4) if e != (4, 5)]),
                (12, left+[(4, 6), (4, 7), (5, 6), (5, 7), (6, 8), (6, 9),
                           (7, 10), (7, 11)]+clique(8, 4))]
    if r == 3:
        d, tri = diamond(0), clique(0, 3)+clique(3, 3)
        joined = tri+[(0, 3), (1, 6), (4, 6), (2, 7), (5, 7)]
        return [(6, d+[(0, 4), (4, 5), (5, 3)]),
                (9, d+diamond(4)+[(0, 4), (3, 8), (8, 7)]),
                (12, d+diamond(4)+diamond(8)+[(0, 4), (3, 8), (7, 11)]),
                (9, joined+[(6, 8), (7, 8)]),
                (12, joined+diamond(8)+[(6, 8), (7, 11)]),
                (12, tri+[(6+i, 6+(i+1)%6) for i in range(6)]
                 +[(i, 6+2*i) for i in range(3)]+[(i+3, 7+2*i) for i in range(3)])]
    return []


def double_stars(k, mode):
    # Two degree-k centers per tree share one neighbor. Their other
    # neighbors encode the three alternatives in Section 4.2.
    p = 3*k-2 if mode == "backup" else k
    extra = 2 if mode == "backup" else 0
    n = p*(2*k+1)+extra
    a = list(range(2*p+extra))
    b = list(range(len(a), n))
    e = []
    for j in range(p):
        start = b[j*(2*k-1)]
        for i in (0, 1):
            x = 2*j+i
            e.append((x, start))
            u = list(range(start+1+i*(k-1), start+1+(i+1)*(k-1)))
            e.extend((x, y) for y in u)
            if mode == "clique":
                e.extend(combinations(u, 2))
            if mode == "critical":
                e.extend((u[0], v) for v in u[1:-1])
                e.append((u[1], u[-1]))
                e.append((u[0], start))
            if mode in ("backup", "group"):
                e.extend((u[0], v) for v in u[1:])
    if mode == "backup":
        # The two higher-degree vertices each displace one of the two
        # representatives, forcing use of the saturated backup.
        for i in range(2):
            x = 2*p+i
            e.append((len(a)+2+i, len(a)+4+i))
            e.append((x, len(a)+2+i))
            for j in range(1, k+1):
                e.append((x, len(a)+(p-j)*(2*k-1)+2+i))
    return n, e


def biclique(a, b):
    return a+b, [(x, y) for x in range(a) for y in range(a, a+b)]


def union(*pieces):
    n, es = 0, []
    for size, edges in pieces:
        es.extend((u+n, v+n) for u, v in edges)
        n += size
    return n, es




def comps(g, vs):
    left = mask(len(g), vs)
    ans = []
    for x in vs:
        if left[x]:
            q = [x]
            left[x] = 0
            for u in q:
                for y in g[u]:
                    if left[y]:
                        left[y] = 0
                        q.append(y)
            ans.append(q)
    charge("components", len(vs)+sum(len(g[x]) for x in vs))
    return ans


def classify(g, r):
    other, odd = [], []
    side = bytearray(len(g))
    for a in comps(g, range(len(g))):
        if len(a) == r+1 and all(len(g[x]) == r for x in a):
            return None, []
        if len(a) == 2*r and len(g[a[0]])%2:
            b = list(g[a[0]])
            for y in b:
                side[y] = 1
            c = [x for x in a if not side[x]]
            if all(len(g[x]) == (len(c) if side[x] else len(b))
                   and all(side[x] != side[y] for y in g[x]) for x in a):
                odd.append((b, c) if len(b) <= len(c) else (c, b))
                continue
        other.append(a)
    return other, odd


def remove_pattern(g, vs, left, t, edges):
    if len(vs) < t:
        return
    adj = [bytearray(t) for _ in range(t)]
    for u, v in edges:
        adj[u][v] = adj[v][u] = 1
    order, pre = [], []
    while len(order) < t:
        v = max((u for u in range(t) if u not in order),
                key=lambda u: (sum(adj[u][w] for w in order), sum(adj[u])))
        pre.append(next((w for w in order if adj[v][w]), None))
        order.append(v)
    img = [-1]*t

    def search(i, x):
        charge("images")
        u = order[i]
        if x in img or len(g[x]) < sum(adj[u]):
            return False
        if any((img[w] in g[x]) != adj[u][w] for w in order[:i]):
            return False
        img[u] = x
        if i == t-1:
            charge("pattern_hits")
            for v in img:
                left[v] = 0
            ok = True
        else:
            ok = any(search(i+1, v) for v in g[img[pre[i+1]]] if left[v])
        img[u] = -1
        return ok

    for x in vs:
        if left[x]:
            search(0, x)


def through(g, x, r, left, stamp, mode=False):
    # One omitted neighbor for rigidity. For the reduction order, branch
    # on one missing pair, then solve each single-omission subproblem.
    row = [v for v in g[x] if left[v]]
    k = len(row)-r+1
    if k < 0 or k > 1+int(mode):
        return []
    if mode:
        row.sort()
    charge("root_square", len(row)**2)

    def find(skip, room):
        remaining = None
        for i, u in enumerate(row):
            if u in skip:
                continue
            for v in g[u]:
                stamp[v] = 1
            for j in range(i):
                v = row[j]
                if v in skip:
                    continue
                charge("pairs")
                if not stamp[v]:
                    if room == 2:
                        for w in g[u]:
                            stamp[w] = 0
                        ans = [find([w], 1) for w in (v, u)]
                        return min((a for a in ans if a is not None), default=None)
                    if not room:
                        remaining = []
                    elif remaining is None:
                        remaining = [v, u]
                    else:
                        remaining = [w for w in remaining if w in (u, v)]
                    if not remaining:
                        break
            for v in g[u]:
                stamp[v] = 0
            if remaining == []:
                return None
        if not room:
            return skip
        pool = remaining if remaining else [v for v in row if v not in skip]
        if not mode:
            check(remaining is not None, "uncolorable neighborhood")
        return sorted(skip+sorted(pool)[:room]) if mode else [pool[0]]

    omit = find([], k)
    if omit is None:
        return []
    return [x]+[u for u in row if u not in omit]


def rigid(g, vs, r):
    # g has empty rows outside vs, no edge with just one end in vs.
    charge("rigid")
    if not vs:
        return True
    if len(vs)%r or any(len(g[x]) > r for x in vs):
        return False
    left, stamp = mask(len(g), vs), bytearray(len(g))
    for t, e in patterns(r):
        remove_pattern(g, vs, left, t, e)
    if any(left[x] and sum(left[v] for v in g[x]) < r-1 for x in vs):
        return False
    for x in vs:
        if left[x]:
            q = through(g, x, r, left, stamp)
            if not q:
                return False
            for u in q:
                left[u] = 0
    return True


def decision(n, e, r):
    check(type(r) is int and r >= 3 and type(n) is int and n >= 0, "palette")
    old = enter()
    g = rows(n, e)
    if r >= n:
        leave(old, "decision_direct")
        return True
    check(theta(g) <= 2*r, "equality Ore")
    ordinary, odd = classify(g, r)
    ans = ordinary is not None
    if ans and len(odd) == 1 and n%r == 0:
        ans = not rigid(g, [x for a in ordinary for x in a], r)
    check(L["rigid"] <= 1 and L["images"] <= (1 << 30)*n and
          L["pairs"] <= L["root_square"] <= 4*L["input_slots"], "decision budget")
    leave(old, "decision")
    return ans


def colors(g, parts, vs=None):
    f = [-1]*len(g)
    for i, a in enumerate(parts):
        for x in a:
            check(f[x] == -1, "overlap")
            f[x] = i
    if vs is None:
        vs = range(len(g))
    check(sum(map(len, parts)) == len(vs) and all(f[x] >= 0 and
          all(f[x] != f[y] for y in g[x]) for x in vs), "partition")
    return f


def classes(f, r):
    p = [set() for _ in range(r)]
    for x, i in enumerate(f):
        if i >= 0:
            p[i].add(x)
    return p


def nb(g, x, a):
    charge("row", 1+len(g[x]))
    return [v for v in g[x] if v in a]


def distinct(lists):
    n = len(lists)
    m = max((c for a in lists for c in a), default=-1)+1
    match, inv = [-1]*n, [-1]*m
    for i in range(n):
        dest = -1
        prev, q = [-1]*m, [i]
        for x in q:
            for y in lists[x]:
                charge("augment_tests")
                if prev[y] < 0:
                    prev[y] = x
                    if inv[y] < 0:
                        dest = y
                        break
                    q.append(inv[y])
            if dest >= 0:
                break
        if dest < 0:
            return None, q
        while dest >= 0:
            x = prev[dest]
            inv[dest] = x
            dest, match[x] = match[x], dest
    return match, []


def dense_lift(lists, r):
    # At most one forbidden color per row except possibly the first.
    choice = [-1]*r
    used = bytearray(r)
    for j, row in enumerate(lists):
        for c in row:
            charge("dense_tests")
            if not used[c]:
                choice[j] = c
                used[c] = 1
                break
        if choice[j] < 0:
            check(j == r-1, "dense list")
            c = used.index(0)
            u = next(i for i in range(j) if c in lists[i] and choice[i] in row)
            choice[j], choice[u] = choice[u], c
    return choice


def add_edge(g, u, v):
    if v not in g[u]:
        g[u].append(v)
        g[v].append(u)


def direct(g, group):
    mark = mask(len(g), group)
    return [(v, [w for w in g[v] if not mark[w]]) for v in group]


def put_back(f, record, r):
    if record[0] == "fold":
        _, center, pairs = record
        colors0 = [f[x] for x, y, a, b in pairs]
        lists = [[c for c in range(r) if c not in colors0]]
        for x, y, a, b in pairs:
            lists.append([c for c in range(r) if all(c != f[v] for v in a)
                          or all(c != f[v] for v in b)])
        seq = dense_lift(lists, r)
        f[center] = seq[0]
        for (x, y, a, b), c, old in zip(pairs, seq[1:], colors0):
            if any(f[v] == c for v in a):
                x, y = y, x
            f[x], f[y] = c, old
    else:
        lists = [[i for i in range(r) if all(f[y] != i for y in a)] for x, a in record]
        seq = distinct(lists)[0] if r <= 5 else dense_lift(lists, r)
        check(seq is not None, "direct lists")
        for (v, _), c in zip(record, seq):
            f[v] = c


def local_big(g, f, r, v, a, count):
    marks = [-1]*len(g)
    for x in a:
        for t in g[x]:
            marks[t] = x
        for y in a:
            if x != y and marks[y] != x:
                for c in (f[x], f[y]):
                    if count[c] == int(c == f[x])+int(c == f[y]):
                        f[v], f[x], f[y] = c, f[v], f[v]
                        return True
    return False


def local(g, f, r, v):
    charge("local_tests")
    count = [0]*r
    for y in g[v]:
        count[f[y]] += 1
    for i in range(r):
        if i != f[v] and not count[i]:
            f[v] = i
            return True
    a = [x for x in g[v] if sum(f[z] == f[v] for z in g[x]) == 1]
    if r >= 6:
        charge("big_local_square", r*r)
        return local_big(g, f, r, v, a, count)
    for x, y in combinations(a, 2):
        if y in g[x]:
            continue
        for c in (f[x], f[y]):
            if count[c] == int(c == f[x])+int(c == f[y]):
                f[v], f[x], f[y] = c, f[v], f[v]
                return True
    return False


def switches(g, vs, f, r, depth):
    # Visit only the bounded neighborhood of a possible final move.
    def search(v, es, d):
        charge("switch_states")
        if local(g, f, r, v):
            return True
        if d:
            for x, y in es:
                charge("switch_tests")
                if sum(f[z] == f[y] for z in g[x]) == sum(f[z] == f[x] for z in g[y]) == 1:
                    f[x], f[y] = f[y], f[x]
                    if search(v, es, d-1):
                        return True
                    f[x], f[y] = f[y], f[x]
        return False

    for v in vs:
        a = {v}
        for _ in range(2*depth+1):
            a.update(y for x in list(a) for y in g[x])
        es = [(x, y) for x in a for y in g[x] if x < y and y in a]
        if search(v, es, depth):
            return True
    return False


def cycles_three(g, vs, f):
    nxt = [-1]*len(g)
    for v in vs:
        nxt[v] = next(y for y in g[v] if sum(f[z] == f[y] for z in g[v]) == 1)
    todo = mask(len(g), vs)
    cycles = []
    for v in vs:
        if todo[v]:
            a, u = [], v
            while todo[u]:
                todo[u] = 0
                a.append(u)
                u = nxt[u]
            check(u == v, "cycle")
            cycles.append(a)
    a = min(cycles, key=len)
    h = f[:]
    for x in a:
        h[x] = f[nxt[x]]
    if switches(g, vs, h, 3, 2):
        return h
    ia = mask(len(g), a)
    p = next(y for y in g[a[0]] if not ia[y])
    b = next(t for t in cycles if p in t)
    for c, d in ((a, b), (b, a)):
        flag = mask(len(g), d)
        for x in c:
            y = nxt[x]
            p, q = [next(z for z in g[v] if flag[z]) for v in (x, y)]
            if nxt[nxt[p]] == q:
                continue
            h = f[:]
            h[x], h[y], h[p] = f[y], f[x], f[x]
            w = q
            while w != p:
                h[w] = f[nxt[w]]
                w = nxt[w]
            check(any(local(g, h, 3, u) for u in vs), "cycle move")
            charge("cycle_suffix")
            return h
    raise Rejected("cycle obstruction")


def missing_pair(g, a, stamp):
    for v in a:
        for x in g[v]:
            stamp[x] = 1
        w = next((x for x in a if x != v and not stamp[x]), -1)
        for x in g[v]:
            stamp[x] = 0
        if w >= 0:
            return v, w
    return None


def large_step(g, vs, f, r):
    # Either return a rainbow clique or leave a near coloring in f.
    inc = [[] for _ in g]
    dup = [[] for _ in g]
    for x in vs:
        counts = [0]*r
        for y in g[x]:
            counts[f[y]] += 1
        for j in range(r):
            if not counts[j] and j != f[x]:
                f[x] = j
                return []
        for y in g[x]:
            if counts[f[y]] == 1:
                inc[y].append(x)
            else:
                dup[x].append(y)
    if any(len(g[v]) > r for v in vs):
        v = next(u for u in vs if len(g[u]) > r)
        check(local(g, f, r, v), "large move")
        return []
    stamp = bytearray(len(g))
    v = max(vs, key=lambda u: len(inc[u]))
    if len(inc[v]) >= r-1:
        if missing_pair(g, inc[v], stamp):
            check(local(g, f, r, v), "incoming")
            return []
        return [v]+inc[v][:r-1]
    done = bytearray(len(g))
    cnt = [0]*len(g)
    for v in vs:
        if done[v]:
            continue
        a = [v]+inc[v]
        charge("big_blocks")
        if missing_pair(g, a, stamp):
            check(local(g, f, r, v), "incoming")
            return []
        for x in a:
            done[x] = stamp[x] = 1
        ext = []
        for x in a:
            for y in g[x]:
                if not stamp[y]:
                    if cnt[y] == 0:
                        ext.append(y)
                    cnt[y] += 1
        for x in ext:
            if cnt[x] == r-1:
                return a+[x]
            if cnt[x] >= 3:
                t = [y for y in g[x] if stamp[y] and y not in dup[x]][:2]
                check(any(local(g, f, r, y) for y in t), "outside")
                return []
            cnt[x] = 0
        for u in a:
            if any(not stamp[x] for x in inc[u]):
                check(local(g, f, r, u), "external arc")
                return []
        for x in a:
            stamp[x] = 0
    v = vs[0]
    x, y = dup[v]
    z = next(u for u in inc[x] if f[u] != f[v])
    f[x], f[z] = f[z], f[x]
    check(local(g, f, r, y) or local(g, f, r, v), "block switch")
    charge("big_switch")
    return []


def square(g, vs):
    def go(a):
        charge("square_prefixes")
        if len(a) == 6:
            return a
        for v in g[a[-1]]:
            if v not in a and (len(a) == 1 or v in g[a[-2]]):
                p = go(a+[v])
                if p:
                    return p
        return []
    for v in vs:
        p = go([v])
        if p:
            return p
    return []


def compact(g, vs):
    rank = [-1]*len(g)
    for i, x in enumerate(vs):
        rank[x] = i
    return [[rank[v] for v in g[x] if rank[v] >= 0] for x in vs]


def split_port(g, vs, f, q, r):
    cut = mask(len(g), q)
    rest = [x for x in vs if not cut[x]]
    h = induced(g, rest)
    ports = []
    for x in q:
        a = [v for v in g[x] if not cut[v]]
        if not a:
            return h, rest
        if a[0] not in ports:
            ports.append(a[0])
    if r >= 6:
        x = ports[0]
        y = next(v for v in ports if f[v] != f[x])
        pairs = [(x, y)]
        if len(ports) >= 3:
            z = next(v for v in ports if v not in (x, y))
            pairs.append((x if f[x] != f[z] else y, z))
    else:
        pairs = combinations(ports, 2)
    for x, y in pairs:
        charge("port_trials")
        w = [row[:] for row in h]
        add_edge(w, x, y)
        if ((f[x] == f[y] and any(len(b) == r+1 and all(len(w[t]) == r for t in b)
                                   for b in comps(w, rest))) or rigid(w, rest, r)):
            continue
        if f[x] != f[y]:
            return w, rest
        a = f[x]
        for u in (x, y):
            for b in range(r):
                if b != a and all(f[z] != b for z in h[u]):
                    f[u] = b
                    charge("port_free")
                    return w, rest
        c = next(f[u] for u in ports if f[u] != a)
        b = next(i for i in range(r) if i not in (a, c))
        u, prev = x, -1
        path = []
        while True:
            adj = [v for v in h[u] if f[v] in (a, b)]
            if len(adj) > 2:
                f[u] = next(i for i in range(r) if i not in (a, b) and all(f[t] != i for t in h[u]))
                charge("port_branch")
                break
            path.append(u)
            succ = next((v for v in adj if v != prev), -1)
            if succ < 0:
                break
            prev, u = u, succ
        for t in path:
            f[t] = b if f[t] == a else a
        if y in path:
            charge("port_drop")
            return h, rest
        charge("port_path")
        return w, rest
    raise Rejected("ports")


def compensate(g, f, r):
    old = enter()
    n, vs = len(g), list(range(len(g)))
    check(r >= 3 and n%r == 0 and theta(g) <= 2*r, "compensation")
    if not n:
        leave(old, "compensate")
        return None
    validate(g, f, r)
    f = f[:]
    original = g
    if rigid(g, vs, r):
        check(L["images"] <= (1 << 30)*n and L["root_square"] <= 4*n*r, "rigid budget")
        leave(old, "compensate")
        return None
    history = []
    while True:
        charge("stages")
        charge("stage_area", n*r)
        counts = list(map(len, classes(f, r)))
        if max(counts) != min(counts):
            break
        if r >= 6:
            q = large_step(g, vs, f, r)
            if not q:
                break
        else:
            if any(len(g[x]) > r for x in vs):
                check(any(local(g, f, r, x) for x in vs), "high")
                break
            left, stamp = mask(n, vs), bytearray(n)
            q = []
            for x in vs:
                q = through(g, x, r, left, stamp)
                if q:
                    break
        if q:
            history.append(direct(g, q))
            g, vs = split_port(g, vs, f, q, r)
            for x in q:
                f[x] = -1
            charge("clique_descents")
            continue
        if any(local(g, f, r, x) for x in vs):
            break
        path = square(g, vs) if r == 4 else []
        if not path:
            if switches(g, vs, f, r, 3 if r == 4 else 2):
                break
            check(r == 3, "switch completeness")
            f = cycles_three(g, vs, f)
            break
        a, b, c, d, e, z = path
        if f[a] == f[z]:
            for seq in ([a, b, c], [a, b, d, c]):
                cand = f[:]
                for u, v in zip(seq, seq[1:]+seq[:1]):
                    cand[u] = f[v]
                if all(cand[x] != cand[y] for x in seq for y in g[x]):
                    f = cand
                    break
            charge("turns")
        check(f[a] != f[z], "square turn")
        q = [b, c, d, e]
        rest = [v for v in vs if v not in q]
        h = induced(g, rest)
        add_edge(h, a, z)
        if len({f[x] for x in q}) == 4 and rigid(h, rest, 4):
            # Only the original eight vertices of this component can matter.
            block = next(w for w in comps(g, vs) if a in w)
            check(len(block) == 8, "square component")
            tiny = compact(g, block)
            for word in product(range(4), repeat=8):
                charge("tiny_words")
                if ([word.count(i) for i in range(4)].count(2) == 2
                        and min(word.count(i) for i in range(4)) == 1
                        and all(word[x] != word[y] for x, y in arcs(tiny))):
                    for u, i in zip(block, word):
                        f[u] = i
                    break
            break
        history.append(direct(g, q))
        for x in q:
            f[x] = -1
        g, vs = h, rest
        charge("square_descents")
    for rec in reversed(history):
        put_back(f, rec, r)
    validate(original, f, r, True)
    check(L["big_local_square"] <= 8*n*n and L["root_square"] <= 128*n*n
          and L["components"] <= 128*n*n and L["dense_tests"] <= 2*n*n
          and L["switch_tests"] <= (1 << 95)*n, "deviation work")
    check(L["stage_area"] <= 2*n*n and L["stages"] <= n//r+1 and L["port_trials"] <= 10*(n//r) and
          L["rigid"] <= 1+11*(n//r) and L["big_blocks"] <= (n//r+1)**2*2 and
          L["square_prefixes"] <= 1400*n*n and L["images"] <= (1 << 34)*n*n
          and L["switch_states"] <= (1 << 80)*n and L["tiny_words"] <= 65536,
          "compensation budget")
    leave(old, "compensate")
    return f


def halves(g, a):
    # All callers have components of imbalance 0, 1, or 2.
    sign = [-1]*len(g)
    bins = [[], [], []]
    charge("orientation_slots", len(g))
    for x in a:
        if sign[x] >= 0:
            continue
        q, sign[x] = [x], 0
        u, v = set(), set()
        for y in q:
            (u, v)[sign[y]].add(y)
            for w in g[y]:
                if w not in a:
                    continue
                if sign[w] < 0:
                    sign[w] = 1-sign[y]
                    q.append(w)
                elif sign[y] == sign[w]:
                    return None
        if len(v) > len(u):
            u, v = v, u
        j = len(u)-len(v)
        check(j <= 2, "shore imbalance")
        bins[j].append((u, v))
    p, q = set(), set()
    for j in (2, 1, 0):
        for u, v in bins[j]:
            if len(p) > len(q):
                u, v = v, u
            p.update(u)
            q.update(v)
    return [p, q] if len(p) == len(q) else None


def access(g, parts):
    s = sum(map(len, parts))//len(parts)
    first, last = next(i for i, a in enumerate(parts) if len(a) == s-1), next(
        i for i, a in enumerate(parts) if len(a) == s+1)
    q, prev = [first], [None]*len(parts)
    for i in q:
        for j, a in enumerate(parts):
            if j in q:
                continue
            v = next((x for x in a if not nb(g, x, parts[i])), -1)
            if v >= 0:
                q.append(j)
                prev[j] = i, v
    if last in q:
        while last != first:
            j, v = prev[last]
            parts[last].remove(v)
            parts[j].add(v)
            last = j
        charge("move_paths")
        return parts, []
    return None, [parts[i] for i in q]+[parts[last]]+[
        a for i, a in enumerate(parts) if i not in q and i != last]


def gap(g, a, b):
    return next((x for x in a if not nb(g, x, b)), -1)


def clean_paths(g, s, x, b, h=None):
    # s is short, x full, b surplus. Optional h is a direct helper.
    charge("path_passes")
    four = h is not None
    xx = gap(g, x, s)
    check(xx >= 0, "witness")
    if four:
        hh = gap(g, h, s)
        check(hh >= 0, "helper")
        for c in x:
            if nb(g, c, s) and nb(g, c, h) and len(nb(g, c, b)) == 3:
                w = nb(g, c, h)[0]
                ys = nb(g, c, b)
                charge("immovable_star")
                if not nb(g, w, s):
                    return [s|{w}, x-{c}|{ys[0]}, h-{w}|{c}, b-{ys[0]}], None
                if len(nb(g, w, x)) == 1:
                    y = next(y for y in ys if y not in g[w])
                    return [s|{xx}, x-{xx,c}|{w,y}, h-{w}|{c}, b-{y}], None
                return [s|{xx}, x-{xx,c}|set(ys[:2]), h-{w}|{c}, b-set(ys[:2])|{w}], None
    ends = {}
    seen = bytearray(len(g))
    for v in b:
        a = nb(g, v, x)
        check(a, "empty contact")
        if len(a) > 1:
            continue
        u, prev, seq = v, -1, []
        while True:
            check(not seen[u], "path revisit")
            seen[u] = 1
            if u in x and (not nb(g, u, s) or (four and not nb(g, u, h))):
                export = u
                break
            seq.append(u)
            nxt = [z for z in nb(g, u, b if u in x else x) if z != prev]
            check(len(nxt) <= 1, "path branch")
            if not nxt:
                export = xx if u in b else -1
                break
            prev, u = u, nxt[0]
        if export >= 0:
            t = set(seq)
            ans = [(x-{export}) ^ t, b ^ t]
            if not nb(g, export, s):
                ans += [s|{export}]+([h] if four else [])
            else:
                ans += [s|{hh}, h-{hh}|{export}]
            return ans, None
        ends[v] = seq
    return None, ends


def three_core(g, s, x, b):
    ans, _ = access(g, [s, x, b])
    if ans:
        return ans, []
    # A direct or via-X repair was tested. All surplus vertices see both.
    ans, _ = clean_paths(g, s, x, b)
    if ans:
        return ans, []
    a = next(c for c in comps(g, x|b) if sum(v in b for v in c)*2 > len(c))
    alive = mask(len(g), a)
    deg = [0]*len(g)
    for y in a:
        if y in x:
            deg[y] = len(nb(g, y, b))
    q = [y for y in a if y in x and deg[y] <= 1]
    for y in q:
        alive[y] = 0
        for u in g[y]:
            if alive[u]:
                alive[u] = 0
                for z in g[u]:
                    if alive[z]:
                        deg[z] -= 1
                        if deg[z] == 1:
                            q.append(z)
    pivots = [u for u in a if alive[u] and u in x and deg[u] == 3]
    check(len(pivots) >= 2, "positive excess")
    return None, pivots


def repair_three(g, ordered, a):
    s = ordered[0]
    if a == 1:
        b = ordered[1]|ordered[2]
        for c in s:
            solo = [v for v in nb(g, c, b) if len(nb(g, v, s)) == 1]
            if len(solo) >= 2:
                for u, v in combinations(solo, 2):
                    p = halves(g, b-{u,v}|{c})
                    if p:
                        return [s-{c}|{u,v}]+p
                raise Rejected("solos")
        raise Rejected("payer count")
    _, x, b = ordered
    ans, piv = three_core(g, s, x, b)
    if ans:
        return ans
    u = piv[0]
    ans, other = three_core(g, x-{u}, s|{u}, b)
    if ans:
        return ans
    z = next(v for v in other if v != u)
    for u in piv[:2]:
        ans, _ = three_core(g, s-{z}|{u}, x-{u}|{z}, b)
        if ans:
            return ans
    raise Rejected("saturated triple")


def path_matching(g, s, x, h, b, ends):
    charge("matching_passes")
    paths, lists, heavy = [], [], []
    for y in b:
        if len(nb(g, y, x)) < 2:
            continue
        if len(g[y]) == 5:
            paths.append([y])
            heavy.append(True)
            lists.append(nb(g, y, x))
        else:
            seq = ends[y]
            z = seq[-1]
            if len(nb(g, z, x)) < 2:
                # Automatically prefer the end with only one X-contact.
                paths.append(seq)
                lists.append([len(g)+len(paths)])
            else:
                paths.append(seq)
                lists.append(nb(g, y, x)+nb(g, z, x))
            heavy.append(False)
    match, bad = distinct(lists)
    if match is not None:
        change = set()
        for i, u in enumerate(match):
            if u not in g[paths[i][0]]:
                change.update(paths[i])
        bb, hh = b ^ change, h ^ change
        result, _ = access(g, [s, x, hh, bb])
        if not result:
            result, _ = clean_paths(g, s, x, bb, hh)
        check(result, "matched surplus")
        return result, []
    weights = [0]*len(g)
    for i in bad:
        for w in lists[i]:
            weights[w] += 2 if heavy[i] else 1
    pos = [w for w in x if weights[w] > 4]
    check(len(pos) >= 2, "weight")
    charge("hall_failures")
    return None, pos


def repair_last(g, s, x, h, b):
    if gap(g, x, s) < 0:
        x, h = h, x
    if gap(g, h, s) < 0:
        w = gap(g, x, s)
        x, s = s|{w}, x-{w}
    # First remove every large surplus vertex with a single full contact.
    while True:
        ans, _ = access(g, [s, x, h, b])
        if ans:
            return ans
        ax, px = clean_paths(g, s, x, b, h)
        if ax:
            return ax
        ah, ph = clean_paths(g, s, h, b, x)
        if ah:
            return ah
        y = next((v for v in b if len(g[v]) == 5 and (v in px or v in ph)), -1)
        if y < 0:
            break
        if y in px:
            x ^= set(px[y])
            b ^= set(px[y])
        else:
            h ^= set(ph[y])
            b ^= set(ph[y])
        charge("large_path")
    # X,H,X as successive targets. Store assignments from the last target.
    assignments = []
    for turn in range(3):
        if turn:
            x, h = h, x
            ans, _ = access(g, [s, x, h, b])
            if ans:
                return ans
            ans, px = clean_paths(g, s, x, b, h)
            if ans:
                return ans
            ans, ph = clean_paths(g, s, h, b, x)
            if ans:
                return ans
        ans, pos = path_matching(g, s, x, h, b, ph)
        if ans:
            return ans
        via = [-1]*len(g)
        for v, seq in ph.items():
            if len(nb(g, v, x)) == len(nb(g, seq[-1], x)) == 2:
                via[seq[-1]] = v

        def release(w):
            outside = nb(g, w, h)
            if not outside:
                return
            path = set(ph[via[outside[0]]])
            h.symmetric_difference_update(path)
            b.symmetric_difference_update(path)

        for y, into_s, into_x in assignments:
            w = next((w for w in pos if w not in g[y]), -1)
            if w >= 0:
                release(w)
                charge("cross_assignment")
                return [s|{into_s}, x-{w}|{into_x}, h-{into_s,into_x}|{w,y}, b-{y}]
        assignments = []
        for w in pos:
            for y in nb(g, w, b):
                if len(g[y]) < 5:
                    continue
                z = next(t for t in nb(g, y, x) if t != w)
                if not nb(g, z, h):
                    assignments.append((y, w, z))
                elif not nb(g, z, s):
                    release(w)
                    assignments.append((y, z, w))
                if turn == 0 and assignments:
                    break
            if turn == 0 and assignments:
                break
        check(assignments, "positive assignment")
    triple = set(v for v, _, _ in assignments)
    w = set().union(*(set(nb(g, y, x|h)) for y in triple))
    check(len(triple) == 3 and len(w) == 4, "two shores")
    residual = [x-w, h-w, b-triple]
    for y in triple:
        v = nb(g, y, s)[0]
        z = next((u for u in triple if u not in g[v]), -1)
        if z < 0:
            continue
        i = next(j for j in range(3) if not nb(g, v, residual[j]))
        t = list(w)
        residual[i].update((v, z))
        pairs = [t[2:], triple-{z}]
        for j in range(3):
            if j != i:
                residual[j].update(pairs.pop())
        charge("shore_fill")
        return [s-{v}|set(t[:2])]+residual
    raise Rejected("K35")


def balance_payers(g, a, b):
    if b == 2:
        ans = halves(g, a)
        check(ans, "payer deletion")
        return ans
    charge("children")
    charge("child_area",len(a)**(b-1))
    vs = list(a)
    f = exact(len(a), arcs(compact(g, vs)), b)
    check(f is not None, "three child")
    p = [set() for _ in range(b)]
    for u, i in zip(vs, f):
        p[i].add(u)
    return p


def solo_finish(g, x, d, s, c, v, w, b):
    p = balance_payers(g, d-{v}, b)
    if w < 0:
        return [s|{c}, x-{c}|{v}]+p
    xx = x-{c}|{v}
    free = next((a for a in p if not nb(g, c, a)), None)
    if free is not None:
        free.add(c)
        return ([s] if s is not None else [])+[xx]+p
    row = next((a for a in p if w in a and len(nb(g, c, a)) == 1), None)
    if row is None:
        row = next(a for a in p if len(nb(g, c, a)) == 1)
    u = nb(g, c, row)[0]
    row.remove(u)
    row.add(c)
    if not nb(g, u, xx):
        xx.add(u)
        if s is not None:
            mark = gap(g, x, s)
            xx.remove(mark)
            s = s|{mark}
    else:
        target = next(a for a in p if not nb(g, u, a))
        target.add(u)
    return ([s] if s is not None else [])+[xx]+p


def bad_piece(g, d, p, b):
    # Truncated component search. Return the two shores or None.
    first = nb(g, p, d)
    if len(first) not in ((1, 3) if b == 2 else (3,)):
        return None
    a = set(first)
    c = set(nb(g, first[0], d))
    if len(c)+len(a) != 2*b or c & a:
        return None
    if all(set(nb(g, y, d)) == c for y in a) and all(set(nb(g, z, d)) == a for z in c):
        return c, a
    return None


def clean_epoch(g, x, d, s, bad, five=False):
    b = 2 if s is not None and not five else 3
    n = len(g)
    partner, comp = [-1]*n, [-1]*n
    for i, a in enumerate(comps(g, d)):
        for u in a:
            comp[u] = i
        if b == 2 and len(a)%2 == 0:
            ends = [v for v in a if len(nb(g, v, d)) == 1]
            if len(ends) == 2:
                u, v = ends
                partner[u], partner[v] = v, u
    # DFS. An undo marker follows every expanded arc.
    seen = bytearray(n)
    if bad:
        one, two = bad
        initial = sorted(max((one, two), key=lambda a: (len(a), -min(a))))
        seen[comp[initial[0]]] = 1
    else:
        initial = [v for v in d if len(nb(g, v, x)) == 1]
    stack = [(v, -1) for v in reversed(initial)]
    while stack:
        v, undo = stack.pop()
        if undo >= 0:
            x.remove(v)
            x.add(undo)
            d.remove(undo)
            d.add(v)
            continue
        charge("trials")
        c, = nb(g, v, x)
        if s is not None and not nb(g, c, s):
            return solo_finish(g, x, d, s, c, v, -1, b), False
        w = next((u for u in nb(g, c, d) if u != v and u not in g[v]
                  and len(nb(g, u, x)) == 1), -1)
        if w >= 0:
            return solo_finish(g, x, d, s, c, v, w, b), False
        if not bad and len(g[c]) <= 4:
            continue
        charge("exchanges")
        x.remove(c)
        x.add(v)
        d.remove(v)
        d.add(c)
        if len(g[c]) == 5 and not five:
            return None, True
        adj = nb(g, c, d)
        if b == 2 and len(adj) == 2 and partner[adj[0]] == adj[1]:
            nxt, key = adj, comp[adj[0]]
            charge("odd_continuations")
        elif five and len(adj) == 3 and all(y in g[z] for y, z in combinations(adj, 2)):
            nxt, key = adj, comp[adj[0]]
            charge("hard_clique")
        else:
            q = bad_piece(g, d, c, b)
            if not q:
                return None, True
            nxt, key = sorted(z for z in q[0] if z != c), comp[next(iter(q[1]))]
            charge("biclique_continuations")
        stack.append((v, c))
        check(key >= 0, "fresh component")
        if not seen[key]:
            seen[key] = 1
            stack.extend((w, -1) for w in reversed(nxt))
    check(not bad, "arrival capacity")
    return None, False


def triangle_count(g, x, s, d, reserve=False):
    # A successful return is equal, gains access, or increases the
    # number of degree-five payers. Otherwise this is an ordinary count.
    n = len(g)
    w = {v for v in x|s if len(nb(g, v, d)) == 5} if reserve else set()
    c, other = x-w, s-w
    p, t = len(x)-len(c), len(s)+1-len(other)
    if reserve:
        charge("reserve_counts")
        check(p >= 2 and t >= 2, "reserve sizes")
    h = [a[:] for a in g]
    a = d.copy()
    marked = {v for v in c if not nb(h, v, other)}
    isolated = set()
    if reserve:
        for v in d:
            for base, rest, need in ((c, other, p), (other, c, t)):
                if nb(g, v, base):
                    continue
                eligible = [u for u in w if u not in g[v]]
                if len(eligible) >= need-1:
                    add = set(eligible[:need-1])
                    charge("reserve_fill")
                    return [base|add|{v}, rest|(w-add)]+balance_payers(g, d-{v}, 2)
                isolated.add(v)
    hist = []

    def finish(z, out, pay, large=False):
        extra = set()
        if reserve:
            need = len(c)+p-len(z)-int(large)
            # At most two payers entered the target.
            extra = set([i for i in w if not nb(g, i, z)][:need])
            check(len(extra) == need, "bars")
            if large:
                # The target stays full. The other class is short.
                v = next(i for i in w-extra if not nb(g, i, z))
                extra.add(v)
        elif not large:
            check(len(z) == len(c), "triangle target")
        ans = [z|extra, out|(w-extra)]+pay
        for j, (row, ports) in enumerate(reversed(hist)):
            palettes = [ans[i] for i in (0, 2, 3)]
            lists = [[i for i in range(3) if v not in palettes[i]] for v in ports]
            give = distinct(lists)[0]
            check(give is not None, "triangle lists")
            for v, i in zip(row, give):
                palettes[i].add(v)
        return ans

    def fill(v, mark=None):
        out = other.copy()
        z = c|{v}
        if not reserve and mark is None:
            mark = next(iter(marked))
        if mark is not None:
            z.remove(mark)
            out.add(mark)
        return finish(z, out, balance_payers(h, a-{v}, 2))

    def high(u, v):
        charge("large_recipient")
        z = c-{u}|{v}
        pay = balance_payers(h, a-{v}, 2)
        free = next((row for row in pay if not nb(h, u, row)), None)
        if free is not None:
            free.add(u)
        else:
            row = next(row for row in pay if len(nb(h, u, row)) == 1)
            y = nb(h, u, row)[0]
            row.remove(y)
            row.add(u)
            dest = next((row for row in pay if not nb(h, y, row)), None)
            if dest is not None:
                dest.add(y)
            else:
                check(not nb(h, y, z), "low displacement")
                z.add(y)
                out = other.copy()
                if not reserve:
                    mark = next(iter(marked))
                    z.remove(mark)
                    out.add(mark)
                return finish(z, out, pay)
        return finish(z, other.copy(), pay, True)

    # Every eligibility change is incident with a deleted triangle or
    # a new edge. Schedule centers at distance at most two from its ends.
    queue = list(c)
    for u in queue:
        charge("center_tests")
        if u not in c:
            continue
        adj = nb(h, u, a)
        solo = [v for v in adj if len(nb(h, v, c)) == 1]
        if solo and u in marked:
            return fill(solo[0], u)
        if solo and len(g[u]) == 5:
            return high(u, solo[0])
        if len(adj) != 3 or len(solo) < 2:
            continue
        pair = next(((v, y) for v, y in combinations(solo, 2) if v in h[y]), None)
        if not pair:
            for v, y in combinations(solo, 2):
                pay = halves(h, a-{v,y}|{u})
                if pay:
                    z, out = c-{u}|{v,y}, other.copy()
                    if not reserve:
                        m = next(iter(marked))
                        z.remove(m)
                        out.add(m)
                    return finish(z, out, pay)
            raise Rejected("two solos")
        v, y = pair
        row = [u, v, y]
        ports = [next((z for z in nb(h, i, a) if z not in row), -1) for i in row]
        hist.append((row, ports))
        charge("triangles")
        c.remove(u)
        a.remove(v)
        a.remove(y)
        for i in row:
            for z in h[i]:
                h[z].remove(i)
            h[i] = []
        j, k = ports[1:]
        if min(j, k) >= 0:
            check(j != k, "splice")
            add_edge(h, j, k)
        for z in ports:
            if z < 0:
                continue
            if z not in isolated and not nb(h, z, c):
                return fill(z)
            queue.extend(nb(h, z, c))
    if reserve:
        raise Rejected("saturated odd shores")
    check(sum(len(nb(g, u, d)) == 5 for u in marked) >= 2, "surplus")
    return None


def fewer_access(g, order, a):
    x = order[0] if a == 1 else order[1]
    s = None if a == 1 else order[0]
    d = set().union(*order[a:])
    b = 4-a
    prior = (-1, -len(g))
    while True:
        charge("epochs")
        pieces = []
        for row in comps(g, d):
            if len(row) == 2*b:
                q = bad_piece(g, d, row[0], b)
                if q:
                    pieces.append(q)
        rank = (sum(len(g[v]) == 5 for v in d), -len(pieces))
        check(rank > prior, "cleaning progress")
        prior = rank
        if pieces or b == 3:
            result, progress = clean_epoch(g, x, d, s, pieces[0] if pieces else None)
        else:
            result, progress = None, False
        if result:
            return result
        if progress:
            continue
        check(a == 2, "short count")
        for turn in range(3):
            if turn == 1:
                z = next(v for v in x if len(nb(g, v, d)) == 5)
                result = triangle_count(g, s|{z}, x-{z}, d)
            else:
                result = triangle_count(g, x, s, d, turn == 2)
            if result:
                if all(len(u) == len(g)//4 for u in result):
                    return result
                # Triangle lifts may release an additional accessible class.
                s2 = next(v for v in result if len(v) == len(g)//4-1)
                x2 = result[0]
                d2 = result[2]|result[3]
                if gap(g, d2, s2) >= 0 or gap(g, d2, x2) >= 0:
                    return result
                x, s, d = x2, s2, d2
                break
        else:
            raise Rejected("unresolved count")


def repair(g, p):
    old = enter()
    n, r = len(g), len(p)
    a = 0
    while True:
        charge("access_passes")
        ans, order = access(g, p)
        if ans:
            break
        aa = next(i for i, row in enumerate(order) if len(row) > n//r)
        check(aa > a, "access growth")
        a = aa
        charge("access_"+str(a))
        if r == 5:
            ans = repair_five(g, order, a)
        elif r == 3:
            ans = repair_three(g, order, a)
        elif a == 3:
            ans = repair_last(g, *order)
        else:
            ans = fewer_access(g, order, a)
        f = colors(g, ans)
        if all(len(u) == n//r for u in ans):
            break
        validate(g, f, r, True)
        p = ans
    validate(g, colors(g, ans), r)
    check(L["child_area"] <= (0 if r == 3 else 2*n**(r-2)), "child area")
    if r == 5:
        check(L["access_passes"] <= 5 and L["children"] <= 2 and L["trials"] <= 8*n*n
              and L["five_paths"] <= 6*n+24 and L["five_deletions"] <= 5*n
              and L["row"] <= 65536*n*n and L["augment_tests"] <= 32*n*n, "five budget")
        leave(old, "repair5")
        return ans
    check(L["access_passes"] <= r and L["children"] <= 1 and L["path_passes"] <= 2*n+12
          and L["epochs"] <= 6*n+2 and L["trials"] <= 32*n*n and
          L["triangles"] <= 6*n*n and L["center_tests"] <= 120*n*n and
          L["matching_passes"] <= 3 and L["augment_tests"] <= 64*n*n, "repair budget")
    check(L["row"]+L["components"]+L["orientation_slots"] <= 65536*(n if r == 3 else n*n),
          "repair scans")
    leave(old, "repair"+str(r))
    return ans

def route(g, root, targets, active):
    charge("bfs_slots", len(g))
    prev, q = {root: None}, [root]
    for x in q:
        if x in targets:
            path = [x]
            while prev[x] is not None:
                x = prev[x]
                path.append(x)
            return path[::-1]
        for y in nb(g, x, active):
            if y not in prev:
                q.append(y)
                prev[y] = x
    return []


def circuit(g, comp):
    # In a regular component take an end block by minimizing a branch.
    charge('circuit_mass', len(comp))
    sides = ((len(w), cut, w) for cut in comp for w in comps(g, comp-{cut}))
    _, cut, row = min(sides, key=lambda u:u[0])
    pool = set(row) | {cut}
    edge = next(((x, y) for x, y in ((u,v) for u in pool for v in g[u] if u < v and v in pool)
                 if set(g[x]).intersection(g[y], pool)), None)
    if edge:
        base = set(edge)
        for x in pool-base:
            if len(nb(g, x, base)) == len(base):
                base.add(x)
    else:
        cyc = None
        for x, y in ((u,v) for u in pool for v in g[u] if u < v and v in pool):
            for z in nb(g, x, pool-{y}):
                path = route(g, y, {z}, pool-{x})
                if path:
                    if cyc is None or len(path)+1 < len(cyc):
                        cyc = [x]+path
        if len(cyc)%2 == 0:
            return cyc
        base = set(cyc)
    for x in pool-base:
        contacts = nb(g, x, base)
        if len(contacts) < 2:
            continue
        if edge:
            z = min(base-set(contacts))
            return [x, contacts[0], z, contacts[1]]
        indices = [i for i, y in enumerate(cyc) if y in contacts]
        ring = cyc*2
        idx = indices+[len(cyc)+i for i in indices]
        for j in range(len(indices)):
            if (idx[j+1]-idx[j])%2 == 0:
                return [x]+ring[idx[j]:idx[j+1]+1]
        return ring[idx[0]:idx[2]+1]+[x]
    exterior = pool-base
    path = None
    for u in exterior:
        a = nb(g, u, base)
        if not a:
            continue
        targets = {v for v in exterior if any(y != a[0] for y in nb(g, v, base))}
        w = route(g, u, targets, exterior)
        if w and (path is None or len(w)+2 < len(path)):
            path = a+w+nb(g, w[-1], base)
    x, y = path[0], path[-1]
    if edge:
        tail = [] if len(path)%2 == 0 else [min(base-{x, y})]
    else:
        i, j = cyc.index(x), cyc.index(y)
        ring = cyc[j:]+cyc[:j]
        tail = ring[1:ring.index(x)]
        if (len(path)+len(tail))%2:
            tail = ring[ring.index(x)+1:][::-1]
    return path[1:]+tail+[x]


def insert_hole(g, vs, groups, root):
    r = len(groups)
    color = {x: i for i, group in enumerate(groups) for x in group}
    color.pop(root)
    comp = set(next(block for block in comps(g, vs) if root in block))
    walk = [root]
    if len(g[root]) >= r:
        low = {x for x in comp if len(g[x]) < r}
        if low:
            walk = route(g, root, low, comp)
        else:
            ring = circuit(g, comp)
            check(len(ring)%2 == 0 and len(ring) == len(set(ring)) and
                  len(nb(g, ring[0], set(ring))) == 2 and
                  all(w in g[v] for v, w in zip(ring, ring[1:]+ring[:1])), "even circuit")
            walk = route(g, root, {ring[0]}, comp)+(ring[1:]+ring[:1])*(len(ring)-1)
            charge("circuits")
    for j, x in enumerate(walk):
        charge("hole_steps")
        if j:
            color[walk[j-1]] = color.pop(x)
        forbid = {color[y] for y in nb(g, x, vs)}
        for i in range(r):
            if i not in forbid:
                color[x] = i
                out = [set() for _ in groups]
                for y in color:
                    out[color[y]].add(y)
                check(colors(g, out, vs), "hole propriety")
                return out
    raise Rejected("stuck hole")





# Fixed-palette deterministic maximum-degree solver (all fixed r >= 3, Delta <= r).
def _make_fixed_delta():
    def need(ok, why):
        if not ok:
            raise Rejected(why)

    stats = Counter()


    def add(g, x, y):
        need(x != y, "loop")
        g[x].add(y)
        g[y].add(x)


    def graph(n, edges=()):
        g = {x: set() for x in range(n)}
        for x, y in edges:
            add(g, x, y)
        return g


    def edges(g):
        return [(x, y) for x in sorted(g) for y in sorted(g[x]) if x < y]


    def ind(g, V):
        return {x: g[x] & V for x in sorted(V)}


    def union(parts):
        return set().union(*parts)


    def delta(g):
        return max(map(len, g.values()), default=0)


    def complete(V):
        return list(combinations(sorted(V), 2))


    def bip(i, j):
        return graph(i + j, product(range(i), range(i, i+j)))


    def disjoint(*graphs):
        e, n = [], 0
        for g in graphs:
            ids = {x: i+n for i, x in enumerate(sorted(g))}
            e.extend((ids[x], ids[y]) for x, y in edges(g))
            n += len(g)
        return graph(n, e)


    def components(g):
        left = set(g)
        while left:
            q = [min(left)]
            left.remove(q[0])
            for x in q:
                for y in sorted(g[x] & left):
                    left.remove(y)
                    q.append(y)
            yield set(q)


    def specials(g, r):
        for C in components(g):
            if len(C) not in (r+1, 2*r) or any(len(g[x]) != r for x in C):
                continue
            if len(C) == r+1:
                yield C, True
            else:
                Y = g[min(C)]
                X = C-Y
                if all(g[x] == Y for x in X) and all(g[y] == X for y in Y):
                    yield C, False


    def admissible(g, r):
        need(r >= 3 and delta(g) <= r, "degree")
        for _, cl in specials(g, r):
            need(not cl, "clique")
            need(r % 2 == 0, "odd biclique")


    def validate(g, c, mode="equal"):
        need(union(c) == set(g) and sum(map(len, c)) == len(g), "partition")
        need(all(not (g[x] & C) for C in c for x in C), "improper")
        sizes = sorted(map(len, c))
        s = len(g) // len(c)
        if mode == "equal":
            need(sizes[0] == sizes[-1], "not equal")
        if mode == "near":
            need(sizes == [s-1]+[s]*(len(c)-2)+[s+1], "not near")
        if mode == "equitable":
            need(sizes[-1]-sizes[0] <= 1, "spread")


    def two(g):
        # Orient whole bipartite components. Handles a possible degree-three survivor.
        dp = {0: []}
        for K in components(g):
            q = [min(K)]
            f = {q[0]: 0}
            for x in q:
                for y in sorted(g[x]):
                    if y not in f:
                        f[y] = 1-f[x]
                        q.append(y)
                    if f[x] == f[y]:
                        return None
            X = {x for x in K if f[x]}
            new = {}
            for size, old in dp.items():
                for Y in (X, K-X):
                    new[size+len(Y)] = old + [Y]
            dp = new
        if len(g)//2 in dp:
            X = union(dp[len(g)//2])
            return [X, set(g)-X]
        return None


    def matching(rows):
        # Iterative bipartite augmentation for maximum cardinality.
        m = {}
        for x in sorted(rows):
            q, seen, parent = [x], {x}, {}
            for z in q:
                done = False
                for y in sorted(rows[z]):
                    if y not in m:
                        while True:
                            m[y] = z
                            if z == x:
                                break
                            z, y = parent[z]
                        done = True
                        break
                    w = m[y]
                    if w not in seen:
                        q.append(w)
                        seen.add(w)
                        parent[w] = (z, y)
                if done:
                    break
        return m


    def lift(c, local, history, extra=None):
        for J, ports in reversed(history):
            rows = {}
            for x in J:
                rows[x] = {i for i in local if not (ports[x] & c[i])}
                if extra in ports[x]:
                    rows[x].discard(local[0])
            m = matching(rows)
            need(len(m) == len(J), "port lift")
            for i, x in m.items():
                c[i].add(x)
        return c


    def even_route(g, u):
        # Find a low vertex, or a chordless-at-the-start even circuit.
        K = next(C for C in components(g) if u in C)
        def path(h, a, destinations):
            q, parent = [a], {a: None}
            for x in q:
                if x in destinations:
                    p = []
                    while x is not None:
                        p.append(x)
                        x = parent[x]
                    return p[::-1]
                for y in sorted(h[x]):
                    if y not in parent:
                        parent[y] = x
                        q.append(y)
            return []
        low = {x for x in K if len(g[x]) < delta(g)}
        if low:
            return path(g, u, low), []
        _, v, J = min(((len(C), x, C) for x in sorted(K) for C in components(ind(g, K-{x}))),
                      key=lambda t: t[:2])
        F = J | {v}
        def finish(cycle):
            return path(g, u, {cycle[0]}), cycle[1:]+cycle[:1]
        best = None
        for x in sorted(F):
            h = ind(g, F-{x})
            for y, z in combinations(sorted(g[x] & F), 2):
                p = path(h, y, {z})
                if p and (best is None or len(p)+1 < len(best)):
                    best = [x]+p
        need(best is not None, "no cycle")
        if len(best) % 2 == 0:
            return finish(best)
        clique = len(best) == 3
        C = set(best)
        if clique:
            for x in sorted(F-C):
                if C <= g[x]:
                    C.add(x)
            for x in sorted(F-C):
                if len(g[x] & C) >= 2:
                    y, z = sorted(g[x] & C)[:2]
                    return finish([x, y, min(C-g[x]), z])
        ear = None
        for x, y in combinations(sorted(C), 2):
            h = ind(g, (F-C) | {x, y})
            h[x].discard(y)
            h[y].discard(x)
            p = path(h, x, {y})
            if p and (ear is None or len(p) < len(ear)):
                ear = p
        need(ear is not None, "no ear")
        x, y = ear[0], ear[-1]
        if clique:
            routes = [[], [min(C-{x, y})]]
        else:
            i = best.index(y)
            z = best[i:]+best[:i]
            i = z.index(x)
            routes = [z[1:i], z[i+1:][::-1]]
        mid = next(z for z in routes if (len(ear)+len(z)) % 2 == 0)
        return finish(ear[1:]+mid+[x])


    def hole(g, c, u):
        def insert(z):
            for C in c:
                if not (g[z] & C):
                    C.add(z)
                    return True
            return False
        if insert(u):
            return
        stats["blocked_hole"] += 1
        route, cycle = even_route(g, u)
        for v in route[1:]+cycle*len(cycle):
            C = next(T for T in c if v in T)
            C.remove(v)
            C.add(u)
            u = v
            if insert(u):
                return
        raise RuntimeError("blocked walk")


    def arc(g, P, Q):
        return next((x for x in sorted(P) if not g[x] & Q), None)


    def tree(g, A, avoid=-1):
        parent = {0: -1}
        q = [0]
        for i in q:
            for j in range(1, len(A)):
                if j != avoid and j not in parent and arc(g, A[j], A[i]) is not None:
                    parent[j] = i
                    q.append(j)
        return parent


    def leaves(t):
        return sorted(set(t)-set(t.values()))


    def choose(g, A, start=None):
        t = tree(g, A) if start is None else start
        need(len(t) == len(A), "access")
        while True:
            F = leaves(t)
            non = sorted(set(t)-set(F))
            P = next(i for i in non if not any(t[j] == i for j in non))
            for x in F:
                if t[x] == P:
                    alts = [j for j in non if j != P and arc(g, A[x], A[j]) is not None]
                    if not alts:
                        return t, P, x
                    t[x] = alts[0]
            need(len(leaves(t)) > len(F), "leaf gain")


    def moved(g, c, i, t):
        a = [set(C) for C in c]
        edits = []
        while i:
            j = t[i]
            x = arc(g, a[i], a[j])
            need(x is not None, "lost arc")
            edits.append((i, j, x))
            i = j
        for i, j, x in reversed(edits):
            a[i].remove(x)
            a[j].add(x)
        return a


    def marks(g, A, i):
        return {x for x in A[i] if any(not g[x] & A[j] for j in range(len(A)) if j != i)}


    def export(g, A, i, x=None, via=None):
        if not i:
            return [set(C) for C in A]
        t = tree(g, A, i)
        if x is None:
            x = min(marks(g, A, i))
        j = via if via is not None else next(j for j in sorted(t) if not g[x] & A[j])
        a = moved(g, A, j, t)
        a[i].remove(x)
        a[j].add(x)
        return a


    def phi(g, X, B, b):
        return sum(t*(t-1)//2 for t in (max(0, len(g[x] & B)-b-1) for x in X))


    class ReturnState(Exception):
        def __init__(self, c):
            self.c = c


    def output(c):
        raise ReturnState(c)


    def balance(g, b):
        """Balance only on a committed outcome. At most one full recursive call."""
        stats["balances"] += 1
        if b == 2:
            c = two(g)
            need(c is not None, "two balance")
            return c
        bad = []
        for C, clique in specials(g, b):
            need(not clique, "recursive clique")
            if b % 2:
                bad.append(C)
        if bad and len(g) % b == 0:
            for K in components(g):
                X = {x for x in K if len(g[x]) == b}
                Y = K-X
                if len(X) == b-1 and len(Y) == b and all(g[x] == Y for x in X) and all(g[y] == X for y in Y):
                    c = balance(ind(g, set(g)-K), b)
                    i = max(range(b), key=lambda t: len(c[t]))
                    c[i].add(min(Y))
                    Z = sorted(X)+sorted(Y-{min(Y)})
                    for j in range(b):
                        if j != i:
                            c[j].update(Z[:2])
                            Z = Z[2:]
                    return c
        V = set(g)-union(bad)
        need(len(V) % b in (0, 1) and (not bad or len(V) % b), "recursive residue")
        z = min(V) if len(V) % b else None
        h = ind(g, V-{z})
        c = solve_equal(h, b)
        if z is not None:
            hole(ind(g, V), c, z)
        for C in bad:
            i = max(range(b), key=lambda j: len(c[j]))
            j = (i+1) % b
            Y = g[min(C)]
            X, Y = sorted(C-Y), sorted(Y)
            c[i].add(X[0])
            c[j].update(Y[:3])
            pairs = X[1:]+Y[3:]
            for k in range(b):
                if k not in (i, j):
                    c[k].update(pairs[:2])
                    pairs = pairs[2:]
        validate(g, c, "equitable")
        return c


    def swap(g, A, D, i, v, b, prefer=None):
        """One solo exchange. v is deletable, even if D is not colorable."""
        p, = g[v] & A[i]
        if i and p in marks(g, A, i):
            a = export(g, A, i, p)
            a[i].add(v)
            output(a+balance(ind(g, D-{v}), b))
        a = [set(C) for C in A]
        a[i].remove(p)
        a[i].add(v)
        for w in sorted(D-{v}-g[v], key=lambda x: (x != prefer, x)):
            if g[w] & A[i] == {p}:
                c = balance(ind(g, D-{v}), b)
                for C in c:
                    if not C & g[p]:
                        C.add(p)
                        output(a+c)
                C = next(Z for Z in c if w in Z)
                C.remove(w)
                C.add(p)
                a = export(g, A, i)
                a[i].remove(p)
                a[i].update((v, w))
                output(a+c)
        return a, (D-{v}) | {p}, p


    def chain(g, A, D, i, v, b, branch=0):
        stats["entered_chain"] += 1
        old, a, E = A[i], A, D
        for step in range(len(old)):
            a, E, p = swap(g, a, E, i, v, b)
            Q = next((C for C, _ in specials(ind(g, E), b) if p in C), None)
            if Q is None:
                return a, E, p
            U = sorted(x for x in g[p] & Q if g[x] & a[i] & old)
            need(len(U) > branch, "continuation")
            v = U[branch]
            branch = 0
        raise RuntimeError("chain did not stop")


    def take(S, n):
        need(0 <= n <= len(S), "quota")
        return set(sorted(S)[:n])


    def erase(h, C, D, W, c, T, b, history, pin=None):
        # pin is an extra vertex on an odd cycle, separate from the ordinary side.
        J = T | {c}
        V = (C | D | W | ({pin} if pin is not None else set())) - J
        ports = {x: V & h[x] for x in J}
        need(all(len(row) <= 1 for row in ports.values()), "port degree")
        R = D-T
        cand = []
        P = union(ports[x] for x in T)
        if b == 2 and all(ports[x] for x in T) and not P & W:
            if len(P) == 2:
                cand = [tuple(sorted(P))]
            else:
                need(P == {pin}, "coincident ports")
                if ports[c] == P:
                    return False
                if ports[c]:
                    cand = [(pin, min(ports[c]))]
        elif all(ports.values()):
            if P & W:
                cand = [(min(P & W), min(ports[c]))]
            else:
                cand = complete(P)
                need(cand, "common port")
        if cand:
            for x, y in cand:
                old = x in h[y]
                add(h, x, y)
                if b == 2 or not (x in R and y in R) or not any(specials(ind(h, R), b)):
                    break
                need(not old, "old exception")
                h[x].remove(y)
                h[y].remove(x)
            else:
                raise RuntimeError("port diversion")
        history.append((J, ports))
        C.remove(c)
        D.difference_update(T)
        return True


    def local(g, A, B, i, b, reserve=None, replay=()):
        """Local test or return the exhausted triangle data, with an optional fixed prefix."""
        h = ind(g, set(g))
        W, I = (set(), set()) if reserve is None else reserve
        C, D = A[i]-W, set(B)
        M = marks(g, A, i) if reserve is None else {x for x in C if len(g[x] & B) >= b+2}
        hist, sched = [], []
        loc = [i]+list(range(len(A), len(A)+b))

        def finish(incoming, rest, remove=None, mark=None, extra=None):
            if reserve is None:
                a = export(g, A, i, mark) if extra is None else [set(Z) for Z in A]
                a[i] &= C
            else:
                a = [Z-W for Z in A]
                a[i] = C-{mark}
                if mark is not None:
                    j = next(j for j, Z in enumerate(a) if j != i and not g[mark] & Z)
                    a[j].add(mark)
            a[i].discard(remove)
            a[i].update(incoming)
            if reserve is not None:
                q = len(D)//b
                placed = take(W-union(h[x] for x in incoming), q-len(a[i]))
                a[i].update(placed)
                left = W-placed
                hole_idx = next(j for j in range(len(a)) if j != i)
                for j in range(len(a)):
                    if j != i:
                        chunk = take(left, len(B)//b-len(a[j])-int(extra is not None and j == hole_idx))
                        a[j].update(chunk)
                        left -= chunk
                need(not left, "reserve fill")
            output(lift(a+rest, loc, hist, extra))

        while True:
            solos = {x: set() for x in C}
            for y in sorted(D-I):
                row = h[y] & C
                if not row or (len(row) == 1 and row <= M):
                    finish({y}, balance(ind(h, D-{y}), b), mark=min(row) if row else None)
                if len(row) == 1:
                    solos[min(row)].add(y)
            choice = None
            if len(sched) < len(replay):
                c, T = replay[len(sched)]
                need(c in C-M and T <= solos[c] and len(T) == 2 and max(T) in h[min(T)], "replay")
                choice = c, T
            else:
                for c in sorted(C-M):
                    Y = solos[c]
                    if b >= 3:
                        pair = next(((v, w) for w in sorted(Y) if len(h[w] & D) == b
                                     for v in sorted(Y-{w}-h[w])), None)
                        if pair:
                            v, w = pair
                            rest = balance(ind(h, D-{v}), b)
                            for Z in rest:
                                if not Z & h[c]:
                                    Z.add(c)
                                    finish({v}, rest, remove=c, extra=w)
                            Z = next(Z for Z in rest if w in Z)
                            Z.remove(w)
                            Z.add(c)
                            finish({v, w}, rest, remove=c)
                    if len(Y) < b:
                        continue
                    # For b >= 3 a clique can be found by omitting at most one vertex.
                    for T in combinations(sorted(Y), b):
                        if all(y in h[x] for x, y in combinations(T, 2)):
                            choice = c, set(T)
                            break
                    if choice:
                        break
                    for v, w in combinations(sorted(Y), 2):
                        if w not in h[v]:
                            R = ind(h, (D-{v, w}) | {c})
                            rest = two(R) if b == 2 else balance(R, b)
                            if rest is not None:
                                finish({v, w}, rest, remove=c)
                    raise RuntimeError("pair restore")
            if choice is None:
                break
            c, T = choice
            sched.append((c, T))
            need(erase(h, C, D, W, c, T, b, hist), "ordinary erasure")
            stats["deleted"] += 1
        need(len(sched) >= len(replay), "incomplete prefix")
        need(reserve is None or I, "reserve contradiction")
        if reserve is None:
            need(i and sum(len(g[x] & B)-2*b for x in M) >= 2, "load contradiction")
        Y = {x for x in D if len(g[x] & C) >= 2}
        return sched, C, D, Y


    def missing_contact(g, A, B):
        """Return the first payer and accessible class with no edge between them."""
        for v in sorted(B):
            for j, part in enumerate(A):
                if not g[v] & part:
                    return v, j
        return None


    def finish_after_shift(g, A, B, b):
        # A[0] is the new short class. An intermediate class may also
        # have lost the only neighbor of a payer. B is still clean.
        lost = missing_contact(g, A, B)
        if lost is None:
            return
        v, j = lost
        t = tree(g, A)
        need(j in t, "lost route after vacancy shift")
        a = moved(g, A, j, t)
        a[j].add(v)
        stats["shift_fill_short" if j == 0 else "shift_fill_full"] += 1
        output(a + balance(ind(g, B-{v}), b))


    def boundary(g, A, B, b):
        stats["entered_boundary"] += 1
        s = len(B)//b
        W = {x for x in union(A) if len(g[x] & B) == 2*b+1}
        if not W & A[0]:
            a = [set(C) for C in A]
            x = min(W & a[1])
            a[0].add(x)
            a[1].remove(x)
            a[0], a[1] = a[1], a[0]
            finish_after_shift(g, a, B, b)
            local(g, a, B, 1, b)
            raise RuntimeError("missing root reserve")
        cores = [Z-W for Z in A]
        I = set()
        for y in sorted(B):
            for i, C in enumerate(cores):
                if not g[y] & C:
                    I.add(y)
                    if len(W-g[y]) >= s-len(C)-1:
                        a = [set(U) for U in cores]
                        a[i].add(y)
                        left = set(W)
                        for j in [i]+[k for k in range(len(A)) if k != i]:
                            U = take(left-g[y] if j == i else left, s-len(a[j]))
                            a[j].update(U)
                            left -= U
                        output(a+balance(ind(g, B-{y}), b))
        local(g, A, B, 0, b, (W, I))
        raise RuntimeError("forbidden reserve biclique")


    def many(g, A, B, i, helpers, b):
        stats["entered_many"] += 1
        while True:
            d = {x: len(B & g[x]) for x in A[i]}
            val = phi(g, A[i], B, b)
            nxt = None
            for v in sorted(B):
                if not any(d[x] >= b+3 for x in g[v] & A[i]):
                    continue
                for j in helpers:
                    if len(g[v] & A[j]) != 1:
                        continue
                    for k in range(1 if g[v] & B else 2):
                        a, E, z = chain(g, A, B, j, v, b, k)
                        if phi(g, a[i], E, b) < val:
                            nxt = a, E
                            break
                        check_group(g, a, E, [i]+helpers, b)
                        for u in sorted(E):
                            if len(g[u] & a[i]) == 1:
                                swap(g, a, E, i, u, b)
                        if len(g[z] & A[i]) < 2:
                            local(g, a, E, i, b)
                            raise RuntimeError("solo endpoint")
                    if nxt:
                        break
                if nxt:
                    break
            need(nxt is not None, "convex gap")
            stats["convex"] += 1
            A, B = nxt
            check_group(g, A, B, [i]+helpers, b)
            local(g, A, B, i, b)


    def check_group(g, A, B, group, b):
        need(missing_contact(g, A, B) is None, "missing payer contact")
        for i in group:
            t = tree(g, A, i)
            if len(t) < len(A)-1:
                U = set(range(len(A)))-set(t)-{i}
                for j in sorted(U):
                    if len(tree(g, A, j)) == len(A)-1:
                        local(g, A, B, j, b)
                        raise RuntimeError("small terminal")
                raise RuntimeError("blocked tree")


    def replay_pin(g, A, i, j, a, O, p, schedule, C, D):
        stats["entered_replay_pin"] += 1
        # O is the even ordinary set, p lies on the unique odd cycle.
        x, = g[p] & A[i]
        if not g[x] & a[j]:
            c = moved(g, a, j, tree(g, a, i))
            c[j].add(x)
            c[i].remove(x)
            c[i].add(p)
            output(c+two(ind(g, O)))
        if x in C and sum(g[y] & C == {x} for y in D) != 1:
            return
        if x in C:
            w = next(v for v in D if g[v] & C == {x})
            if w in O and g[w] & A[i] == {x} and w not in g[p]:
                rest = two(ind(g, (O-{w}) | {x}))
                if rest is not None:
                    c = moved(g, a, i, tree(g, a, j))
                    c[i].remove(x)
                    c[i].update((p, w))
                    output(c+rest)
        h, R, X, hist = ind(g, set(g)), set(O), set(A[i]), []
        for z, T in schedule:
            if not erase(h, X, R, set(), z, T, 2, hist, p):
                need(z == x and T <= union(A + [O]) and not T & union(A), "failure pair")
                if max(T) not in g[min(T)]:
                    swap(g, A, set(g)-union(A), i, min(T), 2)
                    raise RuntimeError("spliced pair")
                for u in sorted(T-g[p]):
                    c = moved(g, a, i, tree(g, a, j))
                    c[i].remove(x)
                    c[i].update((p, u))
                    rest = two(ind(g, (O-{u}) | {x}))
                    need(rest is not None, "tip balance")
                    output(c+rest)
                return
        c = moved(g, a, i, tree(g, a, j))
        c[i] &= X
        c[i].add(p)
        if x in X:
            w = next(v for v in D if g[v] & C == {x})
            if w not in R or w in h[p]:
                return
            c[i].remove(x)
            c[i].add(w)
            R.remove(w)
            R.add(x)
        rest = two(ind(h, R))
        if rest is not None:
            output(lift(c+rest, [i, len(A), len(A)+1], hist))


    def few(g, A, B, i, helpers):
        stats["entered_few"] += 1
        data = local(g, A, B, i, 2)
        while True:
            schedule, C, D, Y = data
            alternatives = []
            endings = {}
            def test(a, E, order):
                if two(ind(g, E)) is None:
                    return
                check_group(g, a, E, [i]+helpers, 2)
                diff = local(g, a, E, i, 2, replay=order)
                if (len(diff[0]), -len(diff[-1])) > (len(schedule), -len(Y)):
                    alternatives.append((a, E, diff))
            for j in helpers:
                for y in sorted(D):
                    if len(A[j] & g[y]) != 1:
                        continue
                    a, E, v = A, B, y
                    order = list(schedule)
                    for _ in range(len(A[j])):
                        O = E-{v}
                        a, E, p = swap(g, a, E, j, v, 2)
                        colorable = two(ind(g, E)) is not None
                        if colorable:
                            test(a, E, order)
                        else:
                            replay_pin(g, A, i, j, a, O, p, order, C, D)
                        if alternatives:
                            break
                        if colorable or g[p] & C:
                            if not colorable:
                                # Extra exchanges cover the reversals in both collision tests.
                                for u in sorted(g[p] & E):
                                    if len(g[u] & a[j]) != 1 or two(ind(g, E-{u})) is None:
                                        continue
                                    a2, E2, z = swap(g, a, E, j, u, 2)
                                    if two(ind(g, E2)) is None:
                                        continue
                                    if z not in A[j]:
                                        continue
                                    if u not in D and not any(u in T and all(g[t] & B == T-{t} for t in T)
                                                              for _, T in schedule):
                                        continue
                                    order2 = [(c, (T-{u}) | {z} if u in T else T) for c, T in order]
                                    if all((len(T) == 2 and max(T) in g[min(T)] and len(g[u] & B) == 1 and
                                            all(g[t] & A[i] == {c} for t in T))
                                           for c, T in order2 if z in T):
                                        test(a2, E2, order2)
                            for old, Z in endings.get((j, p), []):
                                if old in g[y]:
                                    continue
                                H = (a[j] & Z) | ((a[j] | Z)-A[j])
                                if len(H) == len(A[j])+1 and not any(g[t] & H for t in H):
                                    rest = two(ind(g, (B | A[j])-H))
                                    if rest is not None:
                                        c = export(g, A, j)
                                        c[j] = H-(A[j]-c[j])
                                        output(c+rest)
                            endings.setdefault((j, p), []).append((y, a[j]))
                            break
                        x, = g[p] & A[i]
                        t = next(k for k, (z, T) in enumerate(order) if z == x)
                        T = order[t][1]
                        need(T <= g[p] and max(T) in g[min(T)], "four clique")
                        v = min(T-g[y])
                        order[t] = (x, (T-{v}) | {p})
                    if alternatives:
                        break
                if alternatives:
                    break
            need(alternatives, "two-color gap")
            A, B, data = alternatives[0]
            stats["replay_gain"] += 1


    def one_checks(g, A, L, targets):
        if any(arc(g, L, Z) is not None for Z in A):
            c = A+[L]
            output(moved(g, c, len(A), tree(g, c)))
        for j in targets:
            for x in sorted(marks(g, A, j)):
                a = export(g, A, j, x)
                rest = two(ind(g, a[j] | L))
                if rest is not None:
                    a[j] = rest[0]
                    output(a+[rest[1]])


    def one(g, A, L):
        if len(A) == 2:
            one_checks(g, A, L, [1])
            # Try every specified shift and every interchange of the two small colors.
            for x in sorted(marks(g, A, 1)):
                a = moved(g, A, 1, {1: 0}) if x == arc(g, A[1], A[0]) else [A[0] | {x}, A[1]-{x}]
                one_checks(g, a[::-1], L, [1])
                for z in sorted(A[0]):
                    c = [(A[0]-{z}) | {x}, (A[1]-{x}) | {z}]
                    if all(not g[v] & Z for Z in c for v in Z):
                        one_checks(g, c, L, [1])
            raise RuntimeError("forbidden K33")
        t, _, i = choose(g, A)
        if len(leaves(t)) == 1:
            j = next(j for j in t if t[j] == 0)
            A = moved(g, A, j, t)
            A[0], A[j] = A[j], A[0]
            t = {x: (0 if y == j else y) for x, y in t.items()}
            t[j] = 0
            t, _, i = choose(g, A, t)
        F = leaves(t)
        H = [j for j in F if j != i]
        X = A[i]
        one_checks(g, A, L, F)
        # A path whose far end hits X only once removes a double.
        # Recompute the paths after each such switch. Only double ends
        # may be used in the subsequent simultaneous choice.
        while True:
            choices = {v: {x: None for x in sorted(g[v] & X)}
                       for v in sorted(L) if len(g[v] & X) == 2}
            single = None
            for j in H:
                for K in components(ind(g, A[j] | L)):
                    starts = sorted(K & L & choices.keys())
                    if not starts:
                        continue
                    v, = starts
                    ends = [w for w in sorted(K & A[j]) if len(g[w] & L) == 1]
                    need(len(ends) == 1 and len(K & L) == len(K & A[j]), "helper path")
                    w, = ends
                    hits = g[w] & X
                    need(1 <= len(hits) <= 2, "helper contacts")
                    if len(hits) == 1:
                        single = j, K
                        break
                    for x in sorted(hits):
                        choices[v].setdefault(x, (j, K, w))
                if single:
                    break
            if not single:
                break
            j, K = single
            A[j], L = A[j] ^ K, L ^ K
            stats["single_switch"] += 1
            one_checks(g, A, L, F)
        m = matching(choices)
        need(len(m) == len(choices), "missing representative")
        stats["one_matching"] += 1
        assigned = {}
        for x, v in sorted(m.items()):
            plan = choices[v][x]
            if plan is None:
                assigned[v] = x
                continue
            j, K, w = plan
            current = next(C for C in components(ind(g, A[j] | L)) if v in C)
            need(current == K and w in A[j] and v in L, "changed helper path")
            A[j] = A[j] ^ K
            L = L ^ K
            stats["contact_switch"] += 1
            assigned[w] = x
            # This also catches new branches or second long-class ends
            # before any further path is used.
            one_checks(g, A, L, F)
        need(set(assigned) == {v for v in L if len(g[v] & X) == 2}
             and all(x in g[v] for v, x in assigned.items()), "lost matching")
        raise Rejected("unresolved matched target")


    def phase(g, A, B, b):
        stats["b"+str(b)] += 1
        if b == 1:
            one(g, A, B)
        if b >= 3:
            while True:
                Q = next((C for C, _ in specials(ind(g, B), b)), None)
                if Q is None:
                    break
                i = leaves(tree(g, A))[0]
                v = min(Q)
                shore = g[v] & Q
                if len(union(g[w] & A[i] for w in shore)) == 1:
                    swap(g, A, B, i, min(shore), b)
                    raise RuntimeError("intact shore")
                A, B, _ = chain(g, A, B, i, v, b)
                stats["cleaned"] += 1
        if len(A) == 1:
            local(g, A, B, 0, b)
            raise RuntimeError("short count")
        t, P, i = choose(g, A)
        F = leaves(t)
        for j in F:
            local(g, A, B, j, b)
        need(len(F) >= b, "too few leaves")
        if len(A) == b+1:
            boundary(g, A, B, b)
        helpers = [j for j in F if j != i]
        if len(F) == b:
            O = set(t)-set(F)-{P}
            if any(arc(g, A[x], A[y]) is not None for x in F for y in O):
                helpers.append(P)
            else:
                path = set()
                j = P
                while j != -1:
                    path.add(j)
                    j = t[j]
                if path != O | {P}:
                    for j in F:
                        t[j] = P
                    t, P, i = choose(g, A, t)
                    helpers = [j for j in leaves(t) if j != i]
                else:
                    A = moved(g, A, P, t)
                    A[0], A[P] = A[P], A[0]
                    finish_after_shift(g, A, B, b)
                    helpers.append(P)
        need(len(helpers) >= b, "too few helpers")
        check_group(g, A, B, [i]+helpers, b)
        if b == 2:
            few(g, A, B, i, helpers)
        else:
            local(g, A, B, i, b)
            many(g, A, B, i, helpers, b)


    def repair(g, c):
        r, last = len(c), 0
        s = len(g)//r
        while True:
            validate(g, c, "near")
            c = sorted(c, key=len)
            t = tree(g, c)
            need(len(t) > last, "no access gain")
            if r-1 in t:
                stats["path"] += 1
                c = moved(g, c, r-1, t)
            else:
                last = len(t)
                try:
                    phase(g, [c[i] for i in t], union(c)-union(c[i] for i in t), r-last)
                    raise RuntimeError("incomplete phase")
                except ReturnState as step:
                    c = step.c
            if all(len(X) == s for X in c):
                validate(g, c)
                return c




    def solve_equal(g, r):
        admissible(g, r)
        need(len(g) % r == 0, "order")
        h, c = ind(g, set(g)), [set() for _ in range(r)]
        for i, x in enumerate(sorted(g)):
            h[x].clear()
            c[i % r].add(x)
        sequence = edges(g)
        for x, y in sequence:
            add(h, x, y)
            Z = next(Z for Z in c if x in Z)
            if y in Z:
                Z.remove(x)
                hole(h, c, x)
                if len(Z) < len(g)//r:
                    c = repair(h, c)
        validate(g, c)
        return c


    def solve(g, r):
        admissible(g, r)
        h = ind(g, set(g))
        if r >= len(g):
            return [{v} for v in sorted(g)]
        m = max(g)+1
        W = set(range(m, m+((-len(g)) % r)))
        for x in W:
            h[x] = W-{x}
        ans = [Z-W for Z in solve_equal(h, r)]
        validate(g, ans, "equitable")
        return ans


    def stress_load(b, wall):
        # Every leaf has exactly two movable vertices with very high B-degree.
        s = 5 if wall else (7 if b == 2 else 5)
        a, d = b+2-int(wall), s-2
        r = a+b
        g = graph(r*s)
        core = [list(range(i*d, (i+1)*d)) for i in range(a)]
        A = [set(row) for row in core]
        ptr = a*d
        for i in range(a):
            count = 1 if i == 0 else 2
            A[i].update(range(ptr, ptr+count))
            ptr += count
        B = list(range(ptr, r*s))
        for x in zip(*core):
            for u, v in complete(x):
                add(g, u, v)
        for j, v in enumerate(B):
            if wall:
                u = min(A[0]-set(core[0])) if j < r else core[0][(j-r) % d]
            else:
                u = min(A[0]-set(core[0])) if j < 2*b+1 else core[0][j % d]
            add(g, u, v)
        for i in range(1, a):
            p = (i-1)*d*(b-1) % len(B)
            order = B[p:]+B[:p]
            if not wall and b == 3 and i == 2:
                order[1], order[3] = order[3], order[1]
                add(g, B[6], B[7])
            for j, x in enumerate(order):
                if j < d*(b-1):
                    add(g, x, core[i][j % d])
                elif j < d*(b-1)+r:
                    for w in A[i]-set(core[i]):
                        add(g, x, w)
                else:
                    for k in (j % d, (j+1) % d):
                        add(g, x, core[i][k])
        c = A+[set(B[j::b]) for j in range(b)]
        admissible(g, r)
        validate(g, c, "near")
        need(len(tree(g, c)) == a, "wrong load fixture")
        stats["wall" if wall else "helpers"] += 1
        validate(g, repair(g, c))


    def random_cases():
        rng = Random(1921)
        counters = Counter()
        for r in range(3, 10):
            for it in range(75):
                n = r*rng.randint(2, 6)-rng.randrange(r)
                g = graph(n)
                pool = complete(g)
                rng.shuffle(pool)
                for x, y in pool:
                    if len(g[x]) < r and len(g[y]) < r:
                        add(g, x, y)
                if any(cl or r % 2 for _, cl in specials(g, r)):
                    continue
                solve(g, r)
                counters["dense"] += 1
            for b in range(1, r):
                for trial in range(10):
                    s = r+2
                    n = r*s
                    g = graph(n)
                    A = [set(range(s-1))]+[set(range(i*s-1, (i+1)*s-1)) for i in range(1, r-b)]
                    B = list(range((r-b)*s-1, n))
                    for row in A:
                        rng.shuffle(B)
                        for j, y in enumerate(B):
                            add(g, y, sorted(row)[j % len(row)])
                    c = A+[set(B[i::b]) for i in range(b)]
                    pool = complete(B)
                    rng.shuffle(pool)
                    for x, y in pool:
                        if len(g[x]) < r and len(g[y]) < r and not any(x in X and y in X for X in c):
                            add(g, x, y)
                    if not any(cl or r % 2 for _, cl in specials(g, r)):
                        admissible(g, r)
                        need(len(tree(g, c)) == r-b, "planted access")
                        validate(g, repair(g, c))
                        counters["planted_r"+str(r)] += 1
        return counters


    def pin_fixture():
        A = [{0, 1}, {2, 3, 4}, {5, 6, 7}, {8, 9, 10}]
        B = set(range(11, 18))
        g = graph(18, complete([2, 5, 11, 12]))
        for x in (2, 5):
            add(g, x, 0)
            add(g, x, 8)
        for u, v in [(2, 6), (11, 6), (12, 7), (13, 5)]:
            add(g, u, v)
        for x in sorted(B):
            add(g, x, x % 2)
            add(g, x, 8+x % 3)
            if x >= 13:
                add(g, x, 3)
                add(g, x, 4)
            if x >= 14:
                add(g, x, 6+x % 2)
        admissible(g, 6)
        validate(g, A+two(ind(g, B)), "near")
        need(len(tree(g, A)) == 4, "pin access")
        sched, C, D, Y = local(g, A, B, 1, 2)
        need(sched == [(2, {11, 12})] and len(Y) == 5, "pin prefix")
        a, E, p = swap(g, A, B, 2, 13, 2)
        need(two(ind(g, E)) is None and p == 5, "odd stop")
        replay_pin(g, A, 1, 2, a, B-{13}, p, sched, C, D)
        try:
            swap(g, a, E, 2, 11, 2)
        except ReturnState as ans:
            validate(g, ans.c)
            return
        raise RuntimeError("continuation missed")


    def vacancy_fixtures():
        # Two leaves reach the short class only through P. Vertex 19
        # loses its only contact either in P or on the route from P.
        for case in ("short", "full", "retained"):
            longer = case == "full"
            g = graph(35 if longer else 30)
            S, P, X, H, U, L = [set(range(i, j)) for i, j in
                                 ((0,4), (4,9), (9,14), (14,19), (19,24), (24,30))]
            add(g, 19, 4 if case == "short" else 5)
            for y in sorted(U | L):
                add(g, y, (y-19) % 4)
                if y != 19:
                    add(g, y, 5+(y-20) % 4)
            for i in range(10):
                add(g, 9+i, (i+11) % 4)
            for x in (9, 14):
                for j in range(3):
                    add(g, x+j, 5+j)
                    add(g, 24+j, x+j)
                    add(g, 24+j, x+(j+1) % 3)
                    add(g, 27+j, x+j)
                for y in sorted(U):
                    add(g, y, x+3)
                    add(g, y, x+4)
            for j in range(3):
                add(g, 9+j, 14+j)
            c = [S, P, X, H, U, L]
            if longer:
                # Force P -> Q -> S. After the shift, 19 still sees P,
                # but its only Q-neighbor, 30, has left for S.
                Q = set(range(30, 35))
                c.insert(1, Q)
                for x, y in zip(sorted(P), (0, 1, 2, 3, 1)):
                    add(g, x, y)
                for x in sorted(X | H):
                    add(g, x, 30+(x-9) % 5)
                for y in sorted(U | L):
                    add(g, y, 30 if y == 19 else 31+(y-20) % 4)
            admissible(g, len(c))
            validate(g, c, "near")
            before = stats.copy()
            out = repair(g, c)
            validate(g, out)
            for name in ("short", "full"):
                key = "shift_fill_"+name
                need(stats[key]-before[key] == int(name == case), "wrong vacancy exit")
            if case == "retained":
                need(stats["entered_few"] > before["entered_few"], "retained contacts")
            else:
                need(stats["entered_few"] == before["entered_few"], "late vacancy exit")
                # For the longer route, 4 moves back to P before 19 enters Q.
                target = Q-{30} if longer else P-{4}
                need((target | {19}) in out, "wrong payer or destination")
            stats["vacancy_fixtures"] += 1


    def shifted_star(b):
        # The b leaves point to P but not S. Only the first payer
        # sees the member of P that moves to S.
        s, r = b+2, 2*b+2
        g = graph(s*r)
        S, P = set(range(s-1)), set(range(s-1, 2*s-1))
        X = [list(range((i+2)*s-1,(i+3)*s-1)) for i in range(b)]
        B = list(range((2+b)*s-1,s*r))
        for j, y in enumerate(B+[w for row in X for w in row]):
            add(g, y, j%(s-1))
        for j, y in enumerate(B):
            add(g, y, s-1 if j == 0 else s+(j-1)%(s-1))
        # Each leaf has two movable members with 2b+1 payer contacts each.
        # The other b members have b-1 solo payers and two double contacts.
        for i, row in enumerate(X):
            for j, x in enumerate(row[:b]):
                add(g, x, s+j)
                for prev in X[:i]:
                    add(g, x, prev[j])
            for y in B[:2*b+1]:
                for x in row[-2:]:
                    add(g, y, x)
            for j, y in enumerate(B[2*b+1:]):
                add(g, y, row[j%b])
                if j >= b*(b-1):
                    add(g, y, row[(j+1)%b])
        c = [S, P]+[set(row) for row in X]+[set(B[j::b]) for j in range(b)]
        admissible(g, r)
        validate(g, c, "near")
        need(len(tree(g, c)) == b+2, "shifted star access")
        before = stats.copy()
        out = repair(g, c)
        validate(g, out)
        need(stats["shift_fill_short"] == before["shift_fill_short"]+1 and
             ((P-{min(P)}) | {B[0]}) in out, "shifted star fill")
        need(all(stats[k] == before[k] for k in ("entered_few", "entered_many")),
             "search after shift fill")
        stats["vacancy_fixtures"] += 1


    def specific():
        before = stats["vacancy_fixtures"]
        vacancy_fixtures()
        for b in range(2, 13):
            shifted_star(b)
        need(stats["vacancy_fixtures"] == before+14, "vacancy coverage")
        pin_fixture()
        for b in range(2, 7):
            s = b+2
            n = s*(b+1)
            S = set(range(b+1))
            D = set(range(n))-S
            g = graph(n)
            for x in sorted(D):
                add(g, x, x//(b+1)-1)
            for x, y in complete(range(b+1, 2*b+1)):
                add(g, x, y)
            rest = [set(range(b+1+i, n, b)) for i in range(b)]
            admissible(g, b+1)
            validate(g, repair(g, [S]+rest))
        S, B = set(range(9)), set(range(9, 40))
        g = graph(40, product(range(9, 12), range(12, 15)))
        add(g, 0, 9)
        for i in range(10, 40):
            add(g, i, 1+(i-10) % 8)
        rest = [set(range(9,12)), set(range(12,15)), set()]
        for x in range(15, 40):
            min(rest, key=len).add(x)
        admissible(g, 4)
        validate(g, repair(g, [S]+rest))
        g = graph(28)
        S, X, H, L = [set(range(i, j)) for i, j in ((0,6),(6,13),(13,20),(20,28))]
        for x in L:
            add(g, x, x % 6)
            for y in ([6, 7, x-5] if x < 24 else [13, 14, x-16]):
                add(g, x, y)
        for x in range(8,12):
            add(g, x, x+7)
            add(g, x, x % 6)
            add(g, x+7, (x+1) % 6)
        admissible(g, 4)
        validate(g, repair(g, [S, X, H, L]))
        for b in (2, 3, 4):
            h = graph(b+2, complete(range(b+2)))
            C, T, D = {0}, set(range(1, b+1)), set(range(1, b+1))
            if b == 2:
                need(not erase(h, C, D, set(), 0, T, b, [], 3), "coincident triple")
            else:
                h = graph(3*b+1, complete(range(b+1)))
                R = set(range(b+1, 3*b+1))
                for x, y in product(range(b+1,2*b+1), range(2*b+1,3*b+1)):
                    if (x, y) != (b+1, 2*b+1):
                        add(h, x, y)
                # Add a third port outside the nearly complete biclique.
                h[3*b+1] = set()
                add(h, 1, b+1)
                add(h, 2, 2*b+1)
                for x in [0]+list(range(3,b+1)):
                    add(h, x, 3*b+1)
                D |= R | {3*b+1}
                need(erase(h, C, D, set(), 0, T, b, []), "missing lift")
                need(not list(specials(ind(h, D), b)) and 3*b+1 in h[b+1], "bridge diversion")



    def solve_equal_from_rows(g_rows, vs_seq, r):
        vs_list = list(vs_seq)
        idx = {v: i for i, v in enumerate(vs_list)}
        g_dict = {i: set() for i in range(len(vs_list))}
        for i, v in enumerate(vs_list):
            for w in g_rows[v]:
                j = idx.get(w, -1)
                if j >= 0 and i < j:
                    add(g_dict, i, j)
        parts = solve_equal(g_dict, r)
        col = [-1] * len(g_rows)
        for c_id, block in enumerate(parts):
            for i in block:
                col[vs_list[i]] = c_id
        return col

    def one_matching_cases():
        # Each leaf has a surplus K_{2,t} and isolated matched edges.
        # At X take t=4 and one isolated vertex. No single export
        # balances a leaf with L. Alternating the extra contacts changes
        # whether switching a helper removes or replaces a double.
        for h in (1, 2, 3):
            for extra in (False, True):
                # The long class has 4 + 3h + (2h+2) vertices.
                r, s = h+3, 5*h+5
                n = r*s
                g = graph(n)
                S = set(range(s-1))
                L = set(range(n-s-1, n))
                parts = [set(range(s-1+i*s, s-1+(i+1)*s)) for i in range(h+1)]
                singles = []
                root_contacts = sorted(L)
                for i, U in enumerate(parts):
                    vs = sorted(U)
                    block = sorted(L)[:4] if not i else sorted(L)[3*i+1:3*i+4]
                    for u in vs[:2]:
                        for v in block:
                            add(g, u, v)
                    A = vs[3:] if not i else vs[2:]
                    singles.append(A)
                    for u, v in zip(A, sorted(L-set(block))):
                        add(g, u, v)
                        root_contacts.append(u)
                for idx, v in enumerate(root_contacts):
                    add(g, v, idx % len(S))
                for i, A in enumerate(singles):
                    for j, B in enumerate(singles[:i]):
                        for t in range(max(len(A), len(B))):
                            add(g, A[t % len(A)], B[(t+i-1) % len(B)])
                if extra:
                    # Every endpoint at a helper serving a
                    # target double sees X twice.
                    for i in range(1, h+1):
                        for t in range(4):
                            w = singles[i][t]
                            if len(g[w] & parts[0]) == 1:
                                goal = next(x for x in sorted(parts[0])
                                            if len(g[x]) < r and x not in g[w]
                                            and x not in sorted(parts[0])[:3])
                                add(g, w, goal)
                c = [S]+parts+[L]
                admissible(g, r)
                validate(g, c, "near")
                kind = "contact_switch" if extra else "single_switch"
                count = stats[kind]
                validate(g, repair(g, c))
                need(stats[kind] > count, "unreached path alternative")


    def run_suite():
        specific()
        one_matching_cases()
        for b in range(2, 7):
            for wall in (True, False):
                stress_load(b, wall)
        for b in (3, 5, 7):
            h = disjoint(bip(b - 1, b), bip(b, b), graph(1))
            validate(h, balance(h, b))
        ids = 0
        for b in range(3, 19):
            for k in range(2, 12):
                for d in range(b + 2, 2 * b + k + 1):
                    u = d - 2 * b
                    need(k * d * (d - b - 2) - b * (2 * b + k - d) * (d - b - 1) ==
                         b * k * (b - 3) + (2 * k + b) * (b - 1) * u + (k + b) * u * u,
                         "convex identity")
                    ids += 1
        rc = random_cases()
        for key in ("entered_many", "entered_few", "entered_replay_pin", "convex",
                    "cleaned", "deleted", "entered_boundary", "b1",
                    "contact_switch", "single_switch"):
            need(stats[key] > 0, "fixed_delta coverage " + key)
        rejected = []
        def chk(reason, fn):
            try:
                fn()
            except Rejected as err:
                need(str(err) == reason, "wrong fixed_delta rejection " + reason)
                rejected.append("fd_" + reason.replace(" ", "_"))
                return
            raise Rejected("fixed_delta control accepted " + reason)
        chk("clique", lambda: solve(graph(6, complete(range(6))), 5))
        chk("odd biclique", lambda: solve(bip(5, 5), 5))
        chk("degree", lambda: solve(bip(4, 6), 5))
        chk("order", lambda: solve_equal(graph(5), 4))
        chk("two balance", lambda: balance(bip(1, 3), 2))
        chk("port lift", lambda: lift([{3}, {4}, {5}], [0, 1, 2],
                                      [({0, 1, 2}, {x: {3} for x in range(3)})]))
        chk("recursive residue", lambda: balance(bip(3, 3), 3))
        return dict(random_and_planted=dict(rc), convex_identity=ids,
                    damaged_compensations=3, stats=dict(stats), controls=rejected)

    return solve_equal_from_rows, run_suite


fixed_delta_equal, fixed_delta_suite = _make_fixed_delta()


class OutOfDomain(Exception):
    """The exact decision was positive but the construction promise ended."""


def by_edges(g, vs, r):
    if r >= 5 and max(map(len, g)) > r:
        raise OutOfDomain
    if r >= 6:
        charge("fixed_delta_calls")
        return fixed_delta_equal(g, vs, r)
    order = list(vs)
    s, vs = len(vs)//r, set(vs)
    p = [set(order[i*s:(i+1)*s]) for i in range(r)]
    h = [[] for _ in g]
    for x, y in sorted(arcs(g)):
        add_edge(h, x, y)
        charge("insertions")
        if any(x in a and y in a for a in p):
            p = insert_hole(h, vs, p, x if len(h[x]) <= len(h[y]) else y)
            if any(len(a) != s for a in p):
                charge("near_repairs")
                charge("repair_area", len(vs)**(r-2))
                p = repair(h, p)
    return colors(g, p, vs)


def pair_base(g, vs, r):
    matrix = [mask(len(g), row) for row in g]

    def link(x, y):
        charge("pair_probes")
        return matrix[x][y]

    mate = [-1]*len(g)
    for _ in range(r):
        charge("pair_augmentations")
        left = [x for x in vs if mate[x] < 0]
        used = [x for x in vs if mate[x] >= 0]
        path = next(((x, y) for x, y in combinations(left, 2) if not link(x,y)), None)
        if not path:
            x, y = left[:2]
            path = next(((x, u, mate[u], y) for u in used if not link(x,u)
                         and not link(mate[u],y)), None)
            if not path:
                path = next(( (x, mate[u], u, v, mate[v], y) for u in used
                             if not link(x,mate[u]) for v in used
                             if v not in (u, mate[u]) and not link(u,v) and
                             not link(mate[v],y)), None)
        check(path, "short augmentation")
        charge("path_"+str(len(path)-1))
        for u, v in zip(path[::2], path[1::2]):
            mate[u], mate[v] = v, u
    return colors(g, [{x,mate[x]} for x in vs if x < mate[x]], vs)


def narrow(g, vs, r):
    x = next((v for v in vs if len(g[v]) == 2*r-2), -1)
    if x >= 0:
        a = sorted(g[x])
        flag = mask(len(g), a)
        edge = next(([v, min(y for y in g[v] if flag[y])] for v in a
                     if any(flag[y] for y in g[v])), None)
        if edge:
            q = [x]+edge+[v for v in a if v not in edge][:r-3]
            mark = mask(len(g), q)
            rest = [v for v in vs if not mark[v]]
            charge("high_direct")
            return induced(g, rest), rest, direct(g, q)
        image = list(range(len(g)))
        pairs = []
        for u, v in zip(a[::2], a[1::2]):
            image[v] = u
            pairs.append((u, v, [z for z in g[u] if z != x], [z for z in g[v] if z != x]))
        rest = [v for v in vs if v != x and image[v] == v]
        h = [[] for _ in g]
        # Duplicate suppression by inspecting the new representative's short list.
        for u, v in arcs(g):
            if x not in (u, v):
                if flag[v]:
                    u, v = v, u
                if not flag[u] or v not in h[image[u]]:
                    h[image[u]].append(image[v])
                    h[image[v]].append(image[u])
        charge("fold")
        return h, rest, ("fold", x, pairs)
    left, stamp = mask(len(g), vs), bytearray(len(g))
    for v in vs:
        q = through(g, v, r, left, stamp, True)
        if q:
            mark = mask(len(g), q)
            rest = [x for x in vs if not mark[x]]
            record = direct(g, q)
            h = induced(g, rest)
            if all(a for _, a in record):
                ports = sorted({a[0] for _, a in record})
                for y in ports[1:3]:
                    charge("port_attempts")
                    trial = [z[:] for z in h]
                    add_edge(trial, ports[0], y)
                    # Restrict the component scan to surviving identifiers.
                    plain, odd = classify(trial, r)
                    if plain is not None and not odd:
                        h = trial
                        break
                else:
                    raise Rejected("clique ports")
            record.sort(key=lambda p: -len(p[1]))
            charge("clique_lifts")
            return h, rest, record
    return None


def build(g, r):
    n = len(g)
    if n <= r:
        return list(range(n))
    N = n+(-n)%r
    h = [a[:] for a in g]+[[v for v in range(n, N) if v != x] for x in range(n, N)]
    vs = list(range(N))
    stack = []
    while True:
        charge("reduction_passes")
        charge("reduction_area", N*r*r)
        t = theta(h)
        check(len(vs)%r == 0 and t <= 2*r, "reduction")
        if len(vs) == r:
            f = [-1]*N
            for i, v in enumerate(vs):
                f[v] = i
            break
        if len(vs) == 2*r:
            f = pair_base(h, vs, r)
            break
        if t < 2*r:
            sub = strict(len(vs), arcs(compact(h, vs)), r)
            charge("strict_calls")
            charge("strict_area", len(vs)**2*r)
            f = [-1]*N
            for v, c in zip(vs, sub):
                f[v] = c
            break
        step = narrow(h, vs, r)
        if not step:
            small = by_edges(compact(h, vs), range(len(vs)), r)
            f = [-1]*N
            for v, c in zip(vs, small):
                f[v] = c
            break
        h, vs, rec = step
        stack.append(rec)
    for rec in reversed(stack):
        put_back(f, rec, r)
    validate(g, f[:n], r)
    return f[:n]


def exact(n, edges, r):
    edges = list(edges)
    if not decision(n, edges, r):
        return None
    if r >= n:
        return list(range(n))
    old = enter()
    g = rows(n, edges)
    ordinary, odd = classify(g, r)
    f = [-1]*n
    total = [0]*r
    try:
        for comp in ordinary:
            comp = sorted(comp)
            h = compact(g, comp)
            p = classes(build(h, r), r)
            # Stable two-size grouping, without comparison sorting.
            small = min(total)
            order = [i for i in range(r) if total[i] == small]+[
                i for i in range(r) if total[i] != small]
            high = max(map(len, p))
            p = [a for a in p if len(a) == high]+[a for a in p if len(a) != high]
            for i, a in zip(order, p):
                total[i] += len(a)
                for v in a:
                    f[comp[v]] = i
    except OutOfDomain:
        leave(old, "gap")
        raise
    if len(odd) == 1:
        if n%r == 0:
            vs = [v for a in ordinary for v in a]
            new = compensate(compact(g, vs), [f[v] for v in vs], r)
            check(new is not None, "nonrigid")
            total = [0]*r
            for v, i in zip(vs, new):
                f[v] = i
                total[i] += 1
        steps = [(total.index(max(total)), total.index(min(total)))]
    else:
        ring = [j%2 for j in range(len(odd))]
        if len(ring)%2:
            ring[-1] = 2
        steps = list(zip(ring, ring[1:]+ring[:1]))
    for (u, v), (i, j) in zip(odd, steps):
        charge("transfers")
        check(i != j, "transfer")
        f[u[0]] = i
        for x in v[:3]:
            f[x] = j
        z = u[1:]+v[3:]
        for c, x, y in zip((c for c in range(r) if c not in (i, j)), z[::2], z[1::2]):
            f[x] = f[y] = c
    validate(g, f, r)
    M = 2*n
    check(L["reduction_area"] <= M*M*r and L["strict_area"] <= M*M*r and
          L["repair_area"] <= 3*M**(min(r,5)-1), "construction areas")
    check(L["pair_probes"] <= 32*M*r*r and L["root_square"] <= 16*M*M*r
          and L["dense_tests"] <= 4*M*r and L["components"] <= 100*M*M,
          "reduction work")
    check(L["insertions"] <= 3*M and L["near_repairs"] <= L["insertions"] and
          L["circuit_mass"] <= M and L["bfs_slots"] <= 32*M*M and
          L["hole_steps"] <= 4*M*M and L["pair_augmentations"] <= M and
          L["port_attempts"] <= 2*M//r and L["reduction_passes"] <= 2*M and
          L["pairs"] <= 16*r*M*M and L["row"] <= 4096*M*M, "construction budget")
    leave(old, "exact_fixed_delta" if L["fixed_delta_calls"] else "exact"+str(min(r, 5)))
    return f
def partition_masks(n, r, universe):
    # In order of first occurrence, labels of a partition are 0, 1, ...
    # Each mask forbids exactly the pairs inside its classes.
    lo, rem = divmod(n, r)
    hi = lo + int(rem != 0)
    word, sizes = [0]*n, [0]*r
    masks = []

    def visit(v, used):
        if v == n:
            if min(sizes) >= lo:
                masks.append(sum(1 << j for j, (x, y) in enumerate(universe)
                                 if word[x] == word[y]))
            return
        for i in range(min(used+1, r)):
            if sizes[i] < hi:
                word[v] = i
                sizes[i] += 1
                visit(v+1, max(used, i+1))
                sizes[i] -= 1

    visit(0, 0)
    return masks


tests = Counter()


def small():
    for n in range(1, 7):
        universe = list(combinations(range(n), 2))
        oracle = {r: partition_masks(n, r, universe) for r in range(3, max(3, n+1)+1)}
        for bits in range(1 << len(universe)):
            e = [p for j, p in enumerate(universe) if bits & (1 << j)]
            g = rows(n, e)
            t = theta(g)
            tests["graphs"] += 1
            for k in range(t//2+1, n+2):
                f = strict(n, e, k)
                validate(g, f, k)
                tests["strict"] += 1
            for r in oracle:
                if t > 2*r:
                    continue
                good = any(b & bits == 0 for b in oracle[r])
                check(decision(n, e, r) == good, "oracle")
                f = exact(n, e, r)
                check((f is not None) == good, "construction")
                if good:
                    validate(g, f, r)
                tests["equality"] += 1
                tests["negative"] += int(not good)
                if good and n%r == 0:
                    near = compensate(g, f, r)
                    if n == r:
                        can = len(e) < n*(n-1)//2
                    else:
                        can = any(all(y not in g[x] for x, y in combinations(a, 2))
                                  and any(v not in g[u] for u,v in combinations(
                                      [z for z in range(6) if z not in a],2))
                                  for a in combinations(range(6), 3))
                    check((near is not None) == can, "near oracle")
                    tests["compensation_oracle"] += 1
            for r in range(3, n+1):
                if t > 2*r:
                    continue
                vs = list(range(n))
                for x in vs:
                    got = through(g, x, r, bytearray([1])*n, bytearray(n), True)
                    row = sorted(g[x])
                    target = []
                    if r-1 <= len(row) <= r+1:
                        for omit in combinations(row, len(row)-r+1):
                            a = [v for v in row if v not in omit]
                            if all(u in g[v] for u, v in combinations(a, 2)):
                                target = [x]+a
                                break
                    check(got == target, "omission order")
                    tests["root_clique_oracle"] += 1


def tight_reservation():
    old = enter()
    e = [(0,1),(0,2),(0,3)]
    i = 0
    for x in range(14):
        need = 4 if x == 0 else (3 if x < 4 else 2)
        for _ in range(need):
            e.append((x,14+i%16))
            i += 1
    g = rows(30,e)
    check(theta(g) == 11, "tight graph")
    cut = Cut(g,list(range(30)),6,5)
    for x in range(30):
        if cut.bit[x] != int(x<14):
            cut.flip(x)
    parts, side, t = cut.run()
    check(side < 0 and len(t) == L["reservations"] == 1, "tight charge")
    z = select(g,parts,6,5,t)
    check(len(z) == 5 and all(u not in g[v] for u,v in combinations(z,2)), "quota")
    for a,j in zip(parts,(3,2)):
        check(theta(induced(g,[u for u in a if u not in z])) < 2*j, "child degree")
    leave(old,"terminal_test")


def strict_stress():
    def run(n, e, k):
        f = strict(n, e, k)
        validate(rows(n, e), f, k)
        tests["strict_stress"] += 1
    for mode in ("clique", "critical", "backup", "group"):
        run(*double_stars(6, mode), 6)
    for k in range(2, 15):
        for i in range(1, k+1):
            run(*biclique(i, 2*k-1-i), k)
            run(2*k+i, list(combinations(range(k), 2)), k)
        pendant = (k+1, list(combinations(range(k), 2))+[(0, k)])
        for piece in (pendant, biclique(1, 2*k-2), biclique(k-1, k),
                      (k, list(combinations(range(k), 2)))):
            run(*union(*([piece]*12)), k)
    run(2048, [(3*i, 3*i+j) for i in range(650) for j in (1, 2)], 2)
    run(1024, [(i, (i+1)%1024) for i in range(1024)], 3)
    run(123, list(combinations(range(119), 2)), 119)
    run(3, [], 1 << 4096)
    rr = Random(1729)
    for _ in range(800):
        n = rr.randrange(10, 70)
        bound = rr.randrange(2, n)
        d, e = [0]*n, []
        for x, y in combinations(range(n), 2):
            if d[x] < bound+x%4 and d[y] < bound+y%4 and rr.randrange(2*n) < bound+3:
                e.append((x,y))
                d[x] += 1
                d[y] += 1
        run(n, e, theta(rows(n, e))//2+1)


def stress_equality():
    def run(graph, r, expected=True):
        n, e = graph
        check(decision(n, e, r) == expected, "decision stress")
        f = exact(n, e, r)
        check((f is not None) == expected, "construction stress")
        if expected:
            validate(rows(n, e), f, r)
        tests["equality_stress"] += 1
    run((5, [(0, 1), (1, 2)]), 1 << 1024)
    for r in range(3, 13):
        bad = biclique(1, 2*r-1)
        complete = list(combinations(range(r+1), 2))
        run((r+1, complete), r, False)
        run((r+1, complete[1:]), r)
        run((r+1, complete[2:]), r)
        run(biclique(1, 2*r-2), r)
        for i in range(1, r+1):
            h, e = biclique(i, 2*r-i)
            run((h, e), r, i%2 == 0)
            run((h, e[1:]), r)
            if i%2:
                run(union((h, e), bad), r, True)
        run(union(bad, (1, [])), r, True)
        run(union(bad, (r, list(combinations(range(r), 2)))), r, False)
        run(union(bad, (r, [])), r, True)
        run(union(bad, bad, bad), r, True)
        run(union(*([bad]*5)), r, True)
        for t, e in patterns(r):
            run(union(bad, (t, e)), r, False)
        # A full-degree star minus one leaf, with distinct second neighbors.
        star = [(0, v) for v in range(1, 2*r-1)]
        run((4*r-3, star+[(v, v+2*r-2) for v in range(1, 2*r-1)]), r)
        run((4*r-3, star+[(1, 2)]+[(v, v+2*r-2) for v in range(3, 2*r-1)]
              +[(2*r-1, 2*r), (2*r, 2*r+1)]), r)
        # A clique with a two-edge path attached at each vertex.
        clique = list(combinations(range(r), 2))
        run((3*r, clique+[(x, x+r) for x in range(r)]
              +[(x+r, x+2*r) for x in range(r)]), r)
        for size in (2*r+1, 4*r+1):
            rim = [(x, (x+1)%size) for x in range(size)]
            run((size+1, rim+[(x, size) for x in range(size)]), (size+3)//2)
    for t in range(4, 25):
        prism = [(x+i, (x+1)%t+i) for x in range(t) for i in (0, t)]
        prism += [(x, x+t) for x in range(t)]
        run((2*t, prism), 3)
        run(union((2*t, prism), biclique(3, 3)), 3, True)
    seed = Random(1312)
    for r in (3, 4):
        for j in range(300):
            n = seed.randrange(2*r+1, 10*r)
            seq = list(combinations(range(n), 2))
            seed.shuffle(seq)
            e, d = [], [0]*n
            caps = [r]*n
            if j%2:
                for v in range(n):
                    caps[v] = seed.choice((r-1, r-1, r, r+1))
            for u, v in seq:
                if d[u] < caps[u] and d[v] < caps[v] and caps[u]+caps[v] <= 2*r:
                    e.append((u, v))
                    d[u] += 1
                    d[v] += 1
            run((n, e), r, decision(n, e, r))
            tests["degree_five_inputs"] += int(r == 4 and max(d) == 5)
    for r in (6, 8, 16, 32, 64):
        piece = (r, list(combinations(range(r), 2)))
        chain = union(*([piece]*5))
        star = biclique(1, 2*r-1)
        run(union(star, chain), r, False)
        run(union(star, chain, (r, [])), r)
        dense = (r+1, list(combinations(range(r+1), 2))[1:])
        check(decision(*union(star, *([dense]*r)), r), "dense false rigidity")


def near_case(p, e):
    n = sum(map(len, p))
    g = rows(n, e)
    check(theta(g) <= 8 and max(map(len, g)) <= 5, "prefix bound")
    left, stamp = bytearray([1])*n, bytearray(n)
    if any(through(g, x, 4, left, stamp, True) for x in range(n)) or classify(g, 4)[1]:
        return False
    validate(g, colors(g, p), 4, True)
    ans = repair(g, [a.copy() for a in p])
    validate(g, colors(g, ans), 4)
    tests["near4"] += 1
    tests["near5degree"] += int(max(map(len, g)) == 5)
    return True


def four_tests():
    seed = Random(327)
    for access_size in (1, 2, 3):
        for it in range(1800):
            s = seed.randrange(5 if access_size == 1 else 3, 12)
            p = [set(range(s-1)), set(range(s-1, 2*s)), set(range(2*s, 3*s)), set(range(3*s, 4*s))]
            accessible = [0]+list(range(2, access_size+1))
            pay = set.union(*(p[i] for i in range(4) if i not in accessible))
            f = [next(i for i in range(4) if x in p[i]) for x in range(4*s)]
            d, e = [0]*(4*s), []
            for u in sorted(pay):
                for i in accessible:
                    row = [v for v in sorted(p[i]) if d[v] < 4]
                    v = seed.choice(row)
                    d[u] += 1
                    d[v] += 1
                    e.append(tuple(sorted((u, v))))
            pairs = [(u, v) for u, v in combinations(range(4*s), 2) if f[u] != f[v] and (u, v) not in e]
            seed.shuffle(pairs)
            for u, v in pairs:
                if max(d[u], d[v]) < 4+it%2 and seed.randrange(3):
                    d[u] += 1
                    d[v] += 1
                    if any(d[x]+d[y] > 8 for x, y in e+[(u,v)]):
                        d[u] -= 1
                        d[v] -= 1
                    else:
                        e.append((u,v))
            near_case(p, e)
    # A subcubic biclique amongst payers, with independent additional payers.
    p = [set(range(10)), set(range(10, 22)), set(range(22, 33)), set(range(33, 44))]
    e = [(x, y) for x in (10, 11, 12) for y in (22, 23, 24)]
    e += [(x, 10+x) for x in range(3)]+[(x, 22+x) for x in range(3)]
    e += [(3+j//4, x) for j, x in enumerate(list(range(13, 22))+list(range(25, 44)))]
    check(near_case(p, e), "cleaning exercise")

    # A donor with three adjacent solo pairs.
    p = [set(range(3)), set(range(3, 8)), set(range(8, 12)), set(range(12, 16))]
    e = [(x, 8+x) for x in range(3)]
    for x in range(3):
        u, v, w = 3+x, 12+x, [6, 7, 15][x]
        e.extend([(u, v), (u, 8+x), (v, 8+x), (w, 8+x), (w, 11),
                  (u, (x+1)%3), (v, (x+2)%3), (w, x)])
    check(near_case(p, e), "triangle exercise")

    # Three disjoint terminal paths requiring a simultaneous orientation.
    p = [set(range(4)), set(range(4, 10)), set(range(10, 15)), set(range(15, 20))]
    e = [(x, y) for x in (4, 5, 6) for y in (10, 11)]
    e += [(x, y) for x in (7, 8, 9) for y in (15, 16)]
    for i in range(3):
        e.extend([(4+i, 17+i), (7+i, 12+i), (12+i, 17+i), (12+i, 17+(i+1)%3)])
    e.extend([(i%4, x) for i, x in enumerate([4, 5, 6, 7, 8, 9, 12, 13, 14, 17, 18, 19])])
    check(near_case(p, e), "path matching exercise")
    e.remove((12,17))
    e.remove((1,17))
    e.remove((2,18))
    e.extend([(0,17),(1,18),(2,7)])
    check(near_case(p,e), "large end")
    # Two reserves in the full class, one in the short class.
    p = [{0,1}, {2,3,4}, {5,6,7,8}, {9,10,11}]
    e = [(x,y) for x in (2,3) for y in range(5,10)]
    e += [(0,y) for y in (5,6,7,8,10)]+[(1,y) for y in (4,9,10,11)]+[(4,10),(4,11)]
    check(near_case(p, e), "two cores")
    # A deficient matching in both directions, with a split last contact.
    p = [{0,1,2}, set(range(3,7)), set(range(7,11)), set(range(11,16))]
    e = [(x,y) for x in (3,4,7,8) for y in (11,12,13)]+[(i,11+i) for i in range(3)]
    e += [(14,5),(14,9),(14,0),(15,6),(15,10),(15,1),(5,9),(6,10),(5,2),(6,2),(9,0),(10,1)]
    check(near_case(p, e), "split last contact")
def cleaning_chain():
    # One K3,3 followed by eight K3,2 blocks. Each departing short vertex
    # completes the next block on its three-vertex shore. Stars fill the classes.
    core = 6+8*5
    s = 3*core+5
    start = s-1
    vs = set(range(4*s))
    parts = [set(range(start)), set(), set(), set()]
    edges = [(x, start+x) for x in range(core)]
    i = 0
    for j in range(9):
        size = 6 if j == 0 else 5
        a = range(start+i, start+i+3)
        b = range(start+i+3, start+i+size)
        parts[1].update(a)
        parts[2].update(b)
        edges.extend(product(a, b))
        if j:
            edges.extend((previous, x) for x in a)
        previous = i+3 if j else i
        i += size
    for i, x in enumerate(range(start+core, 4*s)):
        edges.append((core+i//4, x))
        k = 1 if len(parts[1]) < s+1 else (2 if len(parts[2]) < s else 3)
        parts[k].add(x)
    check(near_case(parts, edges), "cleaning chain")


def star_tests():
    # D=0..14, X=15..21, S=22..27. Leaf 1 exchanges with 15.
    p = [set(range(22,28)), set(range(15,22)), {0,4,6,7,8,9,10,11}, {1,2,3,5,12,13,14}]
    e = [(0,j) for j in (1,2,3,16,22)]+[(4,5),(15,1),(15,4),(15,5),(15,23)]
    e += [(4,17),(5,18),(2,19),(3,20),(1,23),(2,23),(3,23),(4,24),(5,24)]
    e += [(i, 25+(i-6)//3) for i in range(6,15)]
    e += [(i, 16+(i-6)//2) for i in range(6,15)]
    check(near_case(p, e), "odd piece")
    # Two previously isolated leaves see both 15 and another member of X.
    e.remove((4,5))
    e.remove((15,5))
    e += [(4,6),(4,7)]
    # 4 would be large, so all neighbors, including 15, are low.
    for side in p[2:]:
        side.symmetric_difference_update({6,7,12,13})
    check(near_case(p, e), "star piece")


def comp_tests():
    def one(r, f, e):
        g = rows(len(f), e)
        y = compensate(g, f, r)
        check(y is not None, "nonrigid input")
        validate(g, y, r, True)
        tests["direct_near"] += 1

    e = [(x+i, (x+1)%6+i) for i in (0,6) for x in range(6)]+[(x,x+6) for x in range(6)]
    one(3, [x%3 if x < 6 else (x-1)%3 for x in range(12)], e)
    one(4, list(map(int,"0123102301231023")), [(i,(i+j)%16) for i in range(16) for j in (1,2)])
    e = [(2*j, 2*j+1) for j in range(10)]
    e += [(2*j+a, 2*((j+1)%10)+b) for j in range(10) for a in (0,1) for b in (0,1)]
    one(5, [(x//2-2*(x%2))%5 for x in range(20)], e)
    # A quadratic scan family. Every clique is peeled before the free triple.
    for t in (4,32,128):
        m = 3*(t+1)
        e = [(3*j+a,3*j+b) for j in range(t) for a,b in combinations(range(3),2)]
        before = totals["compensate"]["stage_area"]
        one(3,[i%3 for i in range(m)],e)
        check(totals["compensate"]["stage_area"]-before == m*m, "stage lower family")
    for r in (6, 7, 12, 24):
        f, e, ids = [], [], {}
        for i in range(r):
            for j in range(2):
                base = len(f)
                for k in range(r):
                    if i != k:
                        ids[i,j,k] = len(f)
                        f.append(k)
                e.extend(combinations(range(base,len(f)),2))
        for i, j in combinations(range(r), 2):
            e.extend((ids[i,u,j],ids[j,v,i]) for u in range(2) for v in range(2))
        one(r, f, e)
        e = list(combinations(range(r),2))+list(combinations(range(r,2*r),2))[1:]
        e.extend((i, r+(i+1)%r) for i in range(r))
        one(r, list(range(r))*2, e)
    cases = [("port_free", [(6,9)]), ("port_even", [(3,6)]), ("port_odd", [(3,6),(6,10)]),
             ("port_drop", [(3,6),(4,6)]), ("branch_even", [(3,6),(6,10),(10,11),(10,13)]),
             ("branch_odd", [(3,6),(6,10),(6,12)])]
    for name, extra in cases:
        e = [(0,1),(0,2),(1,2),(0,3),(1,4),(2,5),(3,5),(4,8),
             (5,7),(7,9),(14,12),(12,8),(8,11),(14,13)]+extra
        if name != "port_drop":
            e.append((4,7))
        if name != "branch_even":
            e += [(9,10),(10,14)]
        one(3, list(map(int, "120002112201012")), e)


def five_three_payers(g, s, x, d):
    while True:
        bad = next((q for v in d for q in [bad_piece(g, d, v, 3)] if q), None)
        if bad is None:
            break
        charge("five_cleans")
        result, progress = clean_epoch(g, x, d, s, bad, True)
        if result:
            return result
        check(progress, "five clean")
    h = [a[:] for a in g]
    marks = {z for z in x if not nb(h, z, s)}
    rec = []
    while True:
        out = gap(h, d, x)
        if out >= 0:
            result = [s|{next(iter(marks))}, x-{next(iter(marks))}|{out}]+balance_payers(h,d-{out},3)
            break
        picked = None
        for c in x:
            solo = [u for u in nb(h, c, d) if len(nb(h, u, x)) == 1]
            if (c in marks and solo) or len(solo) >= 3:
                picked = c, solo
                break
        check(picked, "three-payer surplus")
        c, solo = picked
        if c in marks:
            result = solo_finish(h, x, d, s, c, solo[0], -1, 3)
            break
        pair = [(v, w) for v in solo for w in solo if v != w and v not in h[w]]
        if pair:
            v, w = max(pair, key=lambda e: len(nb(h, e[1], d)))
            if len(nb(h, w, d)) == 3:
                result = solo_finish(h, x, d, s, c, v, w, 3)
                common = w
                break
            z = next(iter(marks))
            result = [s|{z}, x-{z,c}|{v,w}]+balance_payers(h,d-{v,w}|{c},3)
            break
        q = [c]+solo
        check(len(q) == 4, "local four-clique")
        ports = [next((u for u in nb(h, z, d) if u not in q), -1) for z in q]
        rec.append((q, ports))
        charge("five_deletions")
        x.remove(c)
        d.difference_update(solo)
        for z in q:
            for y in h[z]:
                h[y].remove(z)
            h[z] = []
        if -1 not in ports:
            for u, v in combinations(ports[1:], 2):
                if u == v:
                    continue
                tmp = [a[:] for a in h]
                add_edge(tmp, u, v)
                a, b = classify(compact(tmp, list(d)), 3)
                if a is not None and not b:
                    h = tmp
                    break
            else:
                raise Rejected("local ports")
    near = any(len(a) != len(result[1]) for a in result[1:])
    for q, ports in reversed(rec):
        target = result[1:]
        lists = [[i for i in range(4) if z not in target[i]
                  and not (near and i == 0 and z == common)] for z in ports]
        give = distinct(lists)[0]
        check(give is not None, "common lift")
        if near:
            charge("common_lift")
        for u, i in zip(q, give):
            target[i].add(u)
    if near:
        check(not nb(g,common,result[1]), "extra move")
    return result


def direct_three(g, s, x, y):
    if gap(g, x, s) < 0:
        x, y = y, x
    if gap(g, y, s) < 0:
        v = gap(g, x, s)
        s, x = x-{v}, s|{v}
    return s, x, y


def five_two_payers(g, s, x, y, d):
    s, x, y = direct_three(g, s, x, y)
    potential = [s, x, y]
    # After shifting the short class a payer may miss the new short class.
    for a in (s, x, y):
        u = gap(g, d, a)
        if u >= 0:
            p = balance_payers(g, d-{u}, 2)
            if a is not s:
                v = gap(g, a, s)
                a.remove(v)
                s.add(v)
            a.add(u)
            return potential+p

    def scan(s, x, y, core):
        h = [a[:] for a in g]
        w = {i for i in s|x|y if len(nb(h, i, d)) == 5} if core else set()
        c, b, f = x-w, y-w, s-w
        sizes = [len(x)-len(c), len(y)-len(b), len(s)+1-len(f)]
        isolated = set()
        a = d.copy()
        if core:
            check(min(sizes) >= 2, "five reserves")
            charge("five_reserves")
            for u in d:
                for j, v in enumerate((c,b,f)):
                    if nb(h, u, v):
                        continue
                    ok = [t for t in w if t not in g[u]]
                    if len(ok) >= sizes[j]-1:
                        parts = [c,b,f]
                        extra = set(ok[:sizes[j]-1])
                        parts[j].update(extra|{u})
                        left = list(w-extra)
                        for i in range(3):
                            if i != j:
                                parts[i].update(left[:sizes[i]])
                                del left[:sizes[i]]
                        return parts+balance_payers(h, a-{u}, 2)
                    isolated.add(u)
        marked = {v for v in c if (len(nb(h, v, a)) > 3 if core else
                                  (not nb(h, v, b) or not nb(h, v, f)))}
        hist = []

        def finish(new, pay, mark=None):
            other, short = b.copy(), f.copy()
            if mark is None and not core:
                mark = next(iter(marked))
            if mark is not None:
                new.remove(mark)
                if not nb(g, mark, f):
                    short.add(mark)
                else:
                    if not core:
                        u = gap(g, other, f)
                        other.remove(u)
                        short.add(u)
                    other.add(mark)
            if core:
                need = len(c)+sizes[0]-len(new)
                more = set([i for i in w if not nb(h, i, new)][:need])
                check(len(more) == need, "five bars")
                new.update(more)
                rem = list(w-more)
                j = len(y)-len(other)
                other.update(rem[:j])
                short.update(rem[j:])
            for row, ports in reversed(hist):
                colors0 = [new]+pay
                lists = [[i for i, group in enumerate(colors0) if z not in group] for z in ports]
                give = distinct(lists)[0]
                check(give is not None, "five triangle")
                for z, i in zip(row, give):
                    colors0[i].add(z)
            return [short, new, other]+pay

        while True:
            u = gap(h, a-isolated, c)
            if u >= 0:
                return finish(c|{u}, balance_payers(h,a-{u},2))
            for v in c:
                solo = [u for u in nb(h,v,a) if len(nb(h,u,c)) == 1]
                if v in marked and solo:
                    return finish(c|{solo[0]}, balance_payers(h,a-{solo[0]},2), v)
                if v not in marked and len(solo) >= 2 and len(nb(h,v,a)) == 3:
                    break
            else:
                check(not core and sum(len(nb(g,i,d)) == 5 for i in x) >= 2, "five count")
                return None
            pair = next(((u,z) for u,z in combinations(solo,2) if u in h[z]), None)
            if pair is None:
                for u,z in combinations(solo,2):
                    pay = halves(h,a-{u,z}|{v})
                    if pay:
                        return finish(c-{v}|{u,z}, pay)
                raise Rejected("five pair")
            u,z = pair
            row = [v,u,z]
            ports = [next((j for j in nb(h,i,a|w) if j not in row), -1) for i in row]
            hist.append((row,ports))
            charge("five_deletions")
            c.remove(v)
            a.remove(u)
            a.remove(z)
            for i in row:
                for j in h[i]:
                    h[j].remove(i)
                h[i] = []
            _, j, k = ports
            if j in a and k in a:
                add_edge(h,j,k)
            elif -1 not in ports:
                add_edge(h,ports[0],j if j in w else k)
    for u, v in ((x,y),(y,x)):
        ans = scan(s,u,v,False)
        if ans:
            return ans
    z = next(u for u in x if len(nb(g,u,d)) == 5)
    ans = scan(x-{z},s|{z},y,False)
    if ans:
        return ans
    return scan(s,x,y,True)


def five_last(g, ac, b):
    # Make at least two donors direct. The only indirect donor,
    # if any, is the target. Its parent is fixed.
    s = ac[0]
    directs = [i for i in (1,2,3) if gap(g,ac[i],s) >= 0]
    if len(directs) == 1:
        i = directs[0]
        v = gap(g,ac[i],s)
        ac[i], ac[0] = s|{v}, ac[i]-{v}
        s = ac[0]
    other = [i for i in (1,2,3) if gap(g,ac[i],s) < 0]
    check(len(other) <= 1, "five donors")
    target = other[0] if other else 1
    parent = next(i for i in (1,2,3) if i != target and gap(g,ac[target],ac[i]) >= 0) if other else 0
    helpers = [i for i in (1,2,3) if i not in (target,parent)]
    x = ac[target]

    def inspect(index):
        charge("five_paths")
        for i in range(4):
            v = gap(g,b,ac[i])
            if v >= 0:
                ans, _ = access(g, ac+[b])
                check(ans, "direct five")
                return ans, None
        t = ac[index]
        exits = {}
        for j in range(4):
            if j != index:
                u = gap(g, t, ac[j])
                if u >= 0:
                    exits[u] = j
        seen = bytearray(len(g))
        paths = {}
        for v in b:
            if len(nb(g,v,t)) != 1:
                continue
            u, prev, row = v, -1, []
            while True:
                check(not seen[u], "five walk")
                seen[u] = 1
                if u in t:
                    j = next((j for j in range(4) if j != index and not nb(g,u,ac[j])), -1)
                    if j >= 0:
                        move = u, j
                        break
                row.append(u)
                nxt = [z for z in nb(g,u,t if u in b else b) if z != prev]
                check(len(nxt) <= 1, "five branch")
                if not nxt:
                    move = next(iter(exits.items())) if u in b else None
                    break
                prev,u = u,nxt[0]
            if move:
                u,j = move
                # Route through a direct donor, possibly via the target's parent.
                while j:
                    v = gap(g, ac[j], ac[0])
                    k = 0
                    if v < 0:
                        k = parent
                        v = gap(g,ac[j],ac[k])
                    ac[j].add(u)
                    t.remove(u)
                    t,u,j = ac[j],v,k
                ac[0].add(u)
                t.remove(u)
                ac[index].symmetric_difference_update(row)
                b.symmetric_difference_update(row)
                return ac+[b], None
            paths[v] = row
        return None, paths

    while True:
        ans, _ = inspect(target)
        if ans:
            return ans
        starts = [v for v in b if len(nb(g,v,x)) == 2]
        lists = [nb(g,v,x) for v in starts]
        plans = [[] for _ in starts]
        for i in helpers:
            ans, paths = inspect(i)
            if ans:
                return ans
            for j,v in enumerate(starts):
                path = paths[v]
                row = nb(g,path[-1],x)
                if len(row) == 1:
                    ac[i].symmetric_difference_update(path)
                    b.symmetric_difference_update(path)
                    charge("five_decrease")
                    break
                lists[j].extend(row)
                plans[j].append((i,path))
            else:
                continue
            break
        else:
            break
    match, _ = distinct(lists)
    check(match is not None, "five Hall")
    charge("five_match")
    for j,u in enumerate(match):
        if u in g[starts[j]]:
            continue
        i,path = next((i,seq) for i,seq in plans[j] if u in g[seq[-1]])
        ans, current = inspect(i)
        if ans:
            return ans
        check(current[starts[j]] == path, "path persistence")
        ac[i].symmetric_difference_update(path)
        b.symmetric_difference_update(path)
    ans, _ = inspect(target)
    check(ans, "represented excess")
    return ans


def repair_five(g, order, a):
    s, d = order[0], set().union(*order[a:])
    if a == 1:
        for c in s:
            solo = [v for v in nb(g,c,d) if len(nb(g,v,s)) == 1]
            for v,w in combinations(solo,2):
                if w not in g[v]:
                    return solo_finish(g,s,d,None,c,v,w,4)
        raise Rejected("five short")
    if a == 2:
        return five_three_payers(g,s,order[1],d)
    if a == 3:
        return five_two_payers(g,s,order[1],order[2],d)
    return five_last(g,order[:4],d)


def five_tests():
    rng = Random(817)
    for a in range(1,5):
        for _ in range(600):
            s = rng.randrange(6,13)
            n = s*5
            p = [set(range(s-1)),set(range(s-1,2*s))]+[
                set(range(i*s,(i+1)*s)) for i in range(2,5)]
            f = [j for j, block in enumerate(p) for v in block]
            e, deg = [], [0]*n
            d = set().union(*([p[1]]+p[a+1:]))
            for t in [p[0]]+p[2:a+1]:
                for y in sorted(d):
                    v = rng.choice([v for v in sorted(t) if deg[v] < 5])
                    deg[v] += 1
                    deg[y] += 1
                    e.append((min(v,y),max(v,y)))
            pairs = [(i,j) for i,j in combinations(range(n),2) if f[i] != f[j] and (i,j) not in e]
            rng.shuffle(pairs)
            for i,j in pairs:
                if deg[i] < 5 and deg[j] < 5 and rng.randrange(3):
                    e.append((i,j))
                    deg[i] += 1
                    deg[j] += 1
            g = rows(n, e)
            left, stamp = bytearray([1])*n, bytearray(n)
            if any(through(g, v, 5, left, stamp, True) for v in range(n)) or classify(g,5)[1]:
                continue
            validate(g, colors(g,p), 5, True)
            ans = repair(g, p)
            validate(g, colors(g,ans), 5)
            tests["five_near"] += 1
    for _ in range(120):
        n = rng.randrange(11,46)
        pairs = list(combinations(range(n),2))
        rng.shuffle(pairs)
        d,e = [0]*n,[]
        for u,v in pairs:
            if d[u] < 5 and d[v] < 5:
                e.append((u,v))
                d[u] += 1
                d[v] += 1
        f = exact(n,e,5)
        if f is not None:
            validate(rows(n,e), f, 5)
        tests["five_construction"] += 1


def five_special():
    def run(p, e):
        n = sum(map(len, p))
        g = rows(n, e)
        left, stamp = bytearray([1])*n, bytearray(n)
        check(max(map(len,g)) <= 5 and not any(through(g, i, 5, left, stamp, True)
              for i in range(n)) and not classify(g,5)[1], "five domain")
        validate(g, colors(g,p), 5, True)
        ans = repair(g, p)
        validate(g, colors(g,ans), 5)
        tests["five_special"] += 1
    # One local K4 deletion. Payer 22 loses and regains an edge,
    # then its solo move has to survive restoration of this K4.
    p = [set(range(8,15)),set(range(8))]+[
        {15+i for i in range(25) if i%3==j} for j in range(3)]
    e = [(0,8),(1,9)]+[(15+i,8+i%7) for i in range(25)]
    e += [(0,15+i) for i in range(4)]+[(1,15+i) for i in [6,7,10]]
    e += [(2+i//4,15+u) for i,u in enumerate(t for t in range(3,25) if t not in [6,7,10])]
    e += [(15+u,15+w) for u,w in [(0,1),(0,2),(1,2),(0,7),(1,8),(2,9),(7,11),(7,12)]]
    run(p,e)
    # A K33 departure closes a K4, which must itself be opened.
    e = [(u,v) for u in range(3) for v in range(3,6)]+[(6,7),(6,8),(7,8)]
    e += [(i,37+i) for i in range(9)]+[(37,j) for j in (6,7,8)]+[(37,59)]
    e += [(i,49+i//4) for i in range(37)]+[(i,38+(i-9)//4) for i in range(9,37)]
    run([set(range(49,60)),set(range(37,49)), {0,1,2,6}|set(range(9,18)),
         {3,4,5,7}|set(range(18,26)), {8}|set(range(26,37))], e)
    # Five free vertices, a deficient common shore.
    e = [(i,j) for i in range(4) for j in (7,8,9,10,11)]
    e += [(4,j) for j in (7,8,9,10,14)]+[(5,11)]+[(u,v) for u in (5,6) for v in (12,13,14)]
    e += [(12,13),(13,14),(12,14)]
    run([{11,14},{7,8,12},{9,10,13},{0,1,2,3},{4,5,6}], e)
    # Three different double contacts. The other contacts give balanced paths.
    e = []
    for j in range(3):
        start = 9+8*j
        others = [v for v in range(9) if v//3 != j]
        e += [(v,u) for v in range(3*j,3*j+3) for u in (start,start+1)]
        e += [(v,start+i+2) for i,v in enumerate(others)]
    for t in range(6):
        e += list(combinations([11+t,19+t,27+t],2))
    e += [(v,33+i%7) for i,v in enumerate(list(range(9))+[11+8*j+i for j in range(3) for i in range(6)])]
    run([set(range(33,40)),set(range(9,17)),set(range(17,25)),set(range(25,33)),set(range(9))], e)
    for i,j in combinations(range(3),2):
        for k in range(3):
            u = 11+8*i+3*(j-int(j>i))+k
            v = 11+8*j+3*i+(k+1)%3
            if (u,v) in e:
                v = 11+8*j+3*i+(k+2)%3
            e.append((u,v))
    run([set(range(33,40)),set(range(9,17)),set(range(17,25)),set(range(25,33)),set(range(9))], e)


def exhaustive_prefixes():
    g = rows(12,[(i//3,3+i) for i in range(9)])
    q = [set(range(3)),set(range(3,8)),set(range(8,12))]
    validate(g, colors(g, repair(g,q)),3)
    tests["three_short"] += 1
    # Eight vertices, S={0}, two full classes, surplus {5,6,7}.
    # If only S is accessible its degree would be seven.
    p = [{0},{1,2},{3,4},{5,6,7}]
    for a in (2,3):
        pay = list(range(3 if a == 2 else 5,8))
        mandatory = [(0,v) for v in pay]
        options = [((1,), (2,), (1,2)) for _ in pay]
        if a == 3:
            options += [((3,), (4,), (3,4)) for _ in pay]
            other = [(0,j) for j in range(1,5)]+list(product((1,2),(3,4)))
        else:
            other = list(product((3,4),(5,6,7)))
        for hits in product(*options):
            e0 = mandatory+[(y,pay[i%len(pay)]) for i,row in enumerate(hits) for y in row]
            for mask0 in range(1 << len(other)):
                e = e0+[edge for i,edge in enumerate(other) if mask0 & (1 << i)]
                deg = [0]*8
                for u,v in e:
                    deg[u] += 1
                    deg[v] += 1
                if max(deg)>5 or any(deg[u]+deg[v]>8 for u,v in e):
                    continue
                if a == 3:
                    # Both full classes have a route to the vacancy.
                    direct = [any((0,v) not in e for v in row) for row in p[1:3]]
                    if not any(direct):
                        continue
                    if not all(direct):
                        i = 1 if not direct[0] else 2
                        if not any(all((min(u,v),max(u,v)) not in e for v in p[3-i]) for u in p[i]):
                            continue
                if near_case(p, e):
                    tests["eight_access_"+str(a)] += 1
    # The three-color cases on six vertices. Enumerate all cross-edge masks.
    p = [{0},{1,2},{3,4,5}]
    candidates = [(x,y) for i,u in enumerate(p) for v in p[i+1:] for x in u for y in v]
    for m in range(1 << len(candidates)):
        e = [edge for i,edge in enumerate(candidates) if m & (1 << i)]
        g = rows(6,e)
        if (max(map(len,g)) > 3 or classify(g,3)[1] or
                any(z in g[y] for v in range(6) for y,z in combinations(g[v],2))):
            continue
        validate(g, colors(g,repair(g,[u.copy() for u in p])),3)
        tests["near3_exhaustive"] += 1


def template_profile(g,r):
    # Exact class-size possibilities via independent masks on at most 12 vertices.
    full = (1 << len(g))-1
    ind = [0]
    for x,row in enumerate(g):
        a = sum(1 << v for v in row)
        ind += [w+(1 << x) for w in ind if not w & a]
    possible = {0}
    for _ in range(r-1):
        possible = {u|v for u in possible for v in ind if not u & v}
    return {bin(w).count("1") for w in ind if full-w in possible}


def perturb():
    for r in range(3,6):
        for n,e in patterns(r):
            g = rows(n,e)
            check(template_profile(g,r) == {n//r}, "template profile")
            tests["templates"] += 1
            for j in range(len(e)):
                sub = e[:j]+e[j+1:]
                want = template_profile(rows(n,sub), r) == {n//r}
                check(rigid(rows(n,sub),list(range(n)),r) == want, "perturb")
                check(decision(*union(biclique(1,2*r-1),(n,sub)),r) == (not want), "transfer test")
                tests["rigid_deletion" if want else "flexible_deletion"] += 1
                f = exact(n,sub,r)
                ans = compensate(rows(n,sub),f,r)
                check((ans is None)==want, "perturb near")


def factor(n, e, k):
    check(n > 0 and 0 < k <= n and n%k == 0, "factor size")
    g = rows(n,e)
    matrix = [mask(n,a) for a in g]
    inv = []
    probes = 0
    for x,y in combinations(range(n),2):
        probes += 1
        if not matrix[x][y]:
            inv.append((x,y))
    tests["complement_pairs"] += probes
    check(probes == n*(n-1)//2, "complement work")
    part = classes(strict(n,inv,k),k)
    check(all(len(a)*k == n and all(matrix[x][y] for x,y in combinations(a,2))
              for a in part), "factor")
    return part


def insertion_test():
    # The first five vertices have class sizes 2,3. Insert the last leaf.
    e = [(0,2),(0,3),(1,4),(1,5)]
    g = rows(6,e)
    validate(rows(5,e[:-1]), [0,0,1,1,1], 2)
    ans, order = access(g,[{0,1},{2,3,4,5}])
    check(ans is None and len(order)==2 and theta(g)==3, "single path barrier")
    validate(g,strict(6,e,2),2)
    # Test vertex insertion and path repair on all tight two-color prefixes.
    for bits in range(1 << 9):
        edges = [(x,y) for i,(x,y) in enumerate(product(range(3),range(3,6))) if bits & (1 << i)]
        g = rows(6,edges)
        if theta(g) > 3:
            continue
        # Restrict the initial partition to each possible deficit and check proper insertion.
        for u in range(6):
            for a in combinations([v for v in range(6) if v != u],2):
                s = set(a)
                b = set(range(6))-s
                if any((v in s)==(w in s) for v,w in edges):
                    continue
                ans,_ = access(g,[s,b])
                tests["insert_blocked" if ans is None else "insert_path"] += 1
                if ans is not None:
                    validate(g,colors(g,ans),2)
                else:
                    validate(g,strict(6,edges,2),2)


def controls():
    global L
    def reject(label, reason, fun, *args):
        global L
        old = L
        try:
            fun(*args)
        except Rejected as error:
            check(str(error)==reason, label)
            negative.append(label)
        else:
            raise RuntimeError(label)
        finally:
            L = old
    reject("strict_one", "strict Ore", strict,2,[(0,1)],1)
    reject("equals_strict_threshold", "strict Ore", strict,*biclique(1,5),3)
    reject("exceeds_equality", "equality Ore", decision,*biclique(1,6),3)
    reject("self_loop","edge",strict,4,[(0,0)],2)
    reject("reverse_duplicate","duplicate",decision,5,[(0,1),(1,0)],3)
    reject("outside","edge",decision,3,[(0,3)],4)
    reject("boolean","parameters",strict,3,[],True)
    reject("two_colors","palette",decision,6,[],2)
    reject("edge_conflict","conflict",validate,rows(3,[(0,1)]),[0,0,1],2)
    reject("omitted_label","equity",validate,rows(4,[]),[0,0,0,0],2)
    reject("unequal","equity",validate,rows(6,[]),[0,1,1,1,2,2],3)
    reject("near_equal","near",validate,rows(6,[]),[0,0,1,1,2,2],3,True)
    reject("illegal_compensation","compensation",compensate,rows(7,[]),[0]*7,3)
    reject("wrong_partition","overlap",colors,rows(2,[]),[{0},{0}])
    reject("saturated_neighborhood","uncolorable neighborhood",rigid,
           rows(12,list(combinations(range(4),2))+list(combinations(range(4,8),2))+list(combinations(range(8,12),2))),list(range(12)),3)
    bad = rows(6,list(combinations(range(4),2))+[(4,5)])
    reject("false_rigid_domain","uncolorable neighborhood",through,bad,0,3,bytearray([1])*6,bytearray(6))
    old = enter()
    for key,val,reason in (("nodes",13,"tree"), ("final_edges",37,"edge charge"),
                           ("full_shifts",1,"round split"),("short_rounds",433,"round split"),
                           ("dirty_pops",6000,"queue"), ("private_tests",1,"buckets")):
        L.clear()
        L[key] = val
        reject("corrupt_"+key,reason,strict_budget,6,2)
    L = old
    check(not decision(*biclique(3,5),4), "negative biclique")
    check(not decision(*union(biclique(3,5), (4,list(combinations(range(4),2)))),4), "rigid negative")
    check(exact(0,[],3) == strict(0,[],1) == [] and decision(0,[],4), "empty graph")
    # Smallest order beyond the pairing base at the unresolved Ore r=5 frontier (Delta=6 > 5).
    n,e = biclique(4,6)
    e.remove((3,9))
    e.append((9,10))
    f = [i//2 for i in range(10)]+[0]
    g = rows(11,e)
    validate(g,f,5)
    check(theta(g)==10 and decision(11,e,5), "frontier positive")
    try:
        exact(11,e,5)
    except OutOfDomain:
        negative.append("unsupported_positive_ore_5")
    else:
        raise Rejected("frontier control")
    # Non-reducible Ore r=6 instance with Delta=7 > 6 also cleanly raises OutOfDomain.
    n6,e6 = biclique(5,7)
    e6.remove((4,11))
    e6.append((11,12))
    check(decision(13,e6,6), "frontier positive ore 6")
    try:
        exact(13,e6,6)
    except OutOfDomain:
        negative.append("unsupported_positive_ore_6")
    else:
        raise Rejected("frontier control 6")
    # Fixed-palette maximum-degree frontier witnesses (r=6,7, Delta <= r) are NOW constructed!
    n,e = biclique(6,6)
    e.remove((5,11))
    e.append((11,12))
    validate(rows(13,e), exact(13,e,6), 6)
    tests["fixed_delta_exact"] += 1
    e_circ = [(u,9+(u+j)%9) for u in range(9) for j in range(6)]
    validate(rows(18,e_circ), exact(18,e_circ,6), 6)
    tests["fixed_delta_exact"] += 1
    n7,e7 = biclique(7,7)
    e7.remove((6,13))
    e7.append((13,14))
    validate(rows(15,e7), exact(15,e7,7), 7)
    tests["fixed_delta_exact"] += 1
    # Disconnected r=7: one odd K_{7,7} compensated by a nonrigid 28-vertex 7-regular circulant.
    # Bipartite 7-regular circulant on 14+14=28 vertices (divisible by 7, K_8-free, not K_{7,7}, nonrigid!)
    e_reg7 = [(u,14+(u+j)%14) for u in range(14) for j in range(7)]
    nd, ed = union(biclique(7,7), (28, e_reg7))
    check(decision(nd, ed, 7), "disconnected fixed delta decision")
    validate(rows(nd, ed), exact(nd, ed, 7), 7)
    tests["fixed_delta_exact"] += 1


negative = []


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    counts = [0]*4
    for node in ast.walk(tree):
        counts[0] += isinstance(node, ast.Assert)
        counts[1] += isinstance(node, ast.Div)
        counts[2] += isinstance(node, ast.Constant) and isinstance(node.value,(float,complex))
        if isinstance(node, ast.Call):
            name = getattr(node.func, "id", getattr(node.func, "attr", None))
            counts[3] += name in ("float","complex","eval","exec","compile","__import__")
    check(not any(counts), "AST")
    return counts


def padding_test():
    # Explicit clique rows are used only as a reference on these tiny graphs.
    g = [[1], [0, 2], [1]]
    n = len(g)
    for p in range(9):
        N = n+p
        ref = g+[[y for y in range(n, N) if y != x] for x in range(n, N)]
        for bits in range(1 << p):
            live = [n+i for i in range(p) if bits >> i & 1]
            vs = list(reversed(live))+[1, 0]
            h = strict_rows(g, N, vs)
            expected = induced(ref, vs)
            check(list(map(list, h)) == expected and
                  list(map(len, h)) == list(map(len, expected)), "padding rows")
            check(all(h[x].live is h[live[0]].live for x in live), "padding storage")
            tests["padding_subsets"] += 1
    check(tests["padding_subsets"] == 511, "padding coverage")


def main():
    counts = audit()
    padding_test()
    controls()
    insertion_test()
    for k in range(1,9):
        for s in range(1,6):
            n = k*s
            factor(n, [(x,y) for x,y in combinations(range(n),2) if x//k != y//k], k)
            tests["factors"] += 1
    small()
    tight_reservation()
    strict_stress()
    stress_equality()
    perturb()
    exhaustive_prefixes()
    four_tests()
    cleaning_chain()
    star_tests()
    comp_tests()
    five_tests()
    five_special()
    for group, keys in (("strict", "batches exchanges openings peels backups"),
                        ("repair3", "access_1 access_2"),
                        ("repair4", "large_path reserve_fill large_recipient hall_failures shore_fill odd_continuations biclique_continuations triangles"),
                        ("repair5", "common_lift five_reserves five_decrease five_match hard_clique"),
                        ("compensate", "port_drop port_free port_path port_branch turns big_switch cycle_suffix")):
        for key in keys.split():
            check(totals[group][key] > 0, "coverage "+key)
    fd_report = fixed_delta_suite()
    negative.extend(fd_report.pop("controls"))
    print(json.dumps(dict(status="PASS", ast_audit=counts, tests=tests, controls=negative,
                          calls=calls, counts=totals, maxima=maxima, fixed_delta=fd_report),
                     sort_keys=True,separators=(",",":")))


if __name__ == "__main__":
    main()
