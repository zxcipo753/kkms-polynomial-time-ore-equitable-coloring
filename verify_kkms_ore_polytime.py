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
from itertools import combinations, product
from pathlib import Path
from random import Random


class Rejected(ValueError):
    """A stated input, certificate, invariant, or budget check failed."""


def check(condition, reason):
    if not condition:
        raise Rejected(reason)


class Counts:
    def __init__(self):
        self.nodes = self.rounds = self.moves = self.shifts = 0
        self.steps = self.probes = 0
        self.multi = self.paid = self.short = self.opened = self.repairs = 0
        self.ties = self.peels = self.backups = self.groups = self.exchanges = 0
        self.independent_side = self.all_high = self.ordinary = self.direct = 0
        self.crossings = self.gains = self.short_rounds = self.widths = 0
        self.work = self.pair_checks = self.short_charge = self.full_shifts = 0

    def validate(self, n):
        check(0 <= self.nodes <= 2*n, "node bound")
        check(0 <= self.widths <= 2*n, "width bound")
        check(0 <= self.crossings <= n*n, "edge charge")
        check(0 <= self.gains <= 3*n*n, "gain bound")
        check(0 <= self.short_rounds <= 24*n*n, "short rounds")
        check(0 <= self.rounds <= 32*n*n, "round bound")
        check(0 <= self.moves <= self.rounds, "move bound")
        check(self.moves <= self.shifts <= 80*n*n, "shift bound")
        check(0 <= self.steps <= 12*n, "selection bound")
        check(0 <= self.full_shifts <= self.gains, "full move charge")
        check(0 <= self.pair_checks <= self.short_charge <= 24*n**3, "private pair bound")
        check(0 <= self.probes <= 512*n**3, "probe bound")
        check(0 <= self.work <= 1024*n**3, "work bound")


def parameters(n, k, minimum=1, message="positive parameters"):
    check(type(n) is int and type(k) is int and n >= 1 and k >= minimum, message)


def checked_edges(n, edges):
    for edge in edges:
        try:
            x, y = edge
        except (TypeError, ValueError) as error:
            raise Rejected("edge endpoints") from error
        check(type(x) is int and type(y) is int and
              0 <= x < n and 0 <= y < n and x != y, "edge endpoints")
        yield x, y


class Graph:
    def __init__(self, n, edges, log, padded=None):
        self.n = n if padded is None else padded
        self.log = log
        self.in_block = bytearray(self.n)
        self.rows = [bytearray(self.n) for _ in range(self.n)]
        for x, y in checked_edges(n, edges):
            check(not self.rows[x][y], "repeated edge")
            self.rows[x][y] = self.rows[y][x] = 1

    def edge(self, x, y):
        self.log.probes += 1
        return self.rows[x][y]


def flags(n, vertices):
    result = bytearray(n)
    for x in vertices:
        result[x] = 1
    return result


def degrees(g, vertices):
    d = [0] * g.n
    for x in vertices:
        for y in vertices:
            d[x] += g.edge(x, y)
    return d


def ore(g, vertices, k):
    d = degrees(g, vertices)
    for x in vertices:
        for y in vertices:
            if x < y and g.edge(x, y):
                check(d[x] + d[y] < 2*k, "Ore bound")
    return d


def independent(g, vertices):
    for x in vertices:
        for y in vertices:
            if x < y and g.edge(x, y):
                return False
    return True


def outside(g, vertices, selected):
    used = flags(g.n, selected)
    return [x for x in vertices if not used[x] and
            not any(g.edge(x, y) for y in selected)]


def reserve(g, side, k, d, inside, h):
    # M is maximal on the low score-one vertices. The rest of the
    # certificate charges one distinct high vertex per extra choice.
    blocked = bytearray(g.n)
    chosen = []
    charged = []

    def take(x, z):
        check(not blocked[x] and not blocked[z] and d[x] < k, "charge")
        chosen.append(x)
        charged.append(z)
        blocked[x] = 1
        for y in side:
            if g.edge(x, y):
                blocked[y] = 1

    for x in side:
        if not blocked[x] and d[x] < k and h[x] == 1:
            take(x, x)
    q = len(side) // g.width
    for x in side:
        for y in side:
            if (x < y and not blocked[x] and not blocked[y] and
                    inside[x] + inside[y] == 2*q and g.edge(x, y)):
                u, z = (x, y) if d[x] < k else (y, x)
                check(h[u] == 0 and h[z] == 1 and d[z] >= k, "tight edge")
                take(u, z)
                g.log.paid += 1
    check(independent(g, charged) and all(h[x] == 1 for x in charged),
          "charge independence")
    return chosen, charged


def potential_gain(s, r, scores):
    length = len(scores)
    return s * sum(scores) - 2*r*length + length*length


def bonus(s, a):
    return -max(0, s-a)**2


def peel(g, vertices, d, k):
    # Refine equal closed rows one bit at a time.
    groups = [[v for v in vertices if d[v] == k-1]]
    for x in vertices:
        new = []
        for block in groups:
            yes, no = [], []
            for y in block:
                (yes if x == y or g.edge(x, y) else no).append(y)
            if yes:
                new.append(yes)
            if no:
                new.append(no)
        groups = new
    in_block = g.in_block
    for block in groups:
        if len(block) != k-1:
            continue
        for v in block:
            in_block[v] = 1
        y = block[0]
        x = next(v for v in vertices if v != y and g.edge(y, v) and not in_block[v])
        for v in block:
            in_block[v] = 0
        if d[x] == k:
            check(all(d[t] == k-1 for t in block), "pendant clique")
            g.log.peels += 1
            return [x]+block
    return []


def batch(g, side, k, d, h, limit):
    # Try a batch without looking at any tight edge.
    blocked = bytearray(g.n)
    marked = []
    for x in side:
        if not blocked[x] and h[x] == 1 and d[x] < k:
            marked.append(x)
            if len(marked) == limit:
                return marked
            for y in side:
                if g.edge(x, y):
                    blocked[y] = 1
    for x in side:
        if not blocked[x] and h[x] == 1 and d[x] >= k:
            marked.append(x)
            if len(marked) == limit:
                return marked
    return []


def split(g, vertices, k, d):
    log, s, p = g.log, g.width, len(vertices)
    high = [x for x in vertices if d[x] >= k]
    high.sort(key=d.__getitem__, reverse=True)
    seed = high[:s] or [max(vertices, key=d.__getitem__)]
    side = flags(g.n, seed)
    inner = [0]*g.n
    xor = [0]*g.n
    for x in vertices:
        for y in seed:
            if g.edge(x, y):
                inner[x] += 1
                xor[x] ^= y
    initial = old = None
    short_rounds = 0
    start_pairs, start_full = log.pair_checks, log.full_shifts
    for turn in range(16*p*p):
        log.rounds += 1
        parts = [[], []]
        for x in vertices:
            parts[side[x]].append(x)
        check(parts[0] and parts[1], "trivial cut")
        q = [len(u)//s for u in parts]
        r = [len(u)%s for u in parts]
        h, inside = [0]*g.n, [0]*g.n
        for x in vertices:
            inside[x] = inner[x] if side[x] else d[x]-inner[x]
            check(0 <= inside[x] <= d[x], "internal degree")
            h[x] = 2*inside[x]-d[x]+k-2*q[side[x]]
        a, b = map(len, parts)
        cross = sum(inner[x] for x in parts[0])
        check(cross == sum(d[x]-inner[x] for x in parts[1]), "cross check")
        phi = s*cross-a*b+bonus(s, a)+bonus(s, b)
        check(-p*p <= phi <= p*p, "cut range")
        if initial is None:
            initial = phi
        check(old is None or old == phi, "cut increment")
        move, chosen, gain = [], [], 0
        if 0 in q:
            short_rounds += 1
            log.short_rounds += 1
            log.short_charge += s*k*k
            check(phi-initial <= s*s and short_rounds <= 12*s*s, "short budget")
            i = q.index(0)
            small, big = parts[i], parts[1-i]
            v = next((x for x in small if h[x] >= 2 and len(small) > 1), None)
            w = next((x for x in big if h[x] > 0), None)
            if v is not None:
                move, gain = [v], s*(h[v]-2)
            elif w is not None:
                move, gain = [w], s*h[w]
            else:
                check(all(d[x] >= k-1 and inside[x] == 0 for x in small), "short cut")
                private = [[] for _ in range(g.n)]
                for y in big:
                    if d[y] == k-1 and d[y]-inside[y] == 1:
                        x = xor[y] if i else xor[y] ^ g.xall[y]
                        check(side[x] == i and g.edge(x, y), "private index")
                        private[x].append(y)
                for x in small:
                    if d[x] == k:
                        check(len(private[x]) <= k, "private list")
                        for y, z in combinations(private[x], 2):
                            log.pair_checks += 1
                            if not g.edge(y, z):
                                move = [x, y, z]
                                log.exchanges += 1
                                break
                        if move:
                            break
        else:
            for x in vertices:
                i = side[x]
                delta = s*h[x]-2*r[i]+1-int(len(parts[i]) == s)
                if delta > 0:
                    move, gain = [x], delta
                    break
            if not move:
                for i in range(2):
                    if 2*r[i] > s:
                        limit = 2*r[i]-s+1
                        move = batch(g, parts[i], k, d, h, limit)
                        if move:
                            check(independent(g, move), "batch independence")
                            gain = potential_gain(s, r[i], [h[x] for x in move])
                            check(gain == len(move), "batch gain")
                            log.multi += 1
                        else:
                            chosen, charged = reserve(g, parts[i], k, d, inside, h)
                            check(len(charged) < limit, "reserved capacity")
                            check(all(inside[x] <= q[i] and d[x]-inside[x] <= q[1-i]
                                      for x in chosen), "reserve degrees")
                        break
        if not move:
            if 0 not in q:
                log.crossings += s*cross
            check(log.full_shifts-start_full <= phi-initial, "local full charge")
            check(log.pair_checks-start_pairs <= short_rounds*s*k*k, "local pair charge")
            check(phi-initial <= s*s+(s*cross if 0 not in q else 0), "terminal potential")
            log.gains += phi-initial
            return parts, q, r, chosen
        check(gain >= 0, "cut move")
        if not gain:
            log.ties += 1
        old = phi + gain
        if 0 not in q:
            check(gain >= len(move), "batch payment")
            log.full_shifts += len(move)
        log.moves += 1
        log.shifts += len(move)
        for x in move:
            side[x] = 1-side[x]
            dx = 2*side[x]-1
            for y in vertices:
                if g.edge(y, x):
                    inner[y] += dx
                    xor[y] ^= x
    raise Rejected("local round bound")


def greedy(g, vertices, count, k):
    result = []
    while count:
        check(len(vertices) > k*(count-1), "greedy order")
        d = degrees(g, vertices)
        x = min(vertices, key=d.__getitem__)
        check(d[x] < k, "greedy degree")
        g.log.steps += 1
        result.append(x)
        vertices = outside(g, vertices, [x])
        count -= 1
    return result


def from_independent(g, a, b, r, t, k, qb):
    # a consists of vertices high in the node. Degrees below are residual.
    g.log.independent_side += 1
    check(independent(g, a), "independent side")
    result = []
    while t:
        m = r + t
        check(len(a) >= m and len(a)+len(b) >= k*m and len(b) > qb*(t-1),
              "independent capacity")
        d = degrees(g, a+b)
        high = [y for y in b if d[y] >= k]
        if len(high) >= t:
            g.log.all_high += 1
            g.log.steps += r+t
            return result + high[:t] + a[:r]
        if len(a) >= m+k-2:
            internal = degrees(g, b)
            y = min(b, key=internal.__getitem__)
            check(internal[y] < qb and d[y] < k, "large side choice")
        else:
            y = next((v for v in b if d[v] < k and
                      sum(g.edge(v, x) for x in a) <= len(a)-m+1), None)
            check(y is not None, "independent choice")
        g.log.steps += 1
        result.append(y)
        a = outside(g, a, [y])
        b = outside(g, b, [y])
        t -= 1
    check(len(a) >= r, "last independent quota")
    g.log.steps += r
    return result + a[:r]


def need(q, m, r):
    return m + q*(r-1)


def quotas(g, available, q, demand, k, d):
    # 'd' stays fixed at the node degrees. from_independent recomputes
    # residual degrees, including degrees on the independent side.
    u = available[:]
    f = demand[:]
    selected = []
    while f[0] and f[1]:
        m = sum(f)
        check(sum(map(len, u)) >= k*m, "total capacity")
        for j in range(2):
            check(len(u[j]) >= need(q[j], m, f[j]), "side capacity")
        j = 0 if len(u[0]) >= need(q[0], m, f[0]) + k-2 else 1
        i = 1-j
        check(len(u[j]) >= need(q[j], m, f[j]) + k-2, "slack")
        x = next((v for v in u[i] if d[v] < k), None)
        if x is None:
            return selected + from_independent(g, u[i], u[j], f[i], f[j], k, q[j])
        check(sum(g.edge(x, y) for y in u[i]) < q[i], "internal low degree")
        g.log.ordinary += 1
        g.log.steps += 1
        selected.append(x)
        u = [outside(g, side, [x]) for side in u]
        f[i] -= 1
    j = 0 if f[0] else 1
    return selected + greedy(g, u[j], f[j], q[j])


def components(g, centers, b):
    # Incidence components and lists of neighbors private among the centers.
    adj = [[] for _ in range(g.n)]
    private = [[] for _ in range(g.n)]
    for y in b:
        xs = [x for x in centers if g.edge(x, y)]
        if len(xs) == 1:
            private[xs[0]].append(y)
        for z in xs[1:]:
            adj[z].append(xs[0])
            adj[xs[0]].append(z)
    seen = bytearray(g.n)
    result = []
    for x in centers:
        if not seen[x]:
            seen[x] = 1
            block = [x]
            for v in block:
                for z in adj[v]:
                    if not seen[z]:
                        seen[z] = 1
                        block.append(z)
            result.append(block)
    return result, private


def finish_pool(g, fixed, pool, groups, z, s):
    # A group must retain at least one representative. Its backup is
    # adjacent only to its own center and other members of the group.
    immutable = flags(g.n, fixed+pool)

    def spare():
        keep = immutable[:]
        present = flags(g.n, z)
        for group, backup in groups:
            x = next((v for v in group if present[v]), None)
            if x is not None:
                keep[x] = 1
        return next(v for v in z if not keep[v])

    check(len(z) == s and len(fixed)+len(pool)+len(groups) < s, "pool reserve")
    while True:
        present = flags(g.n, z)
        x = next((v for v in pool if not present[v] and
                  sum(g.edge(v, y) for y in z) < 2), None)
        if x is None:
            return z
        witness = next((y for y in z if g.edge(x, y)), None)
        y = spare() if witness is None else witness
        check(not immutable[y], "pool compatibility")
        z.remove(y)
        z.append(x)
        g.log.repairs += 1
        g.log.steps += 1
        present = flags(g.n, z)
        for group, backup in groups:
            if not any(present[v] for v in group):
                z.remove(spare())
                z.append(backup)
                g.log.steps += 1
                g.log.backups += 1
                break


def short_side(g, parts, i, k, d):
    # The preliminary peel rules out the clique return in the solver.
    g.log.short += 1
    a, b = parts[i], parts[1-i]
    s = g.width
    centers = [x for x in a if d[x] == k]
    fixed = [x for x in a if d[x] == k-1]
    pool = [x for x in a if d[x] > k]
    blocks, private = components(g, centers, b)
    active = centers[:]
    untouched = [True]*len(blocks)
    flex = []
    groups = []
    while True:
        z = fixed + active + flex
        check(len(z) <= s and independent(g, z), "short selection")
        g.log.steps += 1
        if len(z) == s:
            return finish_pool(g, fixed+active, pool, groups, z, s), []
        candidates = [y for y in b if d[y] <= k-2]
        free = outside(g, candidates, z)
        if free:
            flex.append(free[0])
            continue
        extra = outside(g, pool, z)
        if len(z) + len(extra) >= s:
            z += extra[:s-len(z)]
            return finish_pool(g, fixed+active, pool, groups, z, s), []
        low = fixed+flex
        covered = flags(g.n, low)
        for y in b:
            if any(g.edge(y, u) for u in low):
                covered[y] = 1
        # An untouched incidence tree whose leaves have no contact
        # with the closed neighborhoods of the selected low vertices.
        leaf = None
        for j, block in enumerate(blocks):
            if not untouched[j]:
                continue
            hits = [y for y in b if any(g.edge(x, y) for x in block)]
            if (not any(covered[y] for y in hits) and
                    len(hits) == (k-1)*len(block)+1):
                leaf = next(x for x in block if len(private[x]) >= k-1)
                untouched[j] = False
                break
        check(leaf is not None, "incidence count")
        x = leaf
        p = private[x]
        critical = [v for v in p if d[v] == k-1]
        check(all(d[v] <= k-1 for v in p), "leaf degrees")
        pair = next(((y, w) for y in critical for w in p
                     if y != w and not g.edge(y, w)), None)
        active.remove(x)
        g.log.opened += 1
        if pair is not None:
            y, w = pair
            check(d[w] <= k-2, "private clique")
            fixed.append(y)
            flex.append(w)
        else:
            pair = next(((y, w) for y in p for w in p
                         if y < w and not g.edge(y, w)), None)
            if pair is None:
                check(len(p) == k-1 and all(d[v] == k-1 for v in p),
                      "clique attachment")
                g.log.peels += 1
                return [], [x]+p
            flex.extend(pair)
            if not critical:
                pool.append(x)
            else:
                check(len(p) == k-1, "backup neighborhood")
                groups.append((p, critical[0]))
                g.log.groups += 1


def verify_classes(n, edges, k, colors):
    parameters(n, k)
    check(len(colors) == n and all(type(v) is int and 1 <= v <= k for v in colors),
          "color labels")
    check(all(colors[x] != colors[y] for x, y in checked_edges(n, edges)),
          "monochromatic edge")
    sizes = [0] * min(k, n)
    if k > n:
        check(len(set(colors)) == n, "class sizes")
        return
    for c in colors:
        sizes[c-1] += 1
    check(max(sizes)-min(sizes) <= 1, "class sizes")


def equitable(n, edges, k, counts=None):
    parameters(n, k)
    log = Counts() if counts is None else counts
    s = 1 if k >= n else (n+k-1)//k
    size = n if k >= n else s*k
    g = Graph(n, edges, log, padded=size)
    if k >= n:
        log.validate(n)
        return list(range(1, n+1))
    g.width = s
    for x in range(n, size):
        for y in range(x+1, size):
            g.rows[x][y] = g.rows[y][x] = 1
    stack = [("color", list(range(size)), k, s, 1)]
    colors = [0]*size
    while stack:
        kind, v, l, width, start = stack.pop()
        if kind == "extend":
            forbidden = [colors[y] for y in range(size) if g.edge(v[0], y)]
            labels = list(range(start, start+l))
            # Only colored neighbors in this palette can interfere.
            if start in forbidden:
                labels[0], labels[1] = labels[1], labels[0]
            check(labels[0] not in forbidden, "clique port")
            for x, c in zip(v, labels):
                colors[x] = c
            continue
        log.nodes += 1
        g.width = width
        check(len(v) == width*l and l >= 1, "child order")
        d = ore(g, v, l)
        log.work += size*size
        if l >= 2 and width >= 2:
            clique = peel(g, v, d, l)
            if clique:
                used = flags(size, clique)
                stack.append(("extend", clique, l, width, start))
                stack.append(("color", [x for x in v if not used[x]], l, width-1, start))
                continue
            log.widths += width
            log.work += width*size*size
        if width == 1:
            for j, x in enumerate(v):
                colors[x] = start+j
            continue
        if l == 1:
            z = v
        elif max(d) <= l-2:
            z = greedy(g, v, width, l)
            used = flags(size, z)
            stack.append(("color", [x for x in v if not used[x]], l-1, width, start+1))
        else:
            g.xall = [0]*size
            for x in v:
                for y in v:
                    if g.edge(x, y):
                        g.xall[x] ^= y
            parts, q, r, chosen = split(g, v, l, d)
            if 0 in q:
                z, clique = short_side(g, parts, q.index(0), l, d)
                check(not clique, "missed pendant clique")
                used = flags(size, z)
                stack.append(("color", [x for x in v if not used[x]], l-1,
                              width, start+1))
            else:
                if sum(r) == 0:
                    log.direct += 1
                    z = []
                else:
                    reserved = flags(size, chosen)
                    demand = [r[i]-sum(reserved[x] for x in parts[i]) for i in range(2)]
                    u = [outside(g, side, chosen) for side in parts]
                    z = chosen + quotas(g, u, q, demand, l, d)
                used = flags(size, z)
                for i in (1, 0):
                    w = [x for x in parts[i] if not used[x]]
                    check(len(w) == width*q[i], "quota result")
                    stack.append(("color", w, q[i], width,
                                  start+int(bool(z))+i*q[0]))
        if z:
            check(len(z) == width and independent(g, z), "independent output block")
            for x in z:
                check(not colors[x], "duplicate output")
                colors[x] = start
    check(all(colors), "coverage")
    log.work += size*(log.rounds+log.shifts)+log.probes
    log.validate(size)
    return colors[:n]


# Finite checks. These do not supply any existential subroutine above.
def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    forbidden = ("eval", "exec", "compile", "__import__")
    count = [0]*4
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom):
            check(node.level == 0 and node.module in ("itertools", "pathlib", "random"),
                  "import policy")
        if isinstance(node, ast.Import):
            check(all(x.name == "ast" for x in node.names), "import policy")
        if isinstance(node, ast.Call):
            name = getattr(node.func, "id", getattr(node.func, "attr", ""))
            if name in forbidden:
                count[forbidden.index(name)] += 1
        check(not isinstance(node, (ast.Assert, ast.Div)), "nonexact check")
        if isinstance(node, ast.Constant):
            check(not isinstance(node.value, (float, complex)), "noninteger literal")
    check(not any(count), "dynamic calls")
    emit("AST eval/exec/compile/__import__", "/".join(map(str, count)))


def theta(n, edges):
    d = [0]*n
    for x, y in edges:
        d[x] += 1
        d[y] += 1
    return max((d[x]+d[y] for x, y in edges), default=0)


def verify_run(n, edges, k):
    log = Counts()
    colors = equitable(n, edges, k, log)
    verify_classes(n, edges, k, colors)
    padded = n if k >= n else k*((n+k-1)//k)
    log.validate(padded)
    return log


def negative_controls():
    def reject(message, f, *args):
        try:
            f(*args)
        except Rejected as err:
            check(str(err) == message, "wrong rejection")
            return 1
        raise Rejected("missed negative control")

    def false_cut():
        check(potential_gain(6, 5, [1]*4) > 0, "zero gain")

    def old_short_rule():
        # Removing two arbitrary leaves of 4 leaves the edge 2--3 too dense.
        g = Graph(8, [(0, 4), (1, 4), (2, 3), (2, 4), (2, 5),
                      (3, 4), (3, 5), (6, 7)], Counts())
        ore(g, list(range(8)), 4)
        ore(g, list(range(2, 8)), 3)

    def fake_charge():
        g = Graph(4, [(0, 1), (1, 2)], Counts())
        check(independent(g, [0, 1]), "adjacent charges")

    num = 0
    num += reject("positive parameters", equitable, 3, [], 0)
    num += reject("Ore bound", equitable, 4, list(combinations(range(4), 2)), 3)
    num += reject("Ore bound", equitable, 6, [(0, x) for x in range(1, 6)], 3)
    num += reject("monochromatic edge", verify_classes, 4, [(0, 1)], 2, [1, 1, 2, 2])
    num += reject("class sizes", verify_classes, 4, [], 2, [1, 1, 1, 2])
    num += reject("class sizes", verify_classes, 3, [], 9, [2, 2, 5])
    num += reject("color labels", verify_classes, 4, [], 2, [0, 1, 2, 2])
    num += reject("color labels", verify_classes, 2, [], 2, [True, 2])
    num += reject("edge endpoints", equitable, 3, [(0, 3)], 5)
    num += reject("edge endpoints", equitable, 5, [(0, 5)], 3)
    num += reject("repeated edge", equitable, 3, [(0, 1), (1, 0)], 5)
    num += reject("zero gain", false_cut)
    num += reject("Ore bound", old_short_rule)
    num += reject("adjacent charges", fake_charge)
    num += reject("equality Ore bound", exact, 7, [(0, i) for i in range(1, 7)], 3)
    num += reject("false component", verify_obstruction, 5, [(0, 1)], 3,
                  ("clique", (0, 1, 2, 3)))
    num += reject("false component", verify_obstruction, 6, [(0, i) for i in range(1, 5)], 3,
                  ("odd", (0,), (1, 2, 3, 4, 5)))
    for key, bound, label in [
            ("nodes", 8, "node bound"), ("widths", 8, "width bound"),
            ("crossings", 16, "edge charge"), ("gains", 48, "gain bound"),
            ("short_charge", 24*64, "private pair bound"),
            ("full_shifts", 0, "full move charge"),
            ("rounds", 512, "round bound"), ("short_rounds", 384, "short rounds"),
            ("shifts", 1280, "shift bound"), ("steps", 48, "selection bound"),
            ("probes", 512*64, "probe bound"), ("work", 1024*64, "work bound")]:
        bad = Counts()
        setattr(bad, key, bound+1)
        num += reject(label, bad.validate, 4)
    bad = Ledger()
    bad.attempts = 64*8**8+1
    num += reject("candidate budget", bad.validate, 4)
    for key, bound, label in [("rigid", 1, "rigidity"), ("blocks", 4 << 30, "template"),
                              ("scans", 16, "scan"), ("probes", 32, "probe")]:
        bad = Ledger()
        setattr(bad, key, bound+1)
        num += reject("decision "+label+" budget", decision, 4, [], 4, bad)
    return num


def small():
    graphs = runs = moved = probes = 0
    for n in range(1, 7):
        universe = list(combinations(range(n), 2))
        for mask in range(1 << len(universe)):
            edges = [e for j, e in enumerate(universe) if mask & (1 << j)]
            least = theta(n, edges)//2 + 1
            graphs += 1
            for k in range(least, n+2):
                c = verify_run(n, edges, k)
                moved += c.shifts
                probes += c.probes
                runs += 1
    check(graphs == 33867 and runs == 129067, "graph family")
    emit("labeled graphs", graphs, "runs", runs, "shifts", moved, "probes", probes)


def quota_cases():
    calls = 0
    # Enumerate all free bipartite graphs with the displayed side high.
    for k in (3, 4):
        for h, size in ((2, 4), (2, 6), (3, 5)):
            if size+h < 2*k:
                continue
            a = list(range(h))
            b = list(range(h, h+size))
            rows = [u for u in range(1 << size) if bin(u).count("1") >= k]
            for seq in product(rows, repeat=h):
                e = [(x, y) for x in a for j, y in enumerate(b) if seq[x] & (1 << j)]
                if theta(h+size, e) >= 2*k:
                    continue
                g = Graph(h+size, e, Counts())
                d = degrees(g, a+b)
                z = quotas(g, [b, a], [k-2, 1], [1, 1], k, d)
                check(len(z) == 2 and sum(y in a for y in z) == 1 and independent(g, z),
                      "quota witness")
                calls += 1
    for h, t in [(2, 1), (5, 2)]:
        # Disjoint 3-stars. Add one further star on the other side
        # in the first case to exercise the high-only completion.
        e = [(i, h+3*i+j) for i in range(h) for j in range(3)]
        n = 4*h
        if h == 2:
            e.extend((n, n+j) for j in range(1, 4))
            n += 4
        g = Graph(n, e, Counts())
        a, b = list(range(h)), list(range(h, n))
        z = from_independent(g, a, b, 1, t, 3, 1)
        check(independent(g, z) and len(z) == t+1 and sum(v in a for v in z) == 1,
              "independent branch")
        if h == 2:
            check(g.log.all_high == 1, "high completion")
        calls += 1
    # A full side of eleven vertices, width four, with a tight star.
    v = list(range(16))
    edges = [(0, j) for j in (1, 2, 3, 11, 12)]+[(j, j+12) for j in (1, 2, 3)]
    g = Graph(16, edges, Counts())
    g.width = 4
    d = ore(g, v, 4)
    inside = degrees(g, v[:11])
    h = [2*inside[x]-d[x] for x in v]
    u, charged = reserve(g, v[:11], 4, d, inside, h)
    check(u == [1] and charged == [0] and g.log.paid == 1, "paid edge")
    ore(g, [x for x in v[:11] if x not in u], 2)
    check(calls > 100, "quota cases")
    emit("quota instances", calls, "tight-edge charge checked")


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


def adversarial():
    peak = [0]*5
    total = Counts()
    runs = 0

    def case(n, e, k):
        nonlocal runs
        log = verify_run(n, e, k)
        for key, val in vars(log).items():
            setattr(total, key, getattr(total, key)+val)
        for i, value in enumerate((log.nodes, log.rounds, log.shifts, log.steps, log.probes)):
            peak[i] = max(peak[i], value)
        runs += 1
        return log

    case(3, [], 1 << 4096)
    case(6, [(0, 4), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5)], 4)
    for k in range(2, 11):
        for i in range(1, k+1):
            e = [(x, y) for x in range(i) for y in range(i, 2*k-1)]
            n = 2*k-1
            check(theta(n, e) == 2*k-1, "sharp Ore family")
            case(n, e, k)
            case(2*n+1, e+[(x+n, y+n) for x, y in e], k)
        for j in range(k):
            case(2*k+j, list(combinations(range(k), 2)), k)
        case(k*(k+1), [(v, k+v*k+w) for v in range(k) for w in range(k)], k)
    for mode in ("backup", "group", "clique", "critical"):
        n, e = double_stars(6, mode)
        log = case(n, e, 6)
        check(log.opened > 0 or mode == "clique", "incidence tree")
        if mode == "backup":
            check(log.backups and log.groups and log.repairs, "backup exchange")
        if mode == "clique":
            check(log.peels, "clique extension")
    rr = Random(1729)
    for _ in range(300):
        n = rr.randrange(10, 64)
        bound = rr.randrange(2, n)
        d = [0]*n
        e = []
        for x, y in combinations(range(n), 2):
            if d[x] < bound+x%4 and d[y] < bound+y%4 and rr.randrange(2*n) < bound+3:
                e.append((x, y))
                d[x] += 1
                d[y] += 1
        case(n, e, theta(n, e)//2 + 1)
    # Larger cuts, wide short sides, long chains of pendant restorations.
    for k in (2, 3, 5, 8, 13, 21):
        for count in (2, 5, 9):
            n, es = union(*([biclique(1, 2*k-2)]*count))
            case(n+1, es, k)
            pendant = (k+1, list(combinations(range(k), 2))+[(0, k)])
            n, es = union(*([pendant]*count))
            case(n, es, k)
            n, es = union(*([biclique(k-1, k)]*count))
            case(n, es, k)
    check(total.multi and total.ordinary and total.short and total.direct and total.exchanges,
          "branch coverage")
    emit("adversarial and seeded runs", runs, "max nodes/rounds/shifts/steps/probes", *peak)
    emit("batch moves / short exchanges / openings / peels / backups",
          total.multi, total.exchanges, total.opened, total.peels, total.backups)
    emit("strict stress probes / rounds / full shifts / short rounds / private tests / work",
         total.probes, total.rounds, total.full_shifts, total.short_rounds, total.pair_checks,
         total.work)


# Equality and disconnected instances. No search over colorings.
class ConstructionGap(Exception):
    """Decision is positive, but the implemented construction has no next move."""


class Ledger:
    def __init__(self):
        self.scans = self.probes = self.dp = self.attempts = 0
        self.reductions = self.edges = self.rotations = self.paths = 0
        self.pairs = self.cliques = self.fold = self.near = self.strict = 0
        self.four = [0, 0, 0]
        self.hall = self.children = self.triangles = self.cleanings = 0
        self.rigid = self.blocks = self.nudges = self.reroots = 0
        self.apart = self.clique_steps = self.squares = self.square_turns = 0
        self.port_free = self.port_even = self.port_odd = self.port_drop = 0
        self.branch_even = self.branch_odd = self.replacements = 0

    def validate_decision(self, n):
        check(0 <= self.rigid <= 1, "decision rigidity budget")
        check(0 <= self.blocks <= (1 << 30)*n, "decision template budget")
        check(0 <= self.scans <= 4*n, "decision scan budget")
        check(0 <= self.probes <= n*self.scans + n**3//2 + 11*self.blocks,
              "decision probe budget")

    def validate(self, n):
        m = 2*n
        check(0 <= self.reductions <= m, "reduction budget")
        check(0 <= self.edges <= m*m, "insertion budget")
        check(0 <= self.rotations <= m**3, "rotation budget")
        check(0 <= self.children <= m*m and 0 <= self.cleanings <= m**4, "four child bound")
        check(0 <= self.triangles <= m**3 and sum(self.four) <= 2*m*m, "four progress")
        check(0 <= self.reroots <= m**3, "vacancy budget")
        check(0 <= self.attempts <= 64*m**8, "candidate budget")
        check(0 <= self.probes <= (1 << 50)*m**12, "equality probe budget")
        check(0 <= self.scans <= (1 << 50)*m**12, "equality scan budget")
        check(0 <= self.dp <= 256*m**11, "orientation budget")
        check(0 <= self.blocks <= (1 << 42)*m**6, "template budget")
        check(0 <= self.rigid <= 16*m**3, "rigidity budget")
        check(0 <= self.nudges <= 16*m**7, "switch budget")
        check(0 <= self.apart+self.clique_steps+self.squares <= m, "descent budget")
        check(0 <= self.square_turns <= self.squares, "square budget")
        check(0 <= self.port_free+self.port_even+self.port_odd+self.port_drop+
              self.branch_even+self.branch_odd <= self.clique_steps, "port budget")
        check(0 <= self.replacements <= self.cleanings, "replacement budget")
        check(0 <= self.near <= self.edges and 0 <= self.paths <= self.near, "near budget")
        check(self.cliques+self.fold == self.reductions, "reduction history")
        check(0 <= self.pairs <= m and 0 <= self.strict <= m, "base budget")


class DecisionGraph(Graph):
    """Indexed matrix for decision. Pools are in increasing vertex order."""
    linked = Graph.edge

    def block(self, x, pool):
        self.log.scans += 1
        return [y for y in pool if self.linked(x, y)]


class Network:
    def __init__(self, n, edges, log):
        self.n, self.log = n, log
        self.adj = [set() for _ in range(n)]
        for x, y in checked_edges(n, edges):
            self.add(x, y)

    def add(self, x, y):
        check(type(x) is int and type(y) is int and
              0 <= x < self.n and 0 <= y < self.n and x != y, "edge endpoints")
        check(y not in self.adj[x], "repeated edge")
        self.adj[x].add(y)
        self.adj[y].add(x)

    def linked(self, x, y):
        self.log.probes += 1
        return y in self.adj[x]

    def block(self, x, pool):
        self.log.scans += 1
        return sorted(self.adj[x].intersection(pool))

    def arcs(self, vs):
        return [(x, y) for x in sorted(vs) for y in self.block(x, vs) if x < y]

    def parts(self, vs):
        left = set(vs)
        out = []
        while left:
            queue = [min(left)]
            left.remove(queue[0])
            for x in queue:
                row = self.block(x, left)
                queue.extend(row)
                left.difference_update(row)
            out.append(set(queue))
        return out

    def degrees(self, vs):
        return {x: len(self.block(x, vs)) for x in sorted(vs)}

    def order_bound(self, vs):
        d = self.degrees(vs)
        return max((d[x]+d[y] for x, y in self.arcs(vs)), default=0)


def obstruction(g, vs, r):
    # A component is represented by its vertices, or by its two whole shores.
    if len(vs) == r+1 and all(len(g.block(x, vs)) == r for x in vs):
        return ("clique", tuple(sorted(vs)))
    if len(vs) == 2*r:
        y = g.block(min(vs), vs)
        in_y = flags(g.n, y)
        x = sorted(u for u in vs if not in_y[u])
        if len(y)%2 and all(g.block(u, vs) == (x if in_y[u] else y) for u in vs):
            if len(x) > len(y):
                x, y = y, x
            return ("odd", tuple(x), tuple(y))
    return None


def verify_obstruction(n, edges, r, tag):
    parameters(n, r, 3, "equality parameters")
    g = Network(n, edges, Ledger())
    check(any(obstruction(g, part, r) == tag and tag is not None
              for part in g.parts(range(n))), "false component")


def proper_sets(g, vs, parts):
    seen = set()
    for group in parts:
        if seen.intersection(group) or not free(g, group):
            return False
        seen.update(group)
    return seen == set(vs)


def free(g, vs):
    return all(not g.block(x, vs) for x in vs)


def pairing(g, vs, r):
    # Standard short augmentations in the complement, including the length-five case.
    check(len(vs) == 2*r, "pair order")
    mate = {}
    for _ in range(r):
        left = sorted(vs-set(mate))
        match = sorted(mate)
        step = next(((x, y) for x in left for y in left if x < y and not g.linked(x, y)), None)
        if step is None:
            x, y = left[:2]
            step = next(((x, u, mate[u], y) for u in match
                         if not g.linked(x, u) and not g.linked(mate[u], y)), None)
            if step is None:
                step = next(((x, mate[u], u, v, mate[v], y)
                             for u in match if not g.linked(x, mate[u])
                             for v in match if v != u and v != mate[u] and
                             not g.linked(u, v) and not g.linked(mate[v], y)), None)
        check(step is not None, "no short augmentation")
        g.log.pairs += 1
        for u, v in zip(step[::2], step[1::2]):
            mate[u], mate[v] = v, u
        check(all(mate[mate[x]] == x and x != mate[x] and g.linked(x, mate[x]) == 0
                  for x in mate), "matching")
    return [{x, mate[x]} for x in sorted(vs) if x < mate[x]]


def orient(g, vs, t):
    # Each connected bipartite component gives two possible increments.
    if t < 0 or t > len(vs):
        return None
    shores, history = [], []
    sizes = [0]
    for comp in g.parts(vs):
        code = {min(comp): 0}
        queue = [min(comp)]
        for x in queue:
            for y in g.block(x, comp):
                if y not in code:
                    code[y] = 1-code[x]
                    queue.append(y)
                elif code[y] == code[x]:
                    return None
        a = {x for x in comp if not code[x]}
        pair = (a, comp-a)
        row = {}
        for v in sizes:
            for j in (0, 1):
                g.log.dp += 1
                w = v+len(pair[j])
                if w <= t:
                    row[w] = (v, j)
        shores.append(pair)
        history.append(row)
        sizes = list(row)
    if t not in sizes:
        return None
    chosen = set()
    for pair, row in zip(reversed(shores), reversed(history)):
        t, j = row[t]
        chosen.update(pair[j])
    return [chosen, vs-chosen]


def route(g, root, targets, active):
    prev, q = {root: None}, [root]
    for x in q:
        if x in targets:
            path = [x]
            while prev[x] is not None:
                x = prev[x]
                path.append(x)
            return path[::-1]
        for y in g.block(x, active):
            if y not in prev:
                q.append(y)
                prev[y] = x
    return []


def circuit(g, comp):
    # In a regular component take an end block by minimizing a branch.
    sides = ((len(w), cut, sorted(w)) for cut in sorted(comp) for w in g.parts(comp-{cut}))
    _, cut, row = min(sides)
    pool = set(row) | {cut}
    edge = next(((x, y) for x, y in g.arcs(pool)
                 if g.adj[x].intersection(g.adj[y], pool)), None)
    if edge:
        base = set(edge)
        for x in sorted(pool-base):
            if len(g.block(x, base)) == len(base):
                base.add(x)
    else:
        cycles = []
        for x, y in g.arcs(pool):
            for z in g.block(x, pool-{y}):
                path = route(g, y, {z}, pool-{x})
                if path:
                    cycles.append([x]+path)
        cyc = min(cycles, key=len)
        if len(cyc)%2 == 0:
            return cyc
        base = set(cyc)
    for x in sorted(pool-base):
        contacts = g.block(x, base)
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
    choices = []
    for x, y in combinations(sorted(exterior), 2):
        cx, cy = g.block(x, base), g.block(y, base)
        if cx and cy and cx != cy:
            path = route(g, x, {y}, exterior)
            if path:
                choices.append([cx[0]]+path+[cy[0]])
    path = min(choices, key=len)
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
    comp = next(block for block in g.parts(vs) if root in block)
    walk = [root]
    if len(g.adj[root]) >= r:
        low = {x for x in comp if len(g.adj[x]) < r}
        if low:
            walk = route(g, root, low, comp)
        else:
            ring = circuit(g, comp)
            check(len(ring)%2 == 0 and len(ring) == len(set(ring)) and
                  len(g.block(ring[0], ring)) == 2 and
                  all(g.linked(v, w) for v, w in zip(ring, ring[1:]+ring[:1])), "even circuit")
            walk = route(g, root, {ring[0]}, comp)+(ring[1:]+ring[:1])*(len(ring)-1)
            g.log.rotations += 1
    for j, x in enumerate(walk):
        if j:
            color[walk[j-1]] = color.pop(x)
        forbid = {color[y] for y in g.block(x, vs)}
        for i in range(r):
            if i not in forbid:
                color[x] = i
                out = [set() for _ in groups]
                for y in color:
                    out[color[y]].add(y)
                check(proper_sets(g, vs, out), "hole propriety")
                return out
    raise Rejected("stuck hole")


def edits(g, vs, parts, s):
    # Candidate full classes within three changes of one original class.
    for x in parts:
        if len(x) == s-1:
            for u in sorted(vs-x):
                yield x | {u}
            for v in sorted(x):
                for u, w in combinations(sorted(vs-x), 2):
                    yield (x-{v}) | {u, w}
        elif len(x) == s:
            yield x
            for v in sorted(x):
                for u in sorted(vs-x):
                    yield (x-{v}) | {u}
        elif len(x) == s+1:
            for v in sorted(x):
                yield x-{v}
            for v, w in combinations(sorted(x), 2):
                for u in sorted(vs-x):
                    yield (x-{v, w}) | {u}


def three(g, vs, parts, s):
    for candidate in edits(g, vs, parts, s):
        g.log.attempts += 1
        if free(g, candidate):
            rest = orient(g, vs-candidate, s)
            if rest is not None:
                return [candidate]+rest
    raise Rejected("triple repair")


def four_one(g, vs, short):
    # Only the short class is accessible. The payer set may be uncolored.
    base = set(short)
    pay = vs-base

    def solos(c):
        return [x for x in g.block(c, pay) if len(g.block(x, base)) == 1]

    def use(c, v, w):
        # This is the only smaller-palette coloring call in a four-color repair.
        seq = sorted(pay-{v})
        rank = {x: i for i, x in enumerate(seq)}
        g.log.children += 1
        out = exact(len(seq), [(rank[x], rank[y]) for x, y in g.arcs(set(seq))], 3)
        check(out is not None, "deletable payer")
        groups = [{x for x in seq if out[rank[x]] == i} for i in (1, 2, 3)]
        x = (base-{c}) | {v}
        free_group = next((group for group in groups if not g.block(c, group)), None)
        if free_group is not None:
            free_group.add(c)
            return [x]+groups
        group = next(row for row in groups if w in row)
        check(g.block(c, group) == [w], "unique replacement")
        group.remove(w)
        group.add(c)
        return [x | {w}]+groups

    def double(z):
        c = g.block(z, base)[0]
        other = next((w for w in solos(c) if w != z and not g.linked(z, w)), None)
        return c, other

    for _ in range(len(vs)+1):
        block = next((w for w in g.parts(pay) if obstruction(g, w, 3)), None)
        if block is None:
            for c in sorted(base):
                for v, w in combinations(solos(c), 2):
                    if not g.linked(v, w):
                        return use(c, v, w)
            raise Rejected("four-color solo count")
        check(len(block) == 6, "subcubic biclique")
        unused = set(base)
        for v in sorted(block):
            c, w = double(v)
            if w is not None:
                return use(c, v, w)
        v = min(block)
        for _ in range(len(base)):
            c, w = double(v)
            if w is not None:
                return use(c, v, w)
            check(c in unused, "fresh exchange")
            unused.remove(c)
            g.log.cleanings += 1
            base.remove(c)
            pay.remove(v)
            base.add(v)
            pay.add(c)
            check(free(g, base) and all(g.block(z, base) for z in pay), "payer coverage")
            block = next(u for u in g.parts(pay) if c in u)
            if obstruction(g, block, 3) is None:
                break
            v = next((y for y in g.block(c, block) if g.block(y, unused)), None)
            check(v is not None, "fresh biclique contact")
            g.log.replacements += 1
        else:
            raise Rejected("exchange chain")
    raise Rejected("biclique budget")


def four_two(g, vs, short, full):
    # Mark the vertices able to move into the unchanged vacancy.
    x = set(full)
    pay = vs-(x | short)
    marked = set(v for v in x if not g.block(v, short))
    check(marked, "missing mark")
    h = g
    history = []
    while True:
        q = len(x)
        check(marked <= x and len(pay) == 2*q+1, "triangle order")
        nb = {z: h.block(z, x) for z in sorted(pay)}
        v = next((z for z in nb if not nb[z] or (len(nb[z]) == 1 and nb[z][0] in marked)),
                 None)
        if v is not None:
            move = min(marked) if not nb[v] else nb[v][0]
            pair = orient(h, pay-{v}, q)
            check(pair is not None, "two-color deletion")
            result = [(x-{move}) | {v}]+pair
            break
        solo = {c: [z for z in nb if nb[z] == [c]] for c in sorted(x-marked)}
        triangle = next(((c, v, w) for c in solo for v, w in combinations(solo[c], 2)
                         if h.linked(v, w)), None)
        if triangle is not None:
            c, v, w = triangle
            history.append((h, list(triangle)))
            g.log.triangles += 1
            x.remove(c)
            pay -= {v, w}
            ports = [h.block(y, pay) for y in (v, w)]
            h = Network(g.n, h.arcs(x | pay), g.log)
            if all(ports):
                a, b = ports[0][0], ports[1][0]
                if not h.linked(a, b):
                    h.add(a, b)
            continue
        move = min(marked)
        c = next(c for c in solo if len(solo[c]) >= 2)
        for v, w in combinations(solo[c], 2):
            pair = orient(h, (pay-{v, w}) | {c}, q)
            if pair is not None:
                result = [(x-{move, c}) | {v, w}]+pair
                break
        else:
            raise Rejected("two-solo orientation")
        break
    for h, triangle in reversed(history):
        restore(h, ("direct", triangle), result)
    return [short | {move}]+result


def four_three(g, parts, s, first, last, others):
    # Make both full classes direct donors.
    p = [row.copy() for row in parts]
    donors = [(i, x) for i in others for x in sorted(p[i]) if not g.block(x, p[first])]
    check(donors, "direct donor")
    if len({i for i, _ in donors}) == 1:
        i, x = donors[0]
        p[first].add(x)
        p[i].remove(x)
        others = [first, next(j for j in others if j != i)]
        first = i
    small, large = p[first], p[last]
    a, b = (p[i] for i in others)

    def solve_by_export(x, helper, big):
        # Either export directly or send a helper witness to the short class first.
        witness = min(v for v in helper if not g.block(v, small))
        for v in sorted(big):
            if not g.block(v, small):
                return [small | {v}, x, helper, big-{v}]
            if not g.block(v, x):
                z = min(u for u in x if not g.block(u, small))
                return [small | {z}, (x-{z}) | {v}, helper, big-{v}]
        for z in sorted(x):
            if not g.block(z, small):
                outer = [small | {z}, helper]
            elif not g.block(z, helper):
                outer = [small | {witness}, (helper-{witness}) | {z}]
            else:
                continue
            pair = orient(g, (x | big)-{z}, s)
            if pair is not None:
                return outer+pair
        return None

    for x, helper in ((a, b), (b, a)):
        out = solve_by_export(x, helper, large)
        if out is not None:
            return out
    g.log.hall += 1
    flip, paths, lists = [], [], []
    for block in g.parts(large | b):
        starts = [u for u in sorted(block & large) if len(g.block(u, a)) == 2]
        if not starts:
            continue
        check(len(starts) == 1 and len(block & large) == len(block & b), "helper path")
        end = next(u for u in sorted(block & b) if len(g.block(u, large)) == 1)
        if len(g.block(end, a)) == 1:
            flip.append(block)
        else:
            paths.append((block, starts[0]))
            lists.append(sorted(set(g.block(end, a)+g.block(starts[0], a))))
    matches = distinct(lists)
    check(matches is not None, "helper matching")
    for (block, u), x in zip(paths, matches):
        if not g.linked(u, x):
            flip.append(block)
    for block in flip:
        large, b = (large-block) | (b & block), (b-block) | (large & block)
    out = solve_by_export(a, b, large)
    check(out is not None, "matched surplus")
    return out


def four(g, vs, parts, s, first, last, access):
    others = [i for i in access if i != first]
    g.log.four[len(others)] += 1
    if not others:
        answer = four_one(g, vs, parts[first])
        check(proper_sets(g, vs, answer), "four-color cleaning")
        if is_near(answer):
            return try_moves(g, vs, answer, s, True)
        return answer
    if len(others) == 1:
        return four_two(g, vs, parts[first], parts[others[0]])
    return four_three(g, parts, s, first, last, others)


def try_moves(g, vs, parts, s, improved=False):
    # The move digraph is searched backwards from the vacancy.
    r = len(parts)
    first = next(i for i in range(r) if len(parts[i]) == s-1)
    last = next(i for i in range(r) if len(parts[i]) == s+1)
    q, arcs = [first], {first: None}
    for j in q:
        for i in range(r):
            if i in arcs:
                continue
            v = next((x for x in sorted(parts[i]) if not g.block(x, parts[j])), None)
            if v is not None:
                arcs[i] = j, v
                q.append(i)
    if improved:
        check(len(q) >= 2, "strict access gain")
    if last in arcs:
        g.log.paths += 1
        i = last
        while i != first:
            j, x = arcs[i]
            parts[i].remove(x)
            parts[j].add(x)
            i = j
        return parts
    if r == 3:
        return three(g, vs, parts, s)
    if r == 4 and max(g.degrees(vs).values()) <= 4:
        return four(g, vs, parts, s, first, last, q)
    for vacancy in q:
        trial = [row.copy() for row in parts]
        i = vacancy
        if i != first:
            g.log.reroots += 1
        while i != first:
            j, x = arcs[i]
            trial[i].remove(x)
            trial[j].add(x)
            i = j
        check(is_near(trial) and proper_sets(g, vs, trial), "vacancy shift")
        answer = local_patch(g, trial, s, vacancy, last)
        if answer is not None:
            return answer
    raise ConstructionGap("no local repair")


def local_patch(g, parts, s, first, last):
    r = len(parts)
    pair = orient(g, parts[first] | parts[last], s)
    if pair is not None:
        parts[first], parts[last] = pair
        return parts
    # Polynomial sufficient test on three affected classes.
    for i in range(r):
        if i in (first, last):
            continue
        sub = [parts[first], parts[i], parts[last]]
        union = set().union(*sub)
        for u in edits(g, union, sub, s):
            g.log.attempts += 1
            if free(g, u):
                pair = orient(g, union-u, s)
                if pair is not None:
                    parts[first], parts[i], parts[last] = [u]+pair
                    return parts
    return None


def by_edges(g, vs, r, s):
    h = Network(g.n, [], g.log)
    parts = [set(sorted(vs)[i*s:(i+1)*s]) for i in range(r)]
    for x, y in g.arcs(vs):
        g.log.edges += 1
        h.add(x, y)
        if not any(x in u and y in u for u in parts):
            continue
        # A large degree at one end makes the other end low.
        root = x if len(h.adj[x]) <= len(h.adj[y]) else y
        parts = insert_hole(h, vs, parts, root)
        if any(len(u) != s for u in parts):
            g.log.near += 1
            check(sorted(map(len, parts)) == [s-1]+[s]*(r-2)+[s+1], "near sizes")
            parts = try_moves(h, vs, parts, s)
        check(proper_sets(h, vs, parts) and all(len(u) == s for u in parts),
              "edge restart")
    return parts


def distinct(allowed):
    # Alternating-path matching with a fresh augmentation at every list.
    right = {}
    for i in range(len(allowed)):
        prev = {}
        q = [i]
        dest = None
        for v in q:
            for c in allowed[v]:
                if c in prev:
                    continue
                prev[c] = v
                if c not in right:
                    dest = c
                    break
                q.append(right[c])
            if dest is not None:
                break
        if dest is None:
            return None
        while True:
            u = prev[dest]
            old = next((x for x in right if right[x] == u), None)
            right[dest] = u
            if old is None:
                break
            dest = old
    ans = [0]*len(allowed)
    for c, v in right.items():
        ans[v] = c
    return ans


def kr(g, vs, r):
    # A clique member has at most two additional neighbors.
    for x in sorted(vs):
        row = g.block(x, vs)
        if not r-1 <= len(row) <= r+1:
            continue
        for missing in combinations(row, len(row)-(r-1)):
            clique = [x]+[y for y in row if y not in missing]
            if all(g.linked(y, z) for y, z in combinations(clique, 2)):
                return clique
    return []


def narrow(g, vs, r):
    # Return one smaller graph together with a lift record, or no reduction.
    d = g.degrees(vs)
    x = next((v for v in sorted(vs) if d[v] == 2*r-2), None)
    if x is not None:
        nb = g.block(x, vs)
        edge = next(((u, v) for u, v in combinations(nb, 2) if g.linked(u, v)), None)
        g.log.fold += 1
        if edge:
            group = [x]+list(edge)+[v for v in nb if v not in edge][:r-3]
            rest = vs-set(group)
            return Network(g.n, g.arcs(rest), g.log), rest, ("direct", group)
        twins = list(zip(nb[::2], nb[1::2]))
        image = {v: u for u, v in twins}
        rest = vs-{x}-set(image)
        h = Network(g.n, [], g.log)
        for u, v in g.arcs(vs-{x}):
            a, b = image.get(u, u), image.get(v, v)
            if not h.linked(a, b):
                h.add(a, b)
        return h, rest, ("fold", (x, twins))
    group = kr(g, vs, r)
    if group:
        g.log.cliques += 1
        rest = vs-set(group)
        ports = [g.block(v, rest) for v in group]
        h = Network(g.n, g.arcs(rest), g.log)
        if all(ports):
            check(all(len(port) == 1 for port in ports), "port arity")
            portset = sorted({v[0] for v in ports})
            for x, y in combinations(portset, 2):
                trial = Network(g.n, h.arcs(rest), g.log)
                if not trial.linked(x, y):
                    trial.add(x, y)
                if not any(obstruction(trial, w, r) for w in trial.parts(rest)):
                    h = trial
                    break
            else:
                raise Rejected("no good ports")
        return h, rest, ("direct", group)
    return None


def restore(g, record, parts):
    r = len(parts)
    kind, info = record
    if kind == "direct":
        lists = [[i for i in range(r) if not g.block(v, parts[i])] for v in info]
        labels = distinct(lists)
        check(labels is not None, "clique lift")
        for v, c in zip(info, labels):
            parts[c].add(v)
        return
    x, twins = info
    fixed = [next(i for i in range(r) if u in parts[i]) for u, _ in twins]
    for u, _ in twins:
        parts[next(i for i in range(r) if u in parts[i])].remove(u)
    lists = [[i for i in range(r) if i not in fixed]]
    lists.extend([i for i in range(r) if not g.block(u, parts[i]) or not g.block(v, parts[i])]
                 for u, v in twins)
    tags = distinct(lists)
    check(tags is not None, "pair lift")
    parts[tags[0]].add(x)
    for (u, v), old, extra in zip(twins, fixed, tags[1:]):
        if g.block(u, parts[extra]):
            u, v = v, u
        parts[extra].add(u)
        parts[old].add(v)


def build(g, vertices, r):
    vs = set(vertices)
    if len(vs) <= r:
        return [{v} for v in sorted(vs)]+[set() for _ in range(r-len(vs))]
    pad = set(range(g.n, g.n+(-len(vs))%r))
    h = Network(g.n+len(pad), g.arcs(vs)+list(combinations(sorted(pad), 2)), g.log)
    vs.update(pad)
    stack = []
    while True:
        size = len(vs)
        check(size%r == 0 and size >= r, "padded order")
        s = size//r
        bound = h.order_bound(vs)
        check(bound <= 2*r and not any(obstruction(h, v, r) for v in h.parts(vs)),
              "subgraph admissibility")
        if s == 1:
            parts = [{v} for v in sorted(vs)]
            break
        if s == 2:
            parts = pairing(h, vs, r)
            break
        if bound < 2*r:
            ids = sorted(vs)
            rank = {x: i for i, x in enumerate(ids)}
            tally = Counts()
            labels = equitable(size, [(rank[x], rank[y]) for x, y in h.arcs(vs)], r, tally)
            g.log.strict += 1
            g.log.probes += tally.probes
            parts = [set() for _ in range(r)]
            for x, c in zip(ids, labels):
                parts[c-1].add(x)
            break
        step = narrow(h, vs, r)
        if step is None:
            parts = by_edges(h, vs, r, s)
            break
        new, rest, record = step
        check(len(rest) == size-r, "reduction drop")
        stack.append((h, vs, record))
        g.log.reductions += 1
        h, vs = new, rest
    while stack:
        h, vs, record = stack.pop()
        restore(h, record, parts)
        check(all(len(u)*r == len(vs) for u in parts) and proper_sets(h, vs, parts),
              "lift verification")
    for group in parts:
        group.difference_update(pad)
    check(proper_sets(g, vertices, parts), "restricted coloring")
    return parts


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


def remove_template(g, order, rows, left, t, edges):
    # A connected ordering lets each nonroot image follow one earlier edge.
    if t > len(order):
        return
    adj = [bytearray(t) for _ in range(t)]
    for x, y in edges:
        adj[x][y] = adj[y][x] = 1
    degree = list(map(sum, adj))
    plan, parent = [], []
    while len(plan) < t:
        v = max((x for x in range(t) if x not in plan),
                key=lambda x: (sum(adj[x][u] for u in plan), degree[x]))
        parent.append(next((u for u in plan if adj[v][u]), None))
        plan.append(v)
    images = [-1]*t

    def extend(i, x):
        g.log.blocks += 1
        v = plan[i]
        if x in images or len(rows[x]) < degree[v]:
            return False
        if any(g.linked(images[u], x) != adj[v][u] for u in plan[:i]):
            return False
        images[v] = x
        if i+1 == t:
            for u in images:
                left[u] = 0
            found = True
        else:
            found = any(extend(i+1, y) for y in rows[images[parent[i+1]]] if left[y])
        images[v] = -1
        return found

    # Deletion cannot create an induced copy with a previously failed root.
    for u in order:
        if left[u]:
            extend(0, u)


def clique_candidates(g, order, rows, left, r):
    """List all surviving r-cliques, allowing repetitions across roots."""
    candidates = []
    for v in order:
        if not left[v]:
            continue
        nb = [x for x in rows[v] if left[x]]
        if len(nb) < r-1:
            continue
        if len(nb) == r-1:
            if all(g.linked(p, q) for p, q in combinations(nb, 2)):
                candidates.append([v]+nb)
            continue
        check(len(nb) == r, "clique degree")
        omit = None
        for p, q in combinations(nb, 2):
            if not g.linked(p, q):
                if omit is None:
                    omit = [p, q]
                else:
                    omit = [w for w in omit if w == p or w == q]
        check(omit is not None, "forbidden closed clique")
        for w in omit:
            candidates.append([v]+[x for x in nb if x != w])
    return candidates


def rigid(g, vs, r):
    # Only called on r-colorable inputs of order divisible by r.
    g.log.rigid += 1
    order = sorted(vs)
    rows = [None]*g.n
    for v in order:
        rows[v] = g.block(v, order)
        if len(rows[v]) > r:
            return False
    left = flags(g.n, order)
    for t, edges in patterns(r):
        remove_template(g, order, rows, left, t, edges)
    for clique in clique_candidates(g, order, rows, left, r):
        if all(left[v] for v in clique):
            for v in clique:
                left[v] = 0
    return not any(left)


def classify(g, n, r):
    check(n >= 1 and r >= 3, "equality parameters")
    nodes = range(n)
    rows = [g.block(x, nodes) for x in nodes]
    check(all(len(rows[x])+len(rows[y]) <= 2*r for x in nodes for y in rows[x] if x < y),
          "equality Ore bound")
    special, rest = [], []
    seen = bytearray(n)
    for root in nodes:
        if seen[root]:
            continue
        w = [root]
        seen[root] = 1
        for x in w:
            for y in rows[x]:
                if not seen[y]:
                    seen[y] = 1
                    w.append(y)
        w.sort()
        item = obstruction(g, w, r)
        if item is None:
            rest.append(w)
        elif item[0] == "clique":
            return False, [item], []
        else:
            special.append(item)
    if len(special) == 1 and n%r == 0:
        if rigid(g, [x for w in rest for x in w], r):
            return False, special, rest
    return True, special, rest


def decision(n, edges, r, log=None):
    """Exact deterministic cubic decision with quadratic space."""
    parameters(n, r, 3, "equality parameters")
    ledger = Ledger() if log is None else log
    g = DecisionGraph(n, edges, ledger)
    yes = r >= n or classify(g, n, r)[0]
    ledger.validate_decision(n)
    return yes


def labels_of(parts):
    return {x: i for i, z in enumerate(parts) for x in z}


def classes_of(f, r):
    parts = [set() for _ in range(r)]
    for x in f:
        parts[f[x]].add(x)
    return parts


def is_near(parts):
    r = len(parts)
    s = sum(map(len, parts))//r
    return sorted(map(len, parts)) == [s-1]+[s]*(r-2)+[s+1]


def solo_digest(g, vs, f, r):
    out, inc = {}, {x: [] for x in vs}
    for x in sorted(vs):
        contact = [[] for _ in range(r)]
        for y in g.block(x, vs):
            contact[f[y]].append(y)
        out[x] = []
        for j in range(r):
            if j != f[x] and not contact[j]:
                return classes_of({**f, x: j}, r), None
            if len(contact[j]) == 1:
                y = contact[j][0]
                inc[y].append(x)
                out[x].append(y)
    for v in sorted(vs):
        for x, y in combinations(inc[v], 2):
            if g.linked(x, y):
                continue
            for z in (x, y):
                if all(f[t] != f[z] or t in (x, y) for t in g.block(v, vs)):
                    return classes_of({**f, x: f[v], y: f[v], v: f[z]}, r), None
    return None, out


def trial_swaps(g, vs, f, r, depth):
    g.log.nudges += 1
    result, out = solo_digest(g, vs, f, r)
    if result is not None or depth == 0:
        return result
    for x in sorted(vs):
        for y in out[x]:
            if x < y and x in out[y]:
                next_f = {**f, x: f[y], y: f[x]}
                result = trial_swaps(g, vs, next_f, r, depth-1)
                if result is not None:
                    return result
    return None


def three_cycle(g, vs, f):
    _, out = solo_digest(g, vs, f, 3)
    check(all(len(out[x]) == 1 for x in vs), "unit digraph")
    todo = set(vs)
    cycles = []
    while todo:
        seq, v = [], min(todo)
        while v in todo:
            seq.append(v)
            todo.remove(v)
            v = out[v][0]
        check(v == seq[0], "cycle partition")
        cycles.append(seq)
    for seq in cycles:
        h = dict(f)
        for x in seq:
            h[x] = f[out[x][0]]
        result = trial_swaps(g, vs, h, 3, 2)
        if result is not None:
            return result
    for seq in cycles:
        for j in range(len(seq)):
            a = seq[j:]+seq[:j]
            x, y = a[:2]
            p, q = (next(z for z in g.block(w, vs) if z not in a) for w in (x, y))
            b = next(row for row in cycles if p in row)
            b = b[b.index(p):]+b[:b.index(p)]
            if q not in b:
                continue
            h = {**f, x: f[y], y: f[x], p: f[x]}
            for v in b[b.index(q):]:
                h[v] = f[out[v][0]]
            sets = classes_of(h, 3)
            if proper_sets(g, vs, sets) and len(set(map(len, sets))) == 1:
                result = trial_swaps(g, vs, h, 3, 0)
                if result is not None:
                    return result
    raise Rejected("cycle alternative")


def port_step(g, vs, f, clique, r):
    rest = vs-set(clique)
    h = Network(g.n, g.arcs(rest), g.log)
    base = {x: f[x] for x in rest}
    exits = [g.block(x, rest) for x in clique]
    if not all(exits):
        return h, rest, base
    ports = sorted({w[0] for w in exits})
    for x, y in combinations(ports, 2):
        trial = Network(g.n, h.arcs(rest), g.log)
        if not trial.linked(x, y):
            trial.add(x, y)
        if kr(trial, rest, r+1) or rigid(trial, rest, r):
            continue
        if base[x] != base[y]:
            return trial, rest, base
        a = base[x]
        for u in (x, y):
            forbidden = {base[v] for v in h.block(u, rest)}
            for b in range(r):
                if b != a and b not in forbidden:
                    g.log.port_free += 1
                    return trial, rest, {**base, u: b}
        other = next(base[w] for w in ports if base[w] != a)
        b = next(i for i in range(r) if i not in (a, other))
        chain = []
        u = x
        updated = dict(base)
        while True:
            nxt = [v for v in h.block(u, rest) if base[v] in (a, b)]
            if len(nxt) > 2:
                forbid = {base[v] for v in h.block(u, rest)}
                updated[u] = next(c for c in range(r) if c not in (a, b) and c not in forbid)
                if len(chain)%2:
                    g.log.branch_odd += 1
                else:
                    g.log.branch_even += 1
                break
            chain.append(u)
            updated[u] = b if base[u] == a else a
            nxt = [v for v in nxt if v not in chain]
            if not nxt:
                break
            u = nxt[0]
        if y in chain:
            check(len(chain)%2 and not h.linked(x, y) and updated[x] == updated[y]
                  and is_near(classes_of(updated, r)), "port parity")
            g.log.port_drop += 1
            return h, rest, updated
        if u in chain:
            if len(chain)%2:
                g.log.port_odd += 1
            else:
                g.log.port_even += 1
        return trial, rest, updated
    raise Rejected("port choices")


def square_step(g, vs, f):
    # Look for the square of a six-vertex path before trying mutual switches.
    level = [[x] for x in sorted(vs)]
    for _ in range(5):
        level = [row+[y] for row in level for y in g.block(row[-1], vs)
                 if y not in row and (len(row) < 2 or g.linked(y, row[-2]))]
    if not level:
        return None
    a, b, c, d, e, z = level[0]
    inner = [b, c, d, e]
    rest = vs-set(inner)
    old = dict(f)
    if old[a] == old[z]:
        for cycle in ([a, b, c], [a, b, d, c]):
            new = dict(old)
            for x, y in zip(cycle, cycle[1:]+cycle[:1]):
                new[x] = old[y]
            if proper_sets(g, vs, classes_of(new, 4)):
                old = new
                g.log.square_turns += 1
                break
    check(old[a] != old[z], "square rotation")
    h = Network(g.n, g.arcs(rest), g.log)
    if not h.linked(a, z):
        h.add(a, z)
    return inner, h, rest, {x: old[x] for x in rest}


def small_shift(g, vs, parts):
    r = len(parts)
    if len(vs) == r:
        for x, y in combinations(sorted(vs), 2):
            if not g.linked(x, y):
                f = labels_of(parts)
                f[x] = f[y]
                return classes_of(f, r)
    if len(vs) == 2*r:
        for triple in combinations(sorted(vs), 3):
            if not free(g, triple):
                continue
            used = [u for u in parts if u.intersection(triple)]
            left = set.union(*used)-set(triple)
            other = [u for u in parts if u not in used]
            if len(left) == 1:
                return other+[set(triple), left]
            for x, y in combinations(sorted(left), 2):
                if not g.linked(x, y):
                    return other+[set(triple), {x, y}, left-{x, y}]
    return None


def imbalance(g, vs, parts):
    # Starting from an equal partition, force one unit of imbalance if possible.
    r = len(parts)
    vs = set(vs)
    if rigid(g, vs, r):
        return None
    f, history = labels_of(parts), []
    while True:
        parts = classes_of(f, r)
        check(proper_sets(g, vs, parts), "imbalance input")
        if is_near(parts):
            break
        check(len(set(map(len, parts))) == 1, "imbalance induction")
        comp = g.parts(vs)
        if len(comp) > 1:
            chosen = next((w for w in comp if
                          len(set(map(len, [u & w for u in parts]))) > 1), None)
            if chosen is not None:
                # One component may already contribute unequal counts.
                sub = [u & chosen for u in parts]
                pair = next(((i, j) for i in range(r) for j in range(r)
                             if len(sub[i]) == len(sub[j])+1), None)
                if pair:
                    i, j = pair
                    parts[i], parts[j] = (parts[i]-chosen)|sub[j], (parts[j]-chosen)|sub[i]
                    break
            else:
                block = next(w for w in comp if not rigid(g, w, r))
                history.append(("apart", [u-block for u in parts]))
                g.log.apart += 1
                vs, f = block, {x: f[x] for x in block}
                continue
        local = small_shift(g, vs, parts)
        if local is not None:
            parts = local
            break
        # The degree bound alone gives at most one port per clique vertex.
        clique = kr(g, vs, r) if max(g.degrees(vs).values()) <= r else []
        if clique:
            h, rest, new = port_step(g, vs, f, clique, r)
            history.append(("lists", (g, clique)))
            g.log.clique_steps += 1
            g, vs, f = h, rest, new
            continue
        quick, _ = solo_digest(g, vs, f, r)
        if quick is not None:
            parts = quick
            break
        if r == 4:
            square = square_step(g, vs, f)
            if square is not None:
                inner, h, rest, new = square
                history.append(("lists", (g, inner)))
                g.log.squares += 1
                g, vs, f = h, rest, new
                continue
        local = trial_swaps(g, vs, f, r, 3)
        if local is not None:
            parts = local
            break
        check(r == 3, "regular core alternative")
        parts = three_cycle(g, vs, f)
        break
    while history:
        kind, info = history.pop()
        if kind == "apart":
            parts = [a | b for a, b in zip(parts, info)]
        else:
            h, block = info
            restore(h, ("direct", block), parts)
    check(is_near(parts), "near result")
    return parts


def transfer(tag, r, minus, plus):
    check(tag[0] == "odd" and minus != plus, "biclique transfer")
    a, b = tag[1:]
    out = [set() for _ in range(r)]
    out[minus].add(a[0])
    out[plus].update(b[:3])
    flat = a[1:]+b[3:]
    j = 0
    for i in range(r):
        if i not in (minus, plus):
            out[i].update(flat[j:j+2])
            j += 2
    check(j == len(flat), "shore pairing")
    return out


def exact(n, edges, r, report=False, log=None):
    """If report, allow an obstruction. Otherwise None certifies a negative.
    On unsupported positive inputs a ConstructionGap is distinct from None.
    """
    parameters(n, r, 3, "equality parameters")
    run = Ledger() if log is None else log
    g = Network(n, edges, run)
    if r >= n:
        run.validate(n)
        return list(range(1, n+1))
    ok, odd, other = classify(g, n, r)
    if report and odd:
        run.validate(n)
        return odd[0]
    if not ok:
        run.validate(n)
        return None
    try:
        result = construct(g, r, odd, list(map(set, other)))
    except ConstructionGap:
        run.validate(n)
        raise
    run.validate(n)
    return result


def construct(g, r, odd, other):
    n = g.n
    pieces = [build(g, block, r) for block in other]
    allsets = [set() for _ in range(r)]
    rolled = []
    for piece in pieces:
        order = sorted(range(r), key=lambda i: len(allsets[i]))
        piece.sort(key=len, reverse=True)
        added = [set() for _ in range(r)]
        for i, row in zip(order, piece):
            allsets[i].update(row)
            added[i] = row
        rolled.append(added)
    edges_of_walk = []
    if len(odd) == 1:
        if n%r == 0:
            j = next((i for i, w in enumerate(other) if len(w)%r), None)
            if j is not None:
                p = rolled[j]
                a = max(range(r), key=lambda i: len(p[i]))
                b = min(range(r), key=lambda i: len(p[i]))
                allsets[a] = (allsets[a]-p[a]) | p[b]
                allsets[b] = (allsets[b]-p[b]) | p[a]
            else:
                j = next(i for i, w in enumerate(other) if not rigid(g, w, r))
                z = imbalance(g, other[j], rolled[j])
                check(z is not None and proper_sets(g, other[j], z), "compensator")
                allsets = [(row-other[j]) | patch for row, patch in zip(allsets, z)]
            check(is_near(allsets), "compensation deviation")
        edges_of_walk = [(max(range(r), key=lambda i: len(allsets[i])),
                          min(range(r), key=lambda i: len(allsets[i])))]
    elif odd:
        walk = [i%2 for i in range(len(odd))]
        if len(odd)%2:
            walk[-1] = 2
        edges_of_walk = list(zip(walk, walk[1:]+walk[:1]))
    for tag, (minus, plus) in zip(odd, edges_of_walk):
        delta = transfer(tag, r, minus, plus)
        for row, sub in zip(allsets, delta):
            row.update(sub)
    check(proper_sets(g, set(range(n)), allsets), "output propriety")
    f = labels_of(allsets)
    result = [f[v]+1 for v in range(n)]
    check(max(map(len, allsets))-min(map(len, allsets)) <= 1, "output equity")
    return result


# Independent finite checks. No solver above calls these routines.
lines = []


def emit(*words):
    lines.append(" ".join(map(str, words)))


def gap_test():
    # Inject exhaustion at the component boundary. No natural gap is assumed.
    global build
    original = build
    gap = ConstructionGap("test exhaustion")
    validated = []

    class Observed(Ledger):
        def validate(self, n):
            super().validate(n)
            validated.append((n, self.pairs))

    def stop(g, block, r):
        original(g, block, r)
        raise gap

    try:
        build = stop
        try:
            exact(6, [(i, i+1) for i in range(5)], 3, log=Observed())
        except ConstructionGap as exc:
            check(exc is gap and validated == [(6, 3)], "gap validation order")
        else:
            raise Rejected("lost construction gap")
    finally:
        build = original
    emit("injected ConstructionGap / validated before propagation", 1, len(validated))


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


def check_cliques(g, edges, rows, r):
    # Independent subset test on the input edge list, including forbidden components.
    order = range(g.n)

    def complete(vertices):
        return all(e in edges for e in combinations(vertices, 2))

    def listed(left):
        found = clique_candidates(g, order, rows, left, r)
        check(len(found) <= 2*sum(left), "candidate count")
        return {tuple(sorted(c)) for c in found}

    expected = {s for s in combinations(order, r) if complete(s)}
    forbidden = next((s for s in combinations(order, r+1) if complete(s)), None)
    left = flags(g.n, order)
    if forbidden is None:
        actual = listed(left)
    else:
        try:
            listed(left)
        except Rejected as exc:
            check(str(exc) == "forbidden closed clique", "clique rejection reason")
        else:
            raise Rejected("missed forbidden clique")
        # At most one such component fits. Every r-clique misses one of its vertices.
        actual = set()
        for v in forbidden:
            left[v] = 0
            actual.update(listed(left))
            left[v] = 1
    check(actual == expected, "r-clique enumeration")
    return int(forbidden is not None)


def equality_small():
    graphs = runs = clw = tight = yes = pairs = cliques = odd = 0
    negatives = disagreements = listed = in_range = forbidden = 0
    for n in range(1, 7):
        universe = list(combinations(range(n), 2))
        palettes = range(3, max(n+1, 3)+1)
        oracle = {r: partition_masks(n, r, universe) for r in palettes}
        for mask in range(1 << len(universe)):
            graphs += 1
            e = [edge for j, edge in enumerate(universe) if mask & (1 << j)]
            d = [0]*n
            for x, y in e:
                d[x] += 1
                d[y] += 1
            top = max(d)
            bound = theta(n, e)
            g = DecisionGraph(n, e, Ledger())
            rows = [g.block(x, range(n)) for x in range(n)]
            edge_set = set(e)
            for r in palettes:
                if bound > 2*r:
                    continue
                runs += 1
                clw += int(top <= r)
                tight += int(bound == 2*r)
                if top <= r:
                    forbidden += check_cliques(g, edge_set, rows, r)
                    listed += 1
                    in_range += int(r <= n)
                expected = any(mask & bad == 0 for bad in oracle[r])
                negatives += int(not expected)
                result = decision(n, e, r)
                disagreements += int(result != expected)
                check(result == expected, "partition oracle")
                log = Ledger()
                out = exact(n, e, r, log=log)
                pairs += log.pairs
                check(result == (out is not None), "decision agrees")
                if out is not None:
                    verify_classes(n, e, r, out)
                    yes += 1
                else:
                    cert = exact(n, e, r, report=True)
                    verify_obstruction(n, e, r, cert)
                    if cert[0] == "odd":
                        check(n == 2*r and len(cert[1])%2 == 1, "parity rejection")
                        odd += 1
                    else:
                        check(len(cert[1]) == r+1, "clique rejection")
                        cliques += 1
    check(graphs == 33867 and yes+cliques+odd == runs == 144721, "equality enumeration")
    check(negatives == 60 and disagreements == 0, "oracle totals")
    check(listed == clw == 141872 and in_range == 108005 and forbidden == 44, "clique totals")
    emit("equality labeled graphs / runs / CLW / tight", graphs, runs, clw, tight)
    emit("equality YES / clique NO / parity NO / augmentations", yes, cliques, odd, pairs)
    emit("partition oracle / NO / disagreements", runs, negatives, disagreements)
    emit("clique lists / r <= n / forbidden / disagreements", listed, in_range, forbidden, 0)


def biclique(a, b):
    return a+b, [(x, y) for x in range(a) for y in range(a, a+b)]


def union(*pieces):
    n, es = 0, []
    for size, edges in pieces:
        es.extend((u+n, v+n) for u, v in edges)
        n += size
    return n, es


def pattern_tests():
    # Fixed finite templates only. Enumerate their independent masks and
    # compute the possible sizes of one class in a cover by r classes.
    count = 0
    for r in range(3, 6):
        for n, e in patterns(r):
            g = Network(n, e, Ledger())
            check(max(map(len, g.adj)) <= r and rigid(g, set(range(n)), r), "template")
            full = (1 << n)-1
            sets = [0]
            for v in range(n):
                blocked = sum(1 << u for u in g.adj[v])
                sets += [z+(1 << v) for z in sets if not z & blocked]
            cover = {0}
            for _ in range(r-1):
                cover = {x | y for x in cover for y in sets if not x & y}
            profile = {bin(x).count("1") for x in sets if full-x in cover}
            check(profile == {n//r}, "rigid profiles")
            count += 1
    check(count == 10, "pattern count")
    emit("rigid template profiles", count)


def equality_cases():
    total, runs, negatives, reports, seeded = Ledger(), 0, 0, 0, 0

    def case(graph, r, expected=True, certificate=False):
        nonlocal runs, negatives, reports
        n, e = graph
        log = Ledger()
        check(decision(n, e, r) == expected, "decision case")
        answer = exact(n, e, r, log=log)
        check((answer is not None) == expected, "construction case")
        if expected:
            verify_classes(n, e, r, answer)
        else:
            negatives += 1
        if certificate:
            tag = exact(n, e, r, report=True)
            verify_obstruction(n, e, r, tag)
            reports += 1
        for key, v in vars(log).items():
            if key == "four":
                total.four = [x+y for x, y in zip(total.four, log.four)]
            else:
                setattr(total, key, getattr(total, key)+v)
        runs += 1

    case((5, [(0, 1), (1, 2)]), 1 << 1024)
    for r in range(3, 13):
        bad = biclique(1, 2*r-1)
        complete = list(combinations(range(r+1), 2))
        case((r+1, complete), r, False, True)
        case((r+1, complete[1:]), r)
        case((r+1, complete[2:]), r)
        case(biclique(1, 2*r-2), r)
        for i in range(1, r+1):
            h, e = biclique(i, 2*r-i)
            case((h, e), r, i%2 == 0, i%2 == 1)
            case((h, e[1:]), r)
            if i%2:
                case(union((h, e), bad), r, True, True)
        case(union(bad, (1, [])), r, True, True)
        case(union(bad, (r, list(combinations(range(r), 2)))), r, False, True)
        case(union(bad, (r, [])), r, True, True)
        case(union(bad, bad, bad), r, True, True)
        case(union(*([bad]*5)), r, True, True)
        for t, e in patterns(r):
            case(union(bad, (t, e)), r, False, True)
        # A full-degree star minus one leaf, with distinct second neighbors.
        star = [(0, v) for v in range(1, 2*r-1)]
        case((4*r-3, star+[(v, v+2*r-2) for v in range(1, 2*r-1)]), r)
        case((4*r-3, star+[(1, 2)]+[(v, v+2*r-2) for v in range(3, 2*r-1)]
              +[(2*r-1, 2*r), (2*r, 2*r+1)]), r)
        # A clique with a two-edge path attached at each vertex.
        clique = list(combinations(range(r), 2))
        case((3*r, clique+[(x, x+r) for x in range(r)]
              +[(x+r, x+2*r) for x in range(r)]), r)
        for size in (2*r+1, 4*r+1):
            rim = [(x, (x+1)%size) for x in range(size)]
            case((size+1, rim+[(x, size) for x in range(size)]), (size+3)//2)
    for t in range(4, 25):
        prism = [(x+i, (x+1)%t+i) for x in range(t) for i in (0, t)]
        prism += [(x, x+t) for x in range(t)]
        case((2*t, prism), 3)
        case(union((2*t, prism), biclique(3, 3)), 3, True, True)
    seed = Random(1312)
    for r in range(3, 10):
        for j in range(80):
            n = seed.randrange(2*r+1, 10*r)
            seq = list(combinations(range(n), 2))
            seed.shuffle(seq)
            e, d = [], [0]*n
            for u, v in seq:
                if d[u] < r and d[v] < r:
                    e.append((u, v))
                    d[u] += 1
                    d[v] += 1
            if decision(n, e, r):
                case((n, e), r)
                seeded += 1
    check(total.cliques and total.fold and total.near and total.attempts, "equality coverage")
    emit("equality additional runs / seeded subset / NO / reports", runs, seeded, negatives, reports)
    emit("clique removals / folds / edge additions / near / paths / candidates / DP transitions",
         total.cliques, total.fold, total.edges, total.near, total.paths, total.attempts, total.dp)
    emit("strict calls / circuit uses / template visits / switch trials",
         total.strict, total.rotations, total.blocks, total.nudges)


def local_examples():
    sides = [{0}, {1, 2}, {3, 4, 5}]
    g = Network(6, [e for e in biclique(3, 3)[1] if e != (1, 4)], Ledger())
    vs = set(range(6))
    check(proper_sets(g, vs, three(g, vs, sides, 2)), "small triple")
    # Two directed cycles, each with six vertices.
    e = [(x+i, (x+1)%6+i) for x in range(6) for i in (0, 6)]+[(x, x+6) for x in range(6)]
    g = Network(12, e, Ledger())
    vs = set(range(12))
    f = {x: x%3 if x < 6 else (x-1)%3 for x in vs}
    part = classes_of(f, 3)
    check(proper_sets(g, vs, part), "prism start")
    patch = imbalance(g, vs, part)
    check(is_near(patch) and proper_sets(g, vs, patch), "prism ending")
    hole = insert_hole(g, vs, part, 0)
    check(g.log.rotations and proper_sets(g, vs, hole), "circuit exercise")
    # A 4-regular square and the lift with two distinct endpoints.
    e = [(x, (x+i)%12) for x in range(12) for i in (1, 2)]
    g = Network(12, e, Ledger())
    f = {x: x%4 for x in vs}
    patch = imbalance(g, vs, classes_of(f, 4))
    check(is_near(patch) and proper_sets(g, vs, patch), "square imbalance")
    inner, h, rest, new = square_step(g, vs, f)
    lifted = classes_of(new, 4)
    check(proper_sets(h, rest, lifted), "square restriction")
    restore(g, ("direct", inner), lifted)
    check(proper_sets(g, vs, lifted) and all(len(u) == 3 for u in lifted), "square lift")
    # Ten successive two-vertex cliques with complete consecutive joins.
    e = [(2*j, 2*j+1) for j in range(10)]
    e += [(2*j+a, 2*((j+1)%10)+b) for j in range(10) for a in (0, 1) for b in (0, 1)]
    vs = set(range(20))
    f = {x: (x//2-2*(x%2))%5 for x in vs}
    g = Network(20, e, Ledger())
    patch = imbalance(g, vs, classes_of(f, 5))
    check(is_near(patch) and proper_sets(g, vs, patch) and g.log.nudges > 1, "pair cycle")
    emit("five-color mutual-switch search states", g.log.nudges)
    # The first two candidate ports have equal colors and no free color.
    e = [edge for j in (0, 4, 8) for edge in combinations(range(j, j+4), 2)]
    e += [(8, 5), (9, 0), (10, 4), (11, 6)]
    vs = set(range(16))
    g = Network(16, e, Ledger())
    f = {x: x%4 for x in vs}
    check(proper_sets(g, vs, classes_of(f, 4)) and f[0] == f[4], "port setup")
    h, rest, new = port_step(g, vs, f, [8, 9, 10, 11], 4)
    check(h.linked(0, 4) and new[0] != new[4] and proper_sets(h, rest, classes_of(new, 4)),
          "port edge")
    # A fixed vacancy can fail on both choices of third class.
    e = [(0, 2), (0, 3), (0, 4), (1, 5), (6, 9), (6, 11)]
    e += [(v, u) for v, t in enumerate([0, 29, 34, 28, 28, 34], 6)
          for u in range(6) if t & (1 << u)]
    vs = set(range(12))
    g = Network(12, e, Ledger())
    p = [{0, 1}, {2, 3, 4, 5}, {6, 7, 8}, {9, 10, 11}]
    check(g.order_bound(vs) == 8 and len(g.parts(vs)) == 1 and not kr(g, vs, 4)
          and proper_sets(g, vs, p) and is_near(p), "vacancy example")
    check(local_patch(g, p, 3, 0, 1) is None, "fixed vacancy counterexample")
    patch = try_moves(g, vs, [u.copy() for u in p], 3)
    check(sum(g.log.four) and proper_sets(g, vs, patch) and all(len(u) == 3 for u in patch),
          "rerouted repair")
    verify_classes(12, e, 4, exact(12, e, 4))
    emit("direct tests of triple repair, circuit, imbalance, square, ports and vacancy passed")
    branch_cases(e, p)


def compensation_case(word, r, edges):
    vs = set(range(len(word)))
    g = Network(len(word), edges, Ledger())
    parts = classes_of(dict(enumerate(map(int, word))), r)
    check(proper_sets(g, vs, parts) and all(len(u)*r == len(vs) for u in parts)
          and g.order_bound(vs) <= 2*r, "equal starting partition")
    patch = imbalance(g, vs, parts)
    check(patch is not None and proper_sets(g, vs, patch) and is_near(patch), "lifted imbalance")
    g.log.validate(len(vs))
    return g.log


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
        previous = i
        i += size
    for i, x in enumerate(range(start+core, 4*s)):
        edges.append((core+i//4, x))
        k = 1 if len(parts[1]) < s+1 else (2 if len(parts[2]) < s else 3)
        parts[k].add(x)
    g = Network(4*s, edges, Ledger())
    check(is_near(parts) and proper_sets(g, vs, parts) and max(map(len, g.adj)) == 4
          and not kr(g, vs, 4), "cleaning chain input")
    result = try_moves(g, vs, parts, s)
    check(proper_sets(g, vs, result) and all(len(u) == s for u in result), "cleaning chain lift")
    log = g.log
    check(log.four == [1, 0, 0] and log.children == 1 and log.cleanings == 9
          and log.replacements == 8, "fresh replacement chain")
    return log


def branch_cases(edges, parts):
    apart = compensation_case("012012", 3, [(0, 1), (1, 2), (3, 4), (4, 5), (5, 3)])
    check(apart.apart == 1, "component descent")
    square = compensation_case("0123102301231023", 4,
                               [(i, (i+j)%16) for i in range(16) for j in (1, 2)])
    check(square.squares == square.square_turns == 1, "rotated square descent")

    # A rainbow triangle on 0,1,2 has ports 3,4,5 of colors 0,0,2.
    # The first trial adds 3--4. Vary the alternating walk from 3.
    cases = [("port_free", [(6, 9)]), ("port_even", [(3, 6)]),
             ("port_odd", [(3, 6), (6, 10)]), ("port_drop", [(3, 6), (4, 6)]),
             ("branch_even", [(3, 6), (6, 10), (10, 11), (10, 13)]),
             ("branch_odd", [(3, 6), (6, 10), (6, 12)])]
    cliques, hits = 0, []
    for name, extra in cases:
        e = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5), (3, 5), (4, 8),
             (5, 7), (7, 9), (14, 12), (12, 8), (8, 11), (14, 13)]+extra
        if name != "port_drop":
            e.append((4, 7))
        if name != "branch_even":
            e.extend([(9, 10), (10, 14)])
        log = compensation_case("120002112201012", 3, e)
        check(log.clique_steps == getattr(log, name) == 1, name)
        cliques += log.clique_steps
        hits.append(getattr(log, name))

    clean = cleaning_chain()
    # Raise the maximum degree without creating a K4, forcing generic repair.
    e, p = list(edges), [u.copy() for u in parts]
    for i in range(12, 28, 4):
        e.extend(edge for edge in combinations(range(i, i+4), 2) if edge != (i+2, i+3))
        for j, u in enumerate(p):
            u.add(i+j)
    e.extend([(14, 19), (14, 23), (14, 27)])
    g = Network(28, e, Ledger())
    vs = set(range(28))
    check(g.order_bound(vs) == 8 and max(map(len, g.adj)) == 5 and not kr(g, vs, 4)
          and proper_sets(g, vs, p) and list(map(len, p)) == [6, 8, 7, 7], "vacancy input")
    patch = try_moves(g, vs, p, 7)
    check(g.log.reroots == 1 and g.log.attempts == 3355 and not sum(g.log.four)
          and proper_sets(g, vs, patch) and all(len(u) == 7 for u in patch), "generic vacancy")
    emit("branches component/clique/square/turn", apart.apart, cliques, square.squares,
         square.square_turns, "ports free/even/odd/drop/branch-even/odd", *hits)
    emit("cleanings / replacements / vacancy shifts / edits", clean.cleanings,
         clean.replacements, g.log.reroots, g.log.attempts)


def four_tests():
    seed = Random(327)
    starts = [0]*3
    calls = [0]*3
    child_runs = swaps = removals = matches = 0

    def test(p, e):
        nonlocal child_runs, swaps, removals, matches
        vs = set.union(*p)
        g = Network(len(vs), e, Ledger())
        if kr(g, vs, 4):
            return None
        check(max(g.degrees(vs).values()) <= 4 and proper_sets(g, vs, p) and is_near(p),
              "four-color test input")
        result = try_moves(g, vs, p, len(p[2]))
        check(proper_sets(g, vs, result) and len(set(map(len, result))) == 1, "four-color test")
        for j, amount in enumerate(g.log.four):
            calls[j] += amount
        child_runs += g.log.children
        swaps += g.log.cleanings
        removals += g.log.triangles
        matches += g.log.hall
        return g.log

    for a in (1, 2, 3):
        for _ in range(2500):
            s = seed.randrange(5 if a == 1 else 3, 11)
            p = [set(range(s-1)), set(range(s-1, 2*s)), set(range(2*s, 3*s)),
                 set(range(3*s, 4*s))]
            accessible = [0]+list(range(2, a+1))
            pay = set.union(*(p[i] for i in range(4) if i not in accessible))
            f = labels_of(p)
            d, e = [0]*(4*s), []
            for u in sorted(pay):
                for i in accessible:
                    row = [v for v in sorted(p[i]) if d[v] < 4]
                    v = seed.choice(row)
                    d[u] += 1
                    d[v] += 1
                    e.append(tuple(sorted((u, v))))
            pairs = [(u, v) for u, v in combinations(range(4*s), 2)
                     if f[u] != f[v] and (u, v) not in e]
            seed.shuffle(pairs)
            for u, v in pairs:
                if d[u] < 4 and d[v] < 4 and seed.randrange(3):
                    e.append((u, v))
                    d[u] += 1
                    d[v] += 1
            if test(p, e) is not None:
                starts[a-1] += 1

    # A subcubic biclique amongst payers, with independent additional payers.
    p = [set(range(10)), set(range(10, 22)), set(range(22, 33)), set(range(33, 44))]
    e = [(x, y) for x in (10, 11, 12) for y in (22, 23, 24)]
    e += [(x, 10+x) for x in range(3)]+[(x, 22+x) for x in range(3)]
    e += [(3+j//4, x) for j, x in enumerate(list(range(13, 22))+list(range(25, 44)))]
    check(test(p, e).cleanings > 0, "cleaning exercise")

    # A donor with three adjacent solo pairs.
    p = [set(range(3)), set(range(3, 8)), set(range(8, 12)), set(range(12, 16))]
    e = [(x, 8+x) for x in range(3)]
    for x in range(3):
        u, v, w = 3+x, 12+x, [6, 7, 15][x]
        e.extend([(u, v), (u, 8+x), (v, 8+x), (w, 8+x), (w, 11),
                  (u, (x+1)%3), (v, (x+2)%3), (w, x)])
    check(test(p, e).triangles > 0, "triangle exercise")

    # Three disjoint terminal paths requiring a simultaneous orientation.
    p = [set(range(4)), set(range(4, 10)), set(range(10, 15)), set(range(15, 20))]
    e = [(x, y) for x in (4, 5, 6) for y in (10, 11)]
    e += [(x, y) for x in (7, 8, 9) for y in (15, 16)]
    for i in range(3):
        e.extend([(4+i, 17+i), (7+i, 12+i), (12+i, 17+i), (12+i, 17+(i+1)%3)])
    e.extend([(i%4, x) for i, x in enumerate([4, 5, 6, 7, 8, 9, 12, 13, 14, 17, 18, 19])])
    check(test(p, e).hall > 0, "path matching exercise")
    emit("four-color near tests / seeded / constructed", sum(starts)+3, sum(starts), 3)
    emit("access calls by count / children / cleanings / triangles / matchings", *calls,
         child_runs, swaps, removals, matches)


def main():
    audit()
    emit("semantic and budget negative controls", negative_controls())
    gap_test()
    small()
    quota_cases()
    adversarial()
    equality_small()
    pattern_tests()
    local_examples()
    equality_cases()
    four_tests()
    print("PASS")
    for line in lines:
        print(line)


if __name__ == "__main__":
    main()
