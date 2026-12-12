"""Deterministic Ore equitable coloring and finite checks. No external data.

equitable(n, edges, k) accepts a simple undirected edge list on range(n).
The result is a list indexed by vertex, with labels in 1,...,k.
See main.tex for the all-orders proof and the accounting model.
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

    def validate(self, n):
        check(self.nodes <= 2*n, "node bound")
        check(self.rounds <= 32*n**4, "round bound")
        check(0 <= self.moves <= self.rounds, "move bound")
        check(self.moves <= self.shifts <= 32*n**5, "shift bound")
        check(self.steps <= 12*n**2, "selection bound")
        check(self.probes <= 256*n**7, "probe bound")


class Graph:
    def __init__(self, n, edges, log):
        self.n = n
        self.log = log
        self.rows = [bytearray(n) for _ in range(n)]
        for x, y in edges:
            check(0 <= x < n and 0 <= y < n and x != y, "edge endpoints")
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


def split(g, vertices, k, d):
    s = g.width
    p = len(vertices)
    first = max(vertices, key=d.__getitem__)
    side = flags(g.n, [first])
    old = None
    streak = 0
    for turn in range(16*p**3):
        g.log.rounds += 1
        parts = [[], []]
        for x in vertices:
            parts[side[x]].append(x)
        check(parts[0] and parts[1], "trivial cut")
        q = [len(u) // s for u in parts]
        r = [len(u) % s for u in parts]
        h = [0] * g.n
        inside = [0] * g.n
        for i in range(2):
            for x in parts[i]:
                for y in parts[i]:
                    inside[x] += g.edge(x, y)
                h[x] = 2*inside[x] - d[x] + k - 2*q[i]
        a, b = map(len, parts)
        phi = (s*sum(d[x] - inside[x] for x in parts[0]) - a*b
               + bonus(s, a) + bonus(s, b))
        check(-p*p <= phi <= p*p, "cut range")
        check(old is None or old == phi, "cut increment")
        move = []
        chosen = []
        gain = 0
        if 0 in q:
            i = q.index(0)
            small, big = parts[i], parts[1-i]
            v = next((x for x in small if h[x] >= 2 and len(small) > 1), None)
            w = next((x for x in big if h[x] > 0), None)
            if v is not None:
                move, gain = [v], s*(h[v]-2)
            elif w is not None:
                move, gain = [w], s*h[w]
            else:
                check(min(d[x] for x in small) >= k-1 and independent(g, small),
                      "short cut")
                for x in small:
                    if d[x] == k:
                        private = [y for y in big if d[y] == k-1 and
                                   d[y]-inside[y] == 1 and g.edge(x, y)]
                        pair = next(((y, z) for y in private for z in private
                                     if y < z and not g.edge(y, z)), None)
                        if pair:
                            move = [x, pair[0], pair[1]]
                            g.log.exchanges += 1
                            break
        else:
            for x in vertices:
                i = side[x]
                delta = s*h[x] - 2*r[i] + 1 - int(len(parts[i]) == s)
                if delta > 0:
                    move, gain = [x], delta
                    break
            if not move:
                for i in range(2):
                    if 2*r[i] > s:
                        chosen, charged = reserve(g, parts[i], k, d, inside, h)
                        limit = 2*r[i] - s
                        if len(charged) > limit:
                            move = charged[:limit+1]
                            gain = potential_gain(s, r[i], [h[x] for x in move])
                            g.log.multi += 1
                        else:
                            check(all(inside[x] <= q[i] and d[x] - inside[x] <= q[1-i]
                                      for x in chosen), "reserve degrees")
                        break
        if not move:
            return parts, q, r, chosen
        check(gain >= 0, "cut move")
        if not gain:
            g.log.ties += 1
            streak += 1
            check(streak <= 3*p, "tie bound")
        else:
            streak = 0
        old = phi + gain
        g.log.moves += 1
        g.log.shifts += len(move)
        for x in move:
            side[x] = 1-side[x]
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
    # Return (shared class, []) or ([], removable k-clique).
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
    check(len(colors) == n and all(1 <= v <= k for v in colors), "color labels")
    check(all(colors[x] != colors[y] for x, y in edges), "monochromatic edge")
    sizes = [0] * min(k, n)
    if k > n:
        check(len(set(colors)) == n, "class sizes")
        return
    for c in colors:
        sizes[c-1] += 1
    check(max(sizes)-min(sizes) <= 1, "class sizes")


def equitable(n, edges, k, counts=None):
    check(n >= 1 and k >= 1, "positive parameters")
    log = Counts() if counts is None else counts
    if k >= n:
        log.validate(n)
        return list(range(1, n+1))
    s = (n+k-1)//k
    size = s*k
    g = Graph(size, edges, log)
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
            parts, q, r, chosen = split(g, v, l, d)
            if 0 in q:
                z, clique = short_side(g, parts, q.index(0), l, d)
                if clique:
                    used = flags(size, clique)
                    stack.append(("extend", clique, l, width, start))
                    stack.append(("color", [x for x in v if not used[x]], l,
                                  width-1, start))
                    continue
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
    print("AST eval/exec/compile/__import__", "/".join(map(str, count)))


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
    num += reject("zero gain", false_cut)
    num += reject("Ore bound", old_short_rule)
    num += reject("adjacent charges", fake_charge)
    bad = Counts()
    bad.shifts = 32*4**5 + 1
    num += reject("shift bound", bad.validate, 4)
    bad = Counts()
    bad.probes = 256*4**7 + 1
    num += reject("probe bound", bad.validate, 4)
    for k in range(1, 5):
        for n, e in [(k+1, list(combinations(range(k+1), 2))),
                     (2*k, [(0, i) for i in range(1, 2*k)])]:
            check(theta(n, e) == 2*k, "equality hypothesis")
            for f in product(range(k), repeat=n):
                if all(f[x] != f[y] for x, y in e):
                    sizes = [f.count(x) for x in range(k)]
                    check(max(sizes)-min(sizes) >= 2, "equality witness")
    print("semantic controls rejected", num, "equality instances exhausted", 8)


def coefficients(f, bounds):
    """Tensor product of forward differences at the origin.

    For each displayed polynomial its per-variable degrees are bounded by
    'bounds'. Nonnegative Newton coefficients certify nonnegativity at every
    nonnegative integer tuple. See the accounting section of main.tex.
    """
    grid = product(*(range(b+1) for b in bounds))
    tab = {x: f(*x) for x in grid}
    for i, b in enumerate(bounds):
        for j in range(1, b+1):
            tab = {x: value if x[i] < j else
                   value-tab[x[:i]+(x[i]-1,)+x[i+1:]]
                   for x, value in tab.items()}
    return list(tab.values())


def symbolic():
    def impossible(x, y, g, v):
        a = x+2
        k = a+1+y
        m = g+2+v
        h = m+x
        p = 2*k-1-a
        return a*((k*m-h-g)*p+k*g)-h*p*p-1

    def capacity(i, j, u, v):
        q, b, r, t = i+1, j+1, u+1, v+1
        k = q+b+1
        m = r+t
        return k*m - need(q, m, r) - need(b, m, t) - 2*(k-2)

    def rounds(z):
        p = z+1
        return 16*p**3-(2*p*p+1)*(3*p+1)

    def probes(z):
        n = z+1
        return 256*n**7 - 32*n**4*6*n**3 - 2*n*32*n**3

    tests = ((impossible, (3, 2, 1, 1)), (capacity, (1, 1, 1, 1)),
             (rounds, (3,)), (probes, (7,)))
    count = 0
    for f, powers in tests:
        values = coefficients(f, powers)
        check(min(values) >= 0, "Newton coefficient")
        count += len(values)
    print("nonnegative Newton coefficients", count, "polynomials", len(tests))


def arithmetic():
    total = 0
    for k in range(3, 25):
        for q in range(1, k-1):
            b = k-1-q
            for r in range(1, 13):
                for t in range(1, 13):
                    m = r+t
                    diff = k*m - need(q, m, r) - need(b, m, t) - 2*(k-2)
                    check(diff == (b-1)*(r-1)+(q-1)*(t-1) >= 0, "slack identity")
                    check((k-1)*(m-1)+2-k > b*(t-2), "next capacity")
                    total += 1
        for m in range(2, 24):
            for h in range(m, m+k-2):
                a = h-m+2
                p = 2*k-1-a
                check(a*m-2*h == (m-2)*(h-m) >= 0, "independent slope")
                for g in range(m-1):
                    check(h*p*p < a*((k*m-h-g)*p+k*g), "count contradiction")
                    total += 1
                for j in range(k-a):
                    check(p > j and p*p >= (p-j)*(p+j), "reciprocal")
    for s in range(2, 80):
        for r in range(1, s):
            check(bonus(s, r+1)-bonus(s, r) == 2*(s-r)-1, "short bonus")
            if 2*r > s:
                j = 2*r-s+1
                check(j <= r and potential_gain(s, r, [1]*j) == j, "batch gain")
                total += 1
    for k in range(2, 21):
        for p in range(2, 25):
            check(2*p*p+1 <= 3*p*p and (2*p*p+1)*(3*p+1) <= 16*p**3,
                  "cut rounds")
            check(32*p**4*6*p**3+2*p*32*p**3 <= 256*p**7, "probe estimate")
            total += 1
    print("integer parameter checks", total)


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
    print("labeled graphs", graphs, "runs", runs, "shifts", moved, "probes", probes)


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
    print("quota instances", calls, "tight-edge charge checked")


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
        check(log.opened > 0, "incidence tree")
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
    check(total.multi and total.ordinary and total.short and total.direct and total.exchanges,
          "branch coverage")
    print("adversarial and seeded runs", runs, "max nodes/rounds/shifts/steps/probes", *peak)
    print("batch moves / short exchanges / openings / peels / backups",
          total.multi, total.exchanges, total.opened, total.peels, total.backups)


if __name__ == "__main__":
    audit()
    negative_controls()
    symbolic()
    arithmetic()
    quota_cases()
    small()
    adversarial()
    print("PASS")
