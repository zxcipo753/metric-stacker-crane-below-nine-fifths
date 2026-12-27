"""Finite checks for the symmetric metric Stacker Crane Problem. Python 3.9+, no imports outside the standard library.

Use OMP_NUM_THREADS=1 python3 -IB -W error verify.py. The primal-dual
matching proof and the general tree lemma are analytic. Small odd-set matchings
here use subset DP. All arithmetic on costs and radii uses integers or rationals.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

if not __debug__:
    raise RuntimeError("assertions must be enabled")

C = 200_000
EPS = F(1, 800_000_000)
SCALE = 1 << 12
counts = Counter()
rng = Random(342)


def constants():
    # Check the proof's arithmetic, independently of instance generation.
    assert F(1, 8) - F(2, 64) == F(3, 32) > F(2, 24)
    assert 12 + F(1, 24) <= 13 and 24 + F(1, 24) <= 25
    assert 1 + F(26 * 2, 3) <= 20 and 50 <= 20 * 4
    assert 4 * 24 * 20 <= 2000
    assert 3 + F(2, 64) + 4 < 8
    assert 12 - 8 == 4
    assert 3 + 12 + F(1, 64) < 16 == F(2**10, 64)
    assert 2 * 16 == 32
    assert 10 + 2 * (12 + 32) == 98
    assert 16 + 2000 * 98 <= C and 2000 * 10 <= C
    assert 2 * F(1, 2) * F(1, 2) == F(1, 2)
    assert F(1, 2) - 2 * F(1, 8) == F(1, 4)
    assert 2 - F(1, 16*C) > 0
    assert F(1, 4000*C) == EPS
    assert (F(2, 5)**2) / (5*128*C) == EPS
    for j in range(2001):
        e = F(j, 2000)
        long = 1 + 2*e - e*e/(128*C)
        short = 2 - e/2
        assert min(long, short) <= F(9, 5) - EPS


class Union:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, a):
        while self.p[a] != a:
            self.p[a] = self.p[self.p[a]]
            a = self.p[a]
        return a

    def join(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return False
        self.p[b] = a
        return True


def closure(d):
    for k, row in enumerate(d):
        for a in d:
            b = a[k]
            for j, c in enumerate(row):
                if b + c < a[j]:
                    a[j] = b + c
    return d


def check_metric(d):
    for i, a in enumerate(d):
        assert a[i] == 0 and all(x >= 0 for x in a)
        for j, b in enumerate(d):
            assert a[j] == b[i]
            assert all(x <= a[j]+y for x, y in zip(a, b))


def mst(n, edges, assignment=()):
    u = Union(n)
    for i, j in enumerate(assignment):
        u.join(i, j)
    return [e for e in edges if u.join(e[1]//2, e[2]//2)]


def partition(n, tree, r):
    u = Union(n)
    for w, a, b in tree:
        if w <= r:
            u.join(a//2, b//2)
    return [u.find(i) for i in range(n)]


def band(c):
    assert c >= 2
    r = 1 << (c.bit_length()-2)
    assert 2*r <= c < 4*r
    return r


def scales_and_marks(d, tree):
    n = len(d)//2
    scales = sorted({band(c) for row in d[1::2] for c in row[::2] if c})
    out = {}
    for r in scales:
        label = partition(n, tree, r)
        marks = {u: [] for u in label}
        for a in range(1, 2*n, 2):
            u = label[a//2]
            if any(8*d[a][z] <= r for z, _ in marks[u]):
                continue
            for b in range(2*n):
                if label[b//2] != u and d[a][b] <= 4*r:
                    marks[u].append((a, b))
                    break
        out[r] = (label, marks)
    return out


def hungarian(a):
    # Shortest augmenting paths with row and column potentials.
    n = len(a)
    inf = (1 + max(x for row in a for x in row if x is not None))*(n+2)
    u, v, col, pre = [[0]*(n+1) for _ in range(4)]
    for i in range(1, n+1):
        col[0] = i
        j = 0
        seen = set()
        best = [inf]*(n+1)
        while col[j]:
            seen.add(j)
            k = col[j]
            delta, choice = inf, -1
            for l, x in enumerate(a[k-1], 1):
                if l in seen:
                    continue
                if x is not None and x-u[k]-v[l] < best[l]:
                    best[l], pre[l] = x-u[k]-v[l], j
                if best[l] < delta:
                    delta, choice = best[l], l
            assert 0 <= delta < inf and choice > 0
            for l in range(n+1):
                if l in seen:
                    u[col[l]] += delta
                    v[l] -= delta
                else:
                    best[l] -= delta
            j = choice
        while j:
            col[j] = col[pre[j]]
            j = pre[j]
    p = [-1]*n
    for j in range(1, n+1):
        p[col[j]-1] = j-1
    assert sorted(p) == list(range(n))
    cost = sum(a[i][j] for i, j in enumerate(p))
    assert cost == sum(u[1:])+sum(v[1:])
    for i, row in enumerate(a):
        assert all(x is None or u[i+1]+v[j+1] <= x for j, x in enumerate(row))
    return cost, p


def tour_cost(d, arcs):
    # Explicit directed Euler circuit, followed by shortcutting between services.
    n = len(d)//2
    adj = [[] for _ in d]
    for a, b in arcs:
        adj[a].append((b, -1))
    for i in range(n):
        adj[2*i].append((2*i+1, i))
    stack = [(0, -1)]
    rev = []
    while stack:
        x = stack[-1][0]
        if adj[x]:
            stack.append(adj[x].pop())
        else:
            rev.append(stack.pop())
    seq = rev[::-1]
    assert len(seq) == len(arcs)+n+1 and seq[0][0] == seq[-1][0]
    assert Counter((a, b) for (a, _), (b, e) in zip(seq, seq[1:]) if e < 0) == Counter(arcs)
    assert all((a, b) == (2*e, 2*e+1)
               for (a, _), (b, e) in zip(seq, seq[1:]) if e >= 0)
    order = [i for _, i in seq if i >= 0]
    assert sorted(order) == list(range(n))
    a = sum(d[2*i][2*i+1] for i in order)
    val = a+sum(d[2*order[i-1]+1][2*j] for i, j in enumerate(order))
    assert val <= a+sum(d[x][y] for x, y in arcs)
    return val


def gate_run(d, edges, scales, index, A, W, E, hit):
    n = len(d)//2
    gates = []
    if index:
        for r, (label, marks) in scales.items():
            for u, zs in marks.items():
                if len(zs) >= index:
                    gates.append((r, u, zs[index-1][0], label))
    m = n+len(gates)
    a = [[None]*m for _ in range(m)]
    for i in range(n):
        a[i][:n] = d[2*i+1][::2]
    for k, (r, u, z, label) in enumerate(gates, n):
        a[k][k] = 0
        for i in range(n):
            if label[i] == u:
                a[i][k] = d[2*i+1][z]
            else:
                a[k][i] = d[z][2*i]-r//2
                assert a[k][i] > 0
    L, p = hungarian(a)
    assert 4*L <= 4*E-hit
    assign = []
    used = Counter()
    for i, j in enumerate(p[:n]):
        if j >= n:
            r, u, _, label = gates[j-n]
            assert p[j] < n and label[i] == u != label[p[j]]
            used[r] += 1
            j = p[j]
        assign.append(j)
    assert sorted(assign) == list(range(n))
    arcs = [(2*i+1, 2*j) for i, j in enumerate(assign)]
    c = sum(d[i][j] for i, j in arcs)
    tree = mst(n, edges, assign)
    w = sum(t[0] for t in tree)
    discount = sum(r*b//2 for r, b in used.items())
    assert c <= L+discount and 2*(W-w) >= discount
    # Test the local rank comparison on every threshold interval.
    for r, b in used.items():
        changes = {r//2} | {x for x, _, _ in edges if r//2 < x < r}
        for t in changes:
            u = Union(n)
            for x, a1, b1 in edges:
                if x <= t:
                    u.join(a1//2, b1//2)
            gain = sum(u.join(i, j) for i, j in enumerate(assign))
            assert 2*gain >= b
    for _, i, j in tree:
        arcs.extend([(i, j), (j, i)])
    val = tour_cost(d, arcs)
    assert val <= A+c+2*w <= A+2*W+L
    counts['assignments'] += 1
    counts['gates used'] += sum(used.values())
    counts['multiple scales used'] += int(len(used) > 1)
    counts['nonfirst index used'] += int(index > 1 and bool(used))
    return val, A+c+2*w


def short_tour(d, edges, tree, A, E, W):
    n = len(d)//2
    deg = Counter(x//2 for _, a, b in tree for x in (a, b))
    odd = tuple(i for i in range(n) if deg[i] % 2)
    inf = 1 + sum(row[0] for row in d)*2
    dist = [[0 if i == j else inf for j in range(n)] for i in range(n)]
    path = {}
    for w, a, b in edges:
        i, j = a//2, b//2
        if w < dist[i][j]:
            dist[i][j] = dist[j][i] = w
            path[i, j] = path[j, i] = [(a, b)]
    for k, i, j in product(range(n), repeat=3):
        if dist[i][k]+dist[k][j] < dist[i][j]:
            dist[i][j] = dist[i][k]+dist[k][j]
            path[i, j] = path[i, k]+path[k, j]

    @lru_cache(None)
    def pair(s):
        if not s:
            return 0, []
        choices = []
        for k in range(1, len(s)):
            i, j = s[0], s[k]
            c, h = pair(s[1:k]+s[k+1:])
            choices.append((dist[i][j]+c, path[i, j]+h))
        return min(choices)

    cost, extra = pair(odd)
    assert 2*cost <= E
    ends = [x for _, a, b in tree for x in (a, b)]+[x for a, b in extra for x in (a, b)]
    ports = [[] for _ in d]
    for h, a in enumerate(ends):
        ports[a].append(h)
    mate = {}
    for i in range(n):
        rest = []
        for s in ports[2*i:2*i+2]:
            while len(s) > 1:
                x, y = s.pop(), s.pop()
                mate[x], mate[y] = y, x
            rest += s
        if rest:
            x, y = rest
            mate[x], mate[y] = y, x
    arcs = []
    unused = set(range(len(ends)))
    while unused:
        h = min(unused)
        while h in unused:
            unused.remove(h)
            unused.remove(h ^ 1)
            arcs.append((ends[h], ends[h ^ 1]))
            h = mate[h ^ 1]
    candidates = []
    for ext in (arcs, [(y, x) for x, y in arcs]):
        s = Counter(x for x, _ in ext)
        s.subtract(y for _, y in ext)
        for i in range(n):
            assert -1 <= s[2*i] <= 1 and s[2*i] == -s[2*i+1]
        copies = [(2*i+1, 2*i) for i in range(n) for _ in range(1+s[2*i])]
        candidates.append((sum(d[x][y] for x, y in copies), ext+copies))
    assert sum(p for p, _ in candidates) == 2*A
    val = tour_cost(d, min(candidates)[1])
    assert val <= 2*A+W+cost
    return val


def optimum(d):
    # Exhaustive over cyclic orders, fixing the first request.
    n = len(d)//2
    best, order = None, None
    for p in permutations(range(1, n)):
        q = (0,)+p
        e = sum(d[2*q[i-1]+1][2*j] for i, j in enumerate(q))
        if best is None or e < best:
            best, order = e, q
    return best, [(2*order[i-1]+1, 2*j) for i, j in enumerate(order)]


def check(d0, replay=False):
    check_metric(d0)
    d = [[c*SCALE for c in row] for row in d0]
    n = len(d)//2
    A = sum(d[2*i][2*i+1] for i in range(n))
    E, moves = optimum(d)
    O = A+E
    edges = sorted((d[a][b], a, b) for a, b in combinations(range(2*n), 2)
                   if a//2 != b//2)
    tree = mst(n, edges)
    W = sum(w for w, _, _ in tree)
    assert len(tree) == n-1 and W <= E
    scales = scales_and_marks(d, tree)
    J = max((len(zs) for _, marks in scales.values() for zs in marks.values()), default=0)
    hits = [0]*(J+1)
    P = 0
    ksum = 0
    waste = 0
    for r, (label, marks) in scales.items():
        P += r*sum(map(len, marks.values()))
        ksum += r*(len(marks)-1)
        tails = set()
        mr = 0
        for a, b in moves:
            if 2*r <= d[a][b] < 4*r:
                mr += 1
                u = label[a//2]
                if u != label[b//2] and u not in tails:
                    tails.add(u)
                    j = next(i for i, (z, _) in enumerate(marks[u], 1) if 8*d[a][z] <= r)
                    hits[j] += r
        waste += r*(mr-len(tails))
        changes = {r} | {c for c, _, _ in edges if r < c < 2*r}
        for t in changes:
            k = len(set(partition(n, tree, t)))
            a = sum(d[x][y] > t for x, y in moves)
            assert a-(k-1) >= mr-len(tails)
    assert P <= C*(A+W) and ksum <= 2*W
    if replay:
        replay_packing(d, tree, scales, A, W)
    H = sum(hits)
    assert waste <= E-W and 4*(H+E-W) >= E
    assert sum(i*h for i, h in enumerate(hits)) <= P
    assert H*H <= 2*P*max(hits)
    runs = [gate_run(d, edges, scales, j, A, W, E, h) for j, h in enumerate(hits)]
    long = min(v for v, _ in runs)
    assert 4*long <= 4*(O+2*W)-max(hits)
    assert 128*C*O*(O+2*E-long) >= E*E
    short = short_tour(d, edges, tree, A, E, W)
    assert O <= min(long, short) and 2*short <= 4*O-E
    assert 800_000_000*min(long, short) <= 1_439_999_999*O
    counts['exact instances'] += 1
    counts['improved raw patch bound'] += int(min(cost for _, cost in runs) < runs[0][1])
    counts['improved shortcut long tour'] += int(long < runs[0][0])
    return A, E, W, runs


def exhaustive():
    # Every labelled six-point array with off-diagonal entries 1 or 2 is metric.
    pairs = list(combinations(range(6), 2))
    d = [[0]*6 for _ in range(6)]
    for w in product((1, 2), repeat=len(pairs)):
        for (a, b), x in zip(pairs, w):
            d[a][b] = d[b][a] = x
        check(d)
    assert counts['exact instances'] == 2**15
    # All equality partitions on six terminal occurrences, unit distance across classes.
    def parts(a):
        if len(a) == 6:
            yield a
        else:
            for x in range(2+max(a)):
                yield from parts(a+[x])
    for a in parts([0]):
        check([[int(x != y) for y in a] for x in a])
    assert counts['exact instances'] == 2**15+203
    print('Exhaustive labelled six-terminal cases passed:', counts['exact instances'], flush=True)


def adversarial():
    # Uniform local clusters. One unsatisfied transport of cost 1 per cluster.
    def instance(k, t):
        loc = [(i, x) for i in range(k) for x in (0, 4*t, 4*t, 3*t, 3*t, 4*t)]
        return [[abs(x-y) if i == j else 4*t+4 for i, x in loc] for j, y in loc]
    for t in (8, 16, 64):
        A, E, W, runs = check(instance(2, t), True)
        assert (A, E, W) == (12*t*SCALE, (8*t+8)*SCALE, (4*t+4)*SCALE)
        assert runs[0][1] == A+8*t*SCALE+2*W
        assert min(c for _, c in runs) == A+E
    for k in (2, 3, 7, 100, 10_000, 10**9):
        # Family formulas. These checks use the analytic optimum from the clustered example in the paper.
        a, e, w = F(3*k, 2), k+1, (k-1)*F(k+1, k)
        ratio = (a+k+2*w)/(a+e)
        assert 0 < F(9, 5)-ratio < F(2, k)
    # Uncapped discounts. Two groups of five identical requests, distances
    # scaled by eight, internal cost 8, cross cost 9 and discount 2.
    loc = [(i, j) for i in range(2) for _ in range(5) for j in range(2)]
    d = [[8*int(x != y) if i == j else 9 for i, x in loc] for j, y in loc]
    check_metric(d)
    edges = sorted((d[x][y], x, y) for x, y in combinations(range(20), 2)
                   if x//2 != y//2)
    prices = [[d[2*i+1][2*j]-2*int(i//5 != j//5) for j in range(10)]
              for i in range(10)]
    L, p = hungarian(prices)
    W = sum(w for w, _, _ in mst(10, edges))
    w = sum(x for x, _, _ in mst(10, edges, p))
    c = sum(d[2*i+1][2*j] for i, j in enumerate(p))
    assert (W, w, c, L) == (9, 0, 90, 70) and c+2*w > 2*W+L


def random_cases():
    for n in range(1, 9):
        for rep in range(50):
            if rep % 4 == 0:
                pts = [rng.randrange(1 << rng.randrange(1, 26)) for _ in range(2*n)]
                d = [[abs(i-j) for j in pts] for i in pts]
            elif rep % 4 == 1:
                pts = [(rng.randrange(12), rng.randrange(50)) for _ in range(2*n)]
                d = [[abs(i-x)+abs(j-y) for x, y in pts] for i, j in pts]
            else:
                d = [[0]*(2*n) for _ in range(2*n)]
                for i, j in combinations(range(2*n), 2):
                    d[i][j] = d[j][i] = rng.randrange(1, 10) << rng.randrange(0, 18)
                closure(d)
            check(d, True)
    # Repeated zero requests on a line at separated scales.
    for base in (1024, 2048, 8192):
        pts = [x for j in range(7) for x in (base**j, base**j)]
        check([[abs(x-y) for y in pts] for x in pts], True)


class Forest:
    """Finite simulation of the auxiliary metric trees, including interior cuts."""
    def __init__(self, d):
        self.d = d
        self.anchor = list(range(len(d)))
        self.err = [0]*len(d)
        self.adj = {x: {} for x in self.anchor}
        self.fresh = len(d)

    def length(self):
        return sum(w for x in self.adj for y, w in self.adj[x].items() if x < y)

    def link(self, x, y, w):
        assert x != y and y not in self.adj[x] and w > 0
        self.adj[x][y] = self.adj[y][x] = w

    def unlink(self, x, y):
        w = self.adj[x].pop(y)
        assert self.adj[y].pop(x) == w
        return w

    def split(self, x, y, w):
        length = self.adj[x][y]
        if w == 0:
            return x
        if w == length:
            return y
        assert 0 < w < length
        z = self.fresh
        self.fresh += 1
        self.adj[z] = {}
        self.unlink(x, y)
        self.link(x, z, w)
        self.link(z, y, length-w)
        return z

    def traverse(self, x):
        dist, parent = {x: 0}, {x: None}
        pending = [x]
        while pending:
            u = pending.pop()
            for v, w in self.adj[u].items():
                if parent[u] != v:
                    assert v not in dist
                    dist[v] = dist[u]+w
                    parent[v] = u
                    pending.append(v)
        return dist, parent

    def move(self, x, y, w):
        for i, v in enumerate(self.anchor):
            if v == x:
                self.anchor[i] = y
                self.err[i] += w

    def join(self, i, j):
        x, y = self.anchor[i], self.anchor[j]
        if y in self.traverse(x)[0]:
            return 0
        w = self.d[i][j]+self.err[i]+self.err[j]
        if w:
            self.link(x, y, w)
        else:
            for v in list(self.adj[y]):
                self.link(x, v, self.unlink(y, v))
            del self.adj[y]
            self.move(y, x, 0)
        return w

    def audit(self, error_bound, label=None):
        assert max(self.err) <= error_bound
        locations = set()
        for i, x in enumerate(self.anchor):
            reach, _ = self.traverse(x)
            locations.update(reach)
            for j, y in enumerate(self.anchor):
                if label is not None:
                    assert (label[i//2] == label[j//2]) == (y in reach)
                if y in reach:
                    assert self.d[i][j] <= self.err[i]+reach[y]+self.err[j]
        assert locations == set(self.adj)

    def trim(self, representative, budget):
        # Parallel motion of the leaves towards the interior until time budget.
        nodes = set(self.traverse(self.anchor[representative])[0])
        while budget and len(nodes) > 1:
            tips = [x for x in nodes if len(self.adj[x]) == 1]
            step = min(budget, min(next(iter(self.adj[x].values())) for x in tips))
            if len(nodes) == 2:
                step = min(step, F(next(iter(self.adj[tips[0]].values())), 2))
            assert step > 0
            for x in tips:
                y = next(iter(self.adj[x]))
                z = self.split(x, y, step)
                assert self.unlink(x, z) == step
                self.move(x, z, step)
                del self.adj[x]
                nodes.remove(x)
                nodes.add(z)
            budget -= step
        return nodes

    def exchange(self, a, b, r):
        x, y = self.anchor[a], self.anchor[b]
        w = self.err[a]+self.d[a][b]+self.err[b]
        assert 0 < w < 8*r
        dist, parent = self.traverse(x)
        if y not in dist:
            self.link(x, y, w)
            return 0
        path = [y]
        while path[-1] != x:
            path.append(parent[path[-1]])
        path.reverse()
        assert len(self.adj[x]) == 2 and dist[y] > 12*r
        last = x
        for v in path[1:]:
            if dist[v] >= 12*r:
                z = self.split(last, v, 12*r-dist[last])
                self.unlink(last, z)
                if last != x:
                    del self.adj[last]
                break
            assert len(self.adj[v]) == 2
            self.move(v, x, dist[v])
            self.unlink(last, v)
            if last != x:
                del self.adj[last]
            last = v
        self.link(x, y, w)
        counts['cycle cuts'] += 1
        return 1


def replay_packing(d, tree, scales, A, W):
    groups = defaultdict(list)
    for r, (_, marks) in scales.items():
        if len(marks) >= 2:
            groups[r.bit_length() % 10].append(r)
    total = 0
    for radii in groups.values():
        forest = Forest(d)
        for i in range(0, len(d), 2):
            forest.join(i, i+1)
        last = -1
        for r in sorted(radii):
            label, marks = scales[r]
            k = len(marks)
            if last > 0:
                counts['later scales in class'] += 1
                assert r >= 1024*last
            for w, a, b in tree:
                if last < w <= r:
                    price = forest.join(a, b)
                    assert price <= w+32*max(0, last)
            last = r
            forest.audit(F(r, 64), label)
            L = forest.length()
            # Choose the coloring by conditional expectation, in arbitrary vertex order.
            color = {}
            pairs = [(u, label[y//2]) for u, zs in marks.items() for _, y in zs]
            def expectation4():
                return sum((2 if u not in color else 4*color[u]) *
                           (2 if v not in color else 4*(1-color[v]))//4 for u, v in pairs)
            for u in marks:
                color[u] = 0
                p0 = expectation4()
                color[u] = 1
                if p0 > expectation4():
                    color[u] = 0
            G = sum(color[u]*(1-color[v]) for u, v in pairs)
            assert 4*G >= len(pairs)
            X, chains = [], 0
            for u, zs in marks.items():
                if not color[u]:
                    continue
                nodes = forest.trim(2*label.index(u), 3*r)
                special = {x for x in nodes if len(forest.adj[x]) != 2}
                chains += len(special)-1
                if any(len(forest.adj[x]) > 2 for x in special):
                    counts['branched cores'] += 1
                used = []
                for a, b in zs:
                    if color[label[b//2]]:
                        continue
                    p = forest.anchor[a]
                    dist, _ = forest.traverse(p)
                    if min(dist[x] for x in special) <= 12*r:
                        continue
                    if all(dist[v] > 24*r for v in used):
                        used.append(p)
                        X.append((a, b))
            D = L-forest.length()
            assert 3*r*chains <= 2*D
            assert r*(G-k) <= 24*(D+26*r*chains+50*r*len(X))
            assert r*len(pairs) <= 4*r*k+2000*(D+4*r*len(X))
            joins = 0
            for a, b in X:
                joins += 1-forest.exchange(a, b, r)
                forest.audit(16*r)
            assert joins <= k-1
            assert forest.length() <= L-D-4*r*len(X)+12*r*(k-1)
            forest.audit(16*r)
            total += D+4*r*len(X)
            counts['packing steps'] += 1
    assert total <= 10*A+98*W


def packing_stress():
    # Copies of a tree with links between corresponding sites. The long chains
    # allow many exchanges. Remote copies rejoin after the first pruning.
    for branches in (1, 3, 5):
        for gap in (26, 41):
            loc = []
            for copy in range(4):
                for branch in range(branches):
                    for i in range(4):
                        loc.extend([(copy, branch, i*gap), (copy, branch, (i+1)*gap)])
            def metric(x, y):
                c, b, u = x
                f, e, v = y
                return (abs(u-v) if b == e else u+v) + (3*1024 if c//2 != f//2
                                                          else 3*int(c != f))
            d = [[SCALE*metric(x, y) for y in loc] for x in loc]
            check_metric(d)
            n = len(loc)//2
            edges = sorted((d[x][y], x, y) for x, y in combinations(range(2*n), 2)
                           if x//2 != y//2)
            tree = mst(n, edges)
            W = sum(w for w, _, _ in tree)
            assert W == (6+3*1024)*SCALE
            A = sum(d[i][i+1] for i in range(0, 2*n, 2))
            scales = scales_and_marks(d, tree)
            assert SCALE in scales and 1024*SCALE in scales
            replay_packing(d, tree, scales, A, W)


if __name__ == '__main__':
    constants()
    exhaustive()
    adversarial()
    random_cases()
    packing_stress()
    for key in ('multiple scales used', 'nonfirst index used', 'improved raw patch bound',
                'improved shortcut long tour', 'cycle cuts', 'branched cores',
                'later scales in class'):
        assert counts[key] > 0, key
    for key in sorted(counts):
        print(key, counts[key])
    print('Finite checks passed. Analytic ratio:', F(9, 5)-EPS)
