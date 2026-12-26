#!/usr/bin/env python3
"""Finite checks for the flat-edge classification. Python 3.8+, standard library only.

The infinite-volume estimates, percolation input and road induction are analytic.
No numerical value of the oriented critical probability is assumed.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd


def edge(a, b):
    assert sum(abs(x-y) for x, y in zip(a, b)) == 1
    return tuple(sorted((a, b)))


def bonds(route):
    return [edge(a, b) for a, b in zip(route, route[1:])]


def detours():
    a, b = (0, 0), (1, 0)
    paths = [[a, b], [a, (0, 1), (1, 1), b], [a, (0, -1), (1, -1), b],
             [a, (-1, 0), (-1, 1), (-1, 2), (0, 2), (1, 2),
              (2, 2), (2, 1), (2, 0), b]]
    assert [len(bonds(p)) for p in paths] == [1, 3, 3, 9]
    assert len(set(e for p in paths for e in bonds(p))) == 16
    seen = set()
    for r in range(2, 66):
        ring = ([(x, -r) for x in range(-r, r)] +
                [(r, y) for y in range(-r, r)] +
                [(x, r) for x in range(r, -r, -1)] +
                [(-r, y) for y in range(r, -r, -1)] + [(-r, -r)])
        raw = set(bonds(ring))
        assert len(raw) == 8*r <= 520 and not raw & seen
        seen.update(raw)
    assert 2 - 15*F(1, 4) < 0
    # Layer cake for P(tau>t) = t^(-3/4) for t>=1.
    alpha = F(3, 4)
    assert alpha < 1 and 4*alpha > 2
    assert 1 + F(2)/(4*alpha-2) == 3
    assert 1 - 12*(1-F(9, 10)) == -F(1, 5)
    print("PASS  four disjoint detours, 64 perimeters and tail exponents")


def bypass():
    # Relative origin is the current rightmost point. For the upper bound,
    # allow every unprescribed bond to be open and every old start to be present.
    def outgoing(z):
        x, y = z
        return [(x+1, y), (x, y+1)]

    for A in range(3, 26):
        required = set(bonds([(0, 0), (1, 0), (1, -1), (2, -1)]))
        closed = {edge((0, 0), (0, 1))}
        for z in [(1, 0)] + [(-j, j) for j in range(1, A-1)]:
            closed.update(edge(z, w) for w in outgoing(z))
        front = {(2, -1)}
        for _ in range(A-1):
            required.update(edge(z, w) for z in front for w in outgoing(z))
            front = {w for z in front for w in outgoing(z)}
        assert not required & closed
        assert all(0 <= sum(z) <= A for e in required | closed for z in e)
        assert front == {(x, A-x) for x in range(2, A+2)}
        # Anything starting farther left is automatically below x=2.
        ordinary = {(-j, j) for j in range(A+1)}
        for _ in range(A):
            ordinary = {w for z in ordinary for w in outgoing(z)
                        if edge(z, w) not in closed}
        assert max(x for x, _ in ordinary) <= 1
    print("PASS  bypass compatibility and separation at 23 block heights")


def strip_shortcuts():
    # A linear transverse coordinate, a start arbitrarily near either boundary,
    # and all sign choices of the increments of a coordinate-minimal path.
    count = 0
    for i, j in product(range(-4, 5), repeat=2):
        if not (i or j):
            continue
        for a, b in product(range(-3, 4), repeat=2):
            if not (a or b):
                continue
            steps = [a*(1 if i > 0 else -1)]*abs(i) + [b*(1 if j > 0 else -1)]*abs(j)
            assert sum(abs(x) for x in steps) < 25
            for y0 in range(-25, 26):
                if abs(y0+sum(steps)) > 25:
                    continue
                y = y0
                for step in sorted(steps, reverse=(y0 < 0)):
                    y += step
                    assert abs(y) <= 25
                assert y == y0+a*i+b*j
                count += 1
    # Verify ordered-pair drawdown after a substitution with bounded excursions.
    def drawdown(line):
        peak, drop = line[0], 0
        for value in line:
            peak = max(peak, value)
            drop = max(drop, peak-value)
        return drop

    for line in product(range(5), repeat=5):
        for mid in product((-1, 0, 1), repeat=2):
            new = line[:2] + tuple(line[1]+h for h in mid) + line[3:]
            assert drawdown(new) <= drawdown(line)+2
    assert count == 173120
    print("PASS  {} boundary shortcuts and 28125 drawdown tests".format(count))


def local_product_test():
    # All simple paths across a ladder. Both lower-row edges may be expensive
    # while the cheaper detour consists solely of minimum edges.
    vertices = list(product(range(3), range(2)))
    edges = [edge(u, v) for u, v in combinations(vertices, 2)
             if sum(abs(x-y) for x, y in zip(u, v)) == 1]
    assert len(edges) == 7
    graph = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        graph[u].append((v, i))
        graph[v].append((u, i))

    def paths(u, seen, sofar):
        if u == (2, 0):
            yield sofar
        else:
            for v, i in graph[u]:
                if v not in seen:
                    yield from paths(v, seen | {v}, sofar+(i,))

    words = list(paths((0, 0), {(0, 0)}, ()))
    assert len(words) == 4
    base = tuple(edges.index(e) for e in bonds([(0, 0), (1, 0), (2, 0)]))
    patches = [base, (base[0],), (base[1],),
               tuple(i for i, e in enumerate(edges) if max(x for x, y in e) < 2),
               tuple(i for i, e in enumerate(edges) if min(x for x, y in e) > 0)]
    counts = [0, 0, 0]
    for law, level in [({1: F(13, 20), 5: F(7, 20)}, 1),
                       ({1: F(1, 2), 2: F(1, 4), 5: F(1, 4)}, 2)]:
        q = sum(p for t, p in law.items() if t <= level)
        lo = {t: p/q for t, p in law.items() if t <= level}
        table = {}
        for state in product(law, repeat=len(edges)):
            costs = [sum(state[i] for i in path) for path in words]
            val = min(costs)
            # Upper price and endpoint offsets do not depend on the patch.
            test = min(33, max(0, 4 + 16 - val))
            table[state] = (val, test, [w for w, c in zip(words, costs) if c == val])
        lhs = [F(0) for _ in patches]
        rhs = [F(0) for _ in patches]
        centered = var = second = F(0)
        for state, (old, test, optimizers) in table.items():
            prob = F(1)
            for t in state:
                prob *= law[t]
            counts[0] += 1
            counts[1] += (len(optimizers) > 1)
            density_sum = F(0)
            special = (level == 1 and old == 4 and
                       any(len(w) == 4 and all(state[i] == 1 for i in w)
                           for w in optimizers))
            if special:
                assert all(state[i] > 1 for i in base) or sum(state[i] for i in base) > 4
                counts[2] += 1
            for k, patch in enumerate(patches):
                density = q**(-len(patch)) if all(state[i] <= level for i in patch) else F(0)
                density_sum += density - 1
                rhs[k] += prob * test * (density-1)
                changed = [i for i in patch if state[i] > level]
                for draws in product(lo, repeat=len(changed)):
                    new = list(state)
                    mass = prob
                    for i, t in zip(changed, draws):
                        new[i] = t
                        mass *= lo[t]
                    cost, test2, _ = table[tuple(new)]
                    assert cost <= old and test2 >= test
                    if special and patch == base:
                        assert cost == 2 and test2-test >= 1
                    lhs[k] += mass*(test2-test)
            centered += prob*density_sum
            var += prob*density_sum**2
            second += prob*test**2
        assert lhs == rhs and centered == 0
        assert sum(lhs)**2 <= var * second and lhs[0] > 0
    assert counts == [2315, 203, 12]
    print("PASS  {} weighted ladders, {} ties, {} all-minimum detours".format(*counts))


def link_accounting():
    # (A11) -> (21) with asymmetric clipping, then (27), for signed prices.
    def clip(x, M, Q):
        return min(M, max(-Q*M, x))

    ntest = 0
    for q in range(1, 5):
        Q = q+1
        for M in [1, 2, 4, 8]:
            values = sorted({-3*Q*M, -Q*M-1, -Q*M, -1, 0, 1, M, M+1, 7*M})
            for row in product(values, repeat=q):
                clipped = sum(clip(x, M, Q) for x in row)
                assert clipped <= max(sum(row), -2*M)
                k = sum(x > M for x in row)
                tail = sum(x for x in row if x > M)
                for U in (-20*M, -M, 0, M, M+1, 30*M):
                    rhs = clipped + tail*(U > M) + (1+q*Q)*M*k
                    assert min(sum(row), U) <= rhs
                    ntest += 1
    for z in range(-20, 2049):
        assert sum(2**i for i in range(12) if z > 2**i) <= 2*max(z, 0)
    for beta in [1, 2, 3, 19]:
        T = 24
        for u, v in product(range(-T*beta, T*beta+1, beta), repeat=2):
            x, y = F(u, beta), F(v, beta)
            win = (clip(x, T, 5)+clip(y, T, 5))/2 - clip(min(x, y), T, 5)
            assert win == F(abs(u-v), 2*beta)
            if abs(u-v) > 16:
                assert win > F(8, beta)
    assert ntest == 160920
    print("PASS  {} clipped price comparisons and the saving in (23)".format(ntest))


def records():
    # Scan whole lists including the steps beyond the final level.
    total = 0
    for steps in product(range(-2, 3), repeat=7):
        final = sum(steps)
        old, peak, covered, loss = 0, 0, [], 0
        for step in steps:
            new = old+step
            interval = list(range(peak+1, min(final, new)+1))
            covered.extend(interval)
            loss += max(step, 0)-len(interval)
            peak = max(peak, new)
            old = new
        assert covered == list(range(1, final+1))
        assert loss <= sum(max(-z, 0) for z in steps)
        total += 1
    # Entering and leaving prefixes in a periodic model of adaptive block cuts.
    for period in range(2, 8):
        costs = [((j*j+13*j) % 23)-9 for j in range(period)]
        for b in range(3, 14):
            def choice(i):
                return min((i, i + b//2),
                           key=lambda u: sum(max(costs[t % period], 0)
                                             for t in range(u-1, u+2)))
            total_cost = sum(sum(costs[t % period]
                                 for t in range(choice(i), choice(i+b)))
                             for i in range(period))
            assert total_cost == b*sum(costs)
    assert total == 5**7
    print("PASS  {} ordered record lists and 66 adaptive prefix identities".format(total))


def geometry():
    for q in (80001, 88001, 160001):
        assert (q-1) % 8000 == 0 and gcd(8000, q) == 1
        assert len({(8000*j) % q for j in range(q)}) == q
        assert all((num*8000) % den == 0 for num, den in [(7, 16), (9, 16), (1, 4)])
    # Evaluate the largest admissible s. The inequalities below are monotone
    # in the relevant nonnegative error terms after division by s.
    s = F(1, 10)
    r, d = s/1000, 1-s*s
    assert 9*s/16 + s/50 + s*s/(20*d) < 3*s/5
    assert 9*s/16 + s/50 + 10*r < 3*s/5
    assert 7*s/16 - s/40 - s/4 > s/8
    assert 7*s/16 + s/40 < 9*s/16 - s/50
    assert s/4 > 2*(s/50+2*r) and s/4 > s/50+8*r
    assert s/50 + (s/4)*(1+s/(20*d)) < s/2
    assert s/4 + s/50 + 4*r < s/2
    assert s*s/25 < s/40
    for L in range(10, 201):
        R, a1, b = 4*L, 12*L, 24*L
        assert a1 > 2*(R+L) and b-a1 > 2*R
        assert F(3*(R-L-1)-1, 4) > 1+F(3, 5)
    # (A5) reindexing of rectangles in the two grid coordinates.
    pairs = list(product(range(-3, 4), repeat=2))
    for width in range(1, 19):
        def corner(i, j):
            return (4*width*(i+j), 4*width*(i+2*j))
        for (i, j), (k, l) in combinations(pairs, 2):
            u, v = corner(i, j)
            x, y = corner(k, l)
            assert max(abs(x-u), abs(y-v)) >= 4*width
            if k >= i and l >= j:
                assert min(x-u, y-v) - (width-1) >= 2
    print("PASS  phase cycles, band margins, independence windows and ordered rectangles")


def oriented_slabs():
    """Enumerate two finite truncations of the half-line construction in Section 2."""
    densities = (F(1, 4), F(1, 2), F(3, 4), F(1))
    states = 0
    for k in (1, 2):
        # From x=-2,-1,0 at level 0, a directed step stays at x or goes to x+1.
        bonds_by_level = [[(x, x+d) for x in range(-2, t+1) for d in (0, 1)]
                          for t in range(k)]
        size = sum(map(len, bonds_by_level))
        counts = defaultdict(int)
        for flags in product((0, 1), repeat=size):
            states += 1
            front = {-2, -1, 0}
            pos = 0
            for layer in bonds_by_level:
                front = {v for i, (u, v) in enumerate(layer)
                         if u in front and flags[pos+i]}
                pos += len(layer)
            # Starts farther left cannot beat k-3. Thus flooring the maximum
            # there gives the exact truncated random variable of the half-line.
            r = max(front | {k-3})
            assert k-3 <= r <= k
            counts[(sum(flags), r)] += 1
        for q in densities:
            law = defaultdict(F)
            for (j, r), count in counts.items():
                law[r] += count * q**j * (1-q)**(size-j)
            assert sum(law.values()) == 1
            assert law[k] == q**k
            if k == 1:
                assert sum(x*pr for x, pr in law.items()) <= q
            for h in (1, 2, 3):
                # Failure of h independent straight east paths is necessary.
                assert sum(pr for x, pr in law.items() if x <= k-h) <= (1-q**k)**h
    assert states == 2**6 + 2**14

    # Complete a light set of mass p to q using a bounded extra mass b.
    for i in range(1, 9):
        p = F(i, 10)
        for j in range(i+1, 11):
            b = F(j, 10)-p
            for a in range(1, 6):
                keep = F(a, 5)
                q = p+b*keep
                for D in (2, 5, 17):
                    for cost in range(2, D+1):
                        assert (p+b*keep*cost)/q <= 1+(D-1)*(q-p)/q

    # Count prescribed failure lengths with total at most d.
    for d in range(1, 13):
        numbers = [1] + [0]*d
        for j in range(1, d+1):
            numbers = [sum(numbers[:n+1]) for n in range(d+1)]
            assert sum(numbers) == comb(d+j, j) <= 2**(2*d)
    print("PASS  {} oriented slab configurations, thinning and failure counts".format(states))


def signed_arms():
    """Check (16)-(18), (20) and (A6) on finite arrays, including pauses."""
    # Values of the cumulative excess and of nominal time along each traversal.
    # At a pause a jump of excess need not vanish, but corrected cost is zero.
    times = [F(0), F(0), F(1, 2), F(1), F(1), F(3, 2), F(2)]
    marks = [times.index(j) for j in range(3)]
    assert marks == [0, 3, 6]

    def data(raw, gauges):
        rates = [raw[r]-raw[l]+gauges[i]-gauges[i+1]
                 for i, (l, r) in enumerate(zip(marks, marks[1:]))]
        psi = []
        for j, t in enumerate(times):
            i = min(1, int(t))
            psi.append(gauges[i]+raw[j]-raw[marks[i]]-(t-i)*rates[i])
        assert [psi[j] for j in marks] == gauges
        def corrected(i, j):
            return raw[j]-raw[i]+psi[i]-psi[j]
        for i, j in product(range(len(times)), repeat=2):
            signed = sum((min(times[j], k+1)-min(times[i], k+1)
                          -min(times[j], k)+min(times[i], k))*rate
                         for k, rate in enumerate(rates))
            assert corrected(i, j) == signed
        return psi, corrected

    L = [0, 5, -1, 3, 8, 4, 7]
    R = [0, -2, 6, 8, 2, -1, 0]
    psi, left = data(L, [F(1, 2), -3, 7])
    phi, right = data(R, [2, 1, F(-5, 3)])
    count = 0
    for x, y, x0, y0 in product(range(7), repeat=4):
        for cost in (-2, 0, 3):
            H = left(x0, x)+cost+psi[x]-phi[y]+right(y, y0)
            assert H == cost+(psi[x0]+L[x]-L[x0])-(phi[y0]+R[y]-R[y0])
            assert left(0, x0)+H+right(y0, 6) == (
                L[x]-L[0]+cost+R[6]-R[y]+psi[0]-phi[6])
            count += 1

    # Project a forward increment on the near inputs of two transverse labels.
    # The first bit is shared, the second is private, the third belongs to the
    # other road, and the fourth is in a disjoint far window.
    table = {w: 3*w[0]-5*w[1]+7*w[3]+w[0]*w[3]
             for w in product((0, 1), repeat=4)}
    def mean(w, indices, values):
        vals = [value for z, value in values.items()
                if all(z[i] == w[i] for i in indices)]
        return F(sum(vals), len(vals))
    far = {w: 2*w[3]-1 for w in table}
    for w in table:
        assert mean(w, (0, 1), table) == mean(w, (0, 1, 2), table)
        assert mean(w, (0, 1, 2), far) == 0
    print("PASS  {} signed extensions, pause conventions and product projections".format(count))


def selection_bounds():
    """Finite list counts, rectangle partitions and the two selection budgets."""
    # Sum products of (d+1) over lists with total distance <= L as in (A1).
    for L in range(20):
        ways = [1] + [0]*L
        for j in range(1, 8):
            ways = [sum((d+1)*ways[n-d] for d in range(n+1)) for n in range(L+1)]
            assert sum(ways) == comb(L+2*j, 2*j)

    # The rectangle index uses floor, in particular at negative boundaries.
    # Test each coordinate on its own half-integer grid.
    for H in (1, 2, 4):
        for width in [(H+2)*f*f for f in (1, 2, 3)]:
            for i in range(-4, 5):
                for dx in (-F(1, 2), F(0), F(1, 2), width-F(1, 2)):
                    x = i*width+dx
                    a = x//width
                    assert a*width <= x < (a+1)*width
                    for shift in range(-2*H, 2*width+1):
                        b = (x+F(shift, 2))//width
                        if (b-a) % 2 == 0:
                            assert b >= a

    # The two largest observations in a rectangle may be paid as maxima.
    for values in product(range(5), repeat=5):
        ordered = sorted(values, reverse=True)
        M, D = ordered[0], ordered[2]
        for T in (1, 2, 3, 4):
            assert sum(v for v in values if v > T) <= 2*M+len(values)*D*(D > T)

    # Normalize counts by N. Both variation and omissions have the same bound.
    for c, theta, K, T in product((F(1, 3), F(1, 2), F(2)),
                                  (F(1, 100), F(1, 2)), (10, 128), (1, 64)):
        eps = F(1, 1000)
        eta = min(c*theta/(4*K), eps/(4*T*K))
        allowance = K*eta+c*theta/4
        assert allowance < c*theta and 2*T*K*eta < eps
        assert c-allowance >= c/2

    # Dilation increases the tilt and four errors of size < 1/(4D)
    # leave at least a unit decrease of the period parameter.
    for n, D, beta in product((1, 10, 1000), (2, 24, 240), (1, 31, 1024)):
        lam = 1-F(1, 2*n*n)
        lam_next = 1-F(1, 2*(D*n)**2)
        assert lam_next-lam == F(D*D-1, 2*D*D*n*n) > 0
        assert 1+D*beta*(4*F(1, 4*D)-F(4, beta)) <= beta-1
    print("PASS  list counts, half-open rectangles, order statistics and budgets")



if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use ordinary Python without optimization to enable the checks.")
    for test in (detours, bypass, oriented_slabs, strip_shortcuts,
                 local_product_test, signed_arms, link_accounting, records,
                 geometry, selection_bounds):
        test()
    print("Finite checks passed. No probabilistic limit or general theorem is machine-verified.")

