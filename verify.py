#!/usr/bin/env python3
"""Finite checks for flat edges, facets and supporting planes in FPP.

Python 3.8 or later. Only the standard library and the accompanying main.tex
are needed. Use python3 -I -B -W error verify.py without optimization.

The first 28 groups include auxiliary comparisons for alternative planar
and translated-path constructions. The final suite tests the single-slab
proof, contact comparisons and one-layer sprinkling. These are finite
checks, not a verification of the probabilistic limits.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd
from pathlib import Path
from random import Random
import re

if not __debug__:
    raise SystemExit("Run without -O to enable all assertions.")

EPSILON = F(1,2**14)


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
    # Auxiliary signed-price comparison with asymmetric clipping.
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
    print("PASS  {} clipped price comparisons and the signed-price saving".format(ntest))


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
    # Reindexing of rectangles in the two grid coordinates.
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
    """Enumerate two finite truncations of the half-line construction in Section 3."""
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
    """Check signed path identities on finite arrays, including pauses."""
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
    # Sum products of (d+1) over lists with total distance <= L.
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


def finite_scale_descent():
    # The auxiliary dilation comparison uses 1/(8D) in all four budgets.
    cases = 0
    for D in [2, 3, 5, 13, 24, 133, 10001]:
        exponent = 4+2*(D-1).bit_length()
        for m in list(range(4, 100))+[1024, 1025, 10**8]:
            steps = (m-1).bit_length()+1
            assert m*D**steps <= m**exponent
            assert F(m, 2**steps) < 1
            for beta in [F(1), F(7, 4), F(17), F(m)]:
                bound = 1+D*beta*(4*F(1, 8*D)-4/beta)
                assert bound == 1+beta/2-4*D <= beta/2
                cases += 1
    xi = F(9, 10)
    assert xi*25 < 24-1  # Auxiliary scaling with N=n^24
    assert 2-12*(1-xi) < 1 and xi-11*(1-xi) < 0
    for d in range(2, 40):
        # n=s^(d+1), the mixture argument has exponent s^2 s^(d-1) / n.
        assert 2+(d-1)-(d+1) == 0
        assert 2*d+4 > 2*(d+1)
        assert 4*d+10-2*d > F(4*d+10, 2)
    # Pareto exponent for the minimum. Tail sums for first and second moments.
    for exponent, finite in [(F(3, 4), (True, True)), (F(3, 8), (True, False)),
                             (F(1, 2), (True, False)), (F(1, 4), (False, False)),
                             (F(1, 9), (False, False))]:
        assert tuple(4*exponent > k for k in [1, 2]) == finite
    print("PASS  {} finite-scale descents, exponent and moment checks".format(cases))


def component_boundaries():
    # Exhaust connected shapes of sizes <= 9 inside 3x3 and <= 8 in 2x2x2.
    # Also check a closed shell with a hole in both dimensions.
    total = 0
    for d, side in [(2, 3), (3, 2)]:
        shifts = set(product(range(-1, 2), repeat=d))-{(0,)*d}
        def neighbours(z):
            return {tuple(a+b for a, b in zip(z, delta)) for delta in shifts}
        def flood(allowed, seed):
            reached, stack = {seed}, [seed]
            while stack:
                for w in (adj[stack.pop()] & allowed)-reached:
                    reached.add(w)
                    stack.append(w)
            return reached
        outer = set(product(range(-1, 4), repeat=d))
        adj = {x: neighbours(x) & outer for x in outer}
        box = list(product(range(side), repeat=d))
        shell = set(product(range(3), repeat=d))-{(1,)*d}
        candidates = [{x for i, x in enumerate(box) if mask & (1 << i)}
                      for mask in range(1, 1 << len(box))]
        for D in candidates+[shell]:
            if flood(D, min(D)) != D:
                continue
            exterior = flood(outer-D, (-1,)*d)
            boundary = exterior & set.union(*(adj[z] for z in D))
            assert flood(boundary, min(boundary)) == boundary
            assert len(boundary) <= (3**d-1)*len(D)
            assert all(z in exterior or z in D or
                       all(min(x[i] for x in D) <= z[i] <= max(x[i] for x in D)
                           for i in range(d)) for z in outer)
            if D == shell:
                assert (1,)*d not in boundary
            total += 1
    print("PASS  {} external cell boundaries, including filled holes".format(total))


def subdivided_fans():
    # Grid with horizontal edges of r steps and vertical edges of s steps.
    # Core vertices at (i,j) in units 1/r and 1/s have L=i+j. The corners
    # are the simultaneous multiples. Reachability uses directed unit steps.
    count = 0
    for r, s in product(range(1, 5), repeat=2):
        def out(v):
            i, j = v
            if j % s == 0:
                yield (i+1, j)
            if i % r == 0:
                yield (i, j+1)
        g = gcd(r, s)
        # Primitive kernel translation (r*s/g,-r*s/g) changes X by one.
        unit = r*s//g
        for A in range(20, 93):
            if A % g:
                continue
            top = {(i, A-i) for i in range(A+1)
                   if i % r == 0 or (A-i) % s == 0}
            front = {(0, 0)}
            for _ in range(A):
                front = {z for v in front for z in out(v)}
            assert front == top
            # A simple reversed section between parallel horizontal paths.
            if A < 10*max(r, s):
                continue
            word = [(i, 0) for i in range(2*r+1)]
            # First up, then right, then down one subdivided vertical edge.
            word.extend((2*r, j) for j in range(1, 2*s+1))
            word.extend((i, 2*s) for i in range(2*r+1, 3*r+1))
            word.extend((3*r, j) for j in range(2*s-1, s-1, -1))
            word.extend((i, s) for i in range(3*r+1, 5*r+1))
            while sum(word[-1]) <= max(map(sum, word[:-1])):
                i, j = word[-1]
                word.extend((k, j) for k in range(i+1, i+r+1))
            assert len(word) == len(set(word))
            assert min(map(sum, word[1:])) > 0
            assert len(word)-1-sum(word[-1]) == 2*s
            req = set(bonds(word))
            closed = {edge(z, y) for z in word[:-1] for y in out(z)}-req
            ordinary = {(0, 0)}
            for _ in range(sum(word[-1])):
                ordinary = {y for z in ordinary for y in out(z)
                            if edge(z, y) not in closed}
            assert not ordinary
            a, b = word[-1]
            fan = {(a, b)}
            for _ in range(A-a-b):
                assert not {edge(z, y) for z in fan for y in out(z)} & closed
                fan = {y for z in fan for y in out(z)}
            inside = {z for z in top if z[0] >= a and z[1] >= b}
            assert inside == fan
            for z in top:
                assert (z[0]+unit) % r == z[0] % r
                assert (z[1]-unit) % s == z[1] % s
            count += 1
    print("PASS  {} subdivided-grid bypasses and full fans".format(count))


def distribution(d, p, depth, with_fronts=False):
    zero = (0,)*d
    state = {frozenset([zero]): F(1)}
    fronts = [state]
    onepoint = [{zero:F(1)}]
    for _ in range(depth):
        law = defaultdict(F)
        for sites, mass in state.items():
            incoming = defaultdict(int)
            for x in sites:
                for i in range(d):
                    y = x[:i]+(x[i]+1,)+x[i+1:]
                    incoming[y] += 1
            terms = [(frozenset(), mass)]
            for y, r in incoming.items():
                fail = (1-p)**r
                terms = [(S | {y}, w*(1-fail)) for S,w in terms]+[
                    (S, w*fail) for S,w in terms]
            for S,w in terms:
                if w:
                    law[S] += w
        assert sum(law.values()) == 1
        state = law
        fronts.append(state)
        probs = defaultdict(F)
        for sites, mass in state.items():
            for z in sites:
                probs[z] += mass
        onepoint.append(dict(probs))
    return (onepoint,fronts) if with_fronts else onepoint


def tilted_counts():
    # Exact distribution of the reachable set. Incoming bonds of distinct
    # child vertices are disjoint, conditional on the preceding frontier.
    total = 0
    for p in [F(1, 3), F(1, 2), F(3, 4), F(1)]:
        tabs = {d:distribution(d,p,h) for d,h in [(2,4),(3,3),(4,2)]}
        for d, tab in tabs.items():
            assert sum(tab[2].values()) == d*d*p*p-comb(d,2)*p**4
            for n, B in enumerate(tab):
                if d > 2:
                    assert {z[:-1]:w for z,w in B.items() if z[-1] == 0} == tabs[d-1][n]
                assert B[(n,)+(0,)*(d-1)] == p**n
                for z,w in B.items():
                    assert w == B[z[::-1]]
                if n == 0:
                    continue
                for t in [F(1,3), F(1), F(2), F(5)]:
                    def mass(j):
                        return sum(w*t**(z[0]-z[1]) for z,w in tab[j].items())
                    assert mass(n) >= sum(B.values())
                    for k in range(n+1):
                        assert mass(n) <= mass(k)*mass(n-k)
                        total += 1
        # For nested p the comparison is endpointwise. Separately check
        # the no-collision frontier at height one and the pair overlap at two.
        assert tabs[3][2][(1,1,0)] == 2*p*p-p**4
    print("PASS  {} rational tilted slab inequalities and coordinate restrictions".format(total))


def graph_examples():
    count = 0
    for k in range(1, 6):
        for p in [F(1, 10), F(1, 2), F(3, 4)]:
            law = defaultdict(F)
            for state in product((1, 2), repeat=2*k):
                cost = min(a+b for a, b in zip(state[::2], state[1::2]))
                j = state.count(1)
                law[cost] += p**j*(1-p)**(2*k-j)
                count += 1
            assert sum(law.values()) == 1
            assert law[2] == 1-(1-p*p)**k
            assert law[4] == (1-p)**(2*k)
    for d in range(3, 9):
        for i in range(21):
            z = (F(i,20),1-F(i,20))+(0,)*(d-2)
            assert sum(z) == sum(z)-2*z[2] == sum(map(abs,z)) == 1
            assert [1]*d != [1,1,-1]+[1]*(d-3)
    # Skew, disjoint paths on Z^3. Even the projections share a vertex.
    for n in range(1, 25):
        horiz = {(i, 0, 0) for i in range(-n,n+1)}
        vert = {(0, j, 1) for j in range(-n,n+1)}
        assert not horiz & vert
        assert {x[:2] for x in horiz} & {x[:2] for x in vert} == {(0,0)}
    print("PASS  {} parallel-route configurations, distinct supports and skew paths".format(count))


def forced_edge_and_mixtures():
    """Check (35) replacement and the injection behind (37), with ties."""
    vertices = tuple(product(range(4), range(2)))
    graph_edges = tuple(edge(u,v) for u,v in combinations(vertices, 2)
                        if sum(abs(a-b) for a,b in zip(u,v)) == 1)
    start, stop = (0,0), (3,0)
    adj = defaultdict(list)
    for i,(x,y) in enumerate(graph_edges):
        adj[x].append((i,y))
        adj[y].append((i,x))

    def paths(x,y,seen):
        if x == y:
            yield (x,), ()
        else:
            for i,z in adj[x]:
                if z not in seen:
                    for vs,es in paths(z,y,seen|{z}):
                        yield (x,)+vs,(i,)+es

    routes = list(paths(start,stop,{start}))
    def value(state,word):
        return sum(state[i] for i in word)
    def selection(state, candidates):
        return min(candidates, key=lambda v:
                   (value(state,v[1]), tuple(i in v[1] for i in range(len(state)))))
    actions = ties = contacts = 0
    mixed = set()
    for high in (2,5):
        blocks = defaultdict(list)
        states = list(product((1,high), repeat=len(graph_edges)))
        for state in states:
            points,road = selection(state,routes)
            old = value(state,road)
            ties += sum(value(state,w)==old for _,w in routes)>1
            off = tuple(i for i in range(len(state)) if i not in road)
            blocks[points,road,off,tuple(state[i] for i in off)].append(state)
            # Test both selection stability and all nonempty subsets of ones.
            ones = [i for i in road if state[i]==high]
            for changes in product((False,True), repeat=len(ones)):
                modified = list(state)
                for i,b in zip(ones,changes):
                    if b:
                        modified[i] = 1
                assert selection(modified,routes)[1] == road
            for lo,hi in combinations(range(len(points)),2):
                src,dst = points[lo],points[hi]
                candidates = list(paths(src,dst,{src}))
                shortest = min(len(w) for _,w in candidates)
                for nodes,edges in candidates:
                    if len(edges)!=shortest or value(state,road[lo:hi])<=len(edges)-1+high:
                        continue
                    visits = [j for j,x in enumerate(points) if x in nodes]
                    i,j = visits[0],visits[-1]
                    ia,ib = sorted((nodes.index(points[i]), nodes.index(points[j])))
                    core = edges[ia:ib]
                    inside = set(nodes[ia+1:ib])
                    shield = {idx for idx,pair in enumerate(graph_edges)
                              if set(pair)&inside and idx not in core}
                    assert core and not set(road[:i]+road[j:]) & (shield|set(core))
                    for chosen in core:
                        upper = shield|{chosen}
                        fresh = [high if q in upper else 1 if q in core else a
                                 for q,a in enumerate(state)]
                        new = min(value(fresh,w) for _,w in routes)
                        assert new < old
                        assert all(set(w)&upper for _,w in routes if value(fresh,w)==new)
                        actions += 1
                        contacts += (i<lo or j>hi)
        total = 0
        for (points,road,off,outside),strings in blocks.items():
            for j in range(1,len(road)+1):
                a,b = road[:j], road[j:]
                left = {tuple(s[i] for i in a) for s in strings}
                right = {tuple(s[i] for i in b) for s in strings}
                total += len(left)*len(right)
                for x,y in product(left,right):
                    joint = dict(zip(road+off,x+y+outside))
                    pair = (tuple(joint[i] for i in range(len(graph_edges))),points[j])
                    assert pair not in mixed
                    mixed.add(pair)
        assert total <= len(vertices)*len(states)
        assert len(mixed) == total
        mixed.clear()
    assert actions and ties
    # Long all-minimum bypass. Replacing a direct 3-step chain with
    # one upper edge of cost 5 and two ones beats a 9-step old detour.
    assert min(5*3,9)==9 and 5+2<9
    print("PASS  {} forced-edge patterns ({} extended), {} tied inputs, cut injection".format(
          actions,contacts,ties))


def count_reductions():
    # Gain estimates and preservation of the ratio in the three restrictions.
    cases = 0
    for b in (12,13,16,20):
        r,K = 5*b, 2**(7*b+1)
        R = F(1,128*K)
        S = 256/R
        assert K == 4**b * 2**(r+1)
        assert F(99,100)*F(27,20)**r>=4**b
        assert F(1,2)*F(11,8)**r>=4**b and 3*r>=11
        L = 2+2*b+r*(7*b+16)
        assert F(1,4*S**r) >= F(4**b,2**L)
        assert R**2/128 <= F(3,4)*(R/2)**2
        # For a smaller R the exponent can always be increased.
        for m in range(12,4097):
            assert 4*(m//3)>=m and 4*(m//2)>=m
        for s in (F(1,100),F(1,3),F(1),F(3),F(10),128/R-1):
            ratio = R/(1+s)
            px = s/(2*(1+s))
            py = F(9,25)*s*R/(1+s)**2
            assert 0<py<ratio<1
            assert (1+s/2)*ratio<=R*(1-px)
            assert (1+F(27,20)*s)*(ratio-py)<=R*(1-K*py)
            assert (1+s+F(3,8)*(1+s))*py < R*px
            assert max(s/2,F(27,20)*s,s+F(3,8)*(1+s))<=S
            assert 1-K*ratio>=F(99,100)
            cases+=3
        # Strict window for the orthogonal slope argument at small sigma.
        sigma = F(b+1-5,4*L)
        hi = F(1,2)/(1-sigma)
        mid = (F(1,2)+hi)/2
        assert F(1,2)<mid<hi<1 and mid*(1-sigma)<F(1,2)
    print("PASS  {} prefix-density reductions, matching thresholds and power budgets".format(cases))


def fractional_allocation():
    # Every bipartite relation with three inputs and three outputs,
    # capacity-one outputs, and two possible assignment orders.
    examples = 0
    for support in product((0,1),repeat=9):
        for r in (F(1,5), F(1,4), F(3,10)):
            weights = [F(1),F(3,4),F(1,2)]
            for order in (range(9),reversed(range(9))):
                residual = [3*r*x for x in weights]
                received = [F(0)]*3
                for k in order:
                    if support[k]:
                        i,j=divmod(k,3)
                        amount=min(residual[i],1-received[j])
                        received[j]+=amount
                        residual[i]-=amount
                a=sum(received)
                u=sum(weights)
                assert sum(residual)+a==3*r*u
                active = {j for i in range(3) for j in range(3)
                          if residual[i] and support[3*i+j]}
                assert all(received[j]==1 for j in active)
                if a<3*r*u/4:
                    assert len(active)<=a<r*sum(residual)/(3*r)
                    assert sum(residual)/(3*r)>3*u/4
                else:
                    assert a/(3*r)>=u/4 and 3*r*r*u/4<=r*a
                examples += 1
    print("PASS  {} finite fractional allocations with residual completion checks".format(examples))


def midpoint_tests():
    # Exact endpoint and two-endpoint distributions at level n. For each x
    # the backward set from x and forward set from 0 are independent.
    def pairs(front):
        m = defaultdict(F)
        for A,w in front.items():
            for x in A:
                for y in A:
                    if x!=y:
                        m[tuple(i-j for i,j in zip(x,y))]+=w
        return m
    cases = 0
    for d,depth in ((2,6),(3,3),(4,2)):
        for p in (F(1,5),F(1,2),F(4,5),F(1)):
            tables,fronts=distribution(d,p,depth,with_fronts=True)
            S=[sum(t.values()) for t in tables]
            for n in range(1,depth//2+1):
                corr=pairs(fronts[n])
                exact_pair_sum=sum(w*w for w in corr.values())/2
                loss=S[n]**2-S[2*n]
                total=F(0)
                for i in range(1,n+1):
                    for j in range(1,n+1):
                        both=defaultdict(F)
                        diagonal=defaultdict(F)
                        for x,u in tables[i].items():
                            for y,v in tables[j].items():
                                z=tuple(t+s for t,s in zip(x,y))
                                both[z]+=u*v
                                diagonal[z]+=(u*v)**2
                        bij=sum(both[z]**2-diagonal[z] for z in both)
                        assert 0<=bij<=max(both.values())*S[i]*S[j]
                        if i==j==1:
                            assert bij==d*(d-1)*p**4
                        total+=S[n-i]*S[n-j]*bij/2
                assert 0<=loss<=exact_pair_sum<=total
                if n==1:
                    assert loss==total==comb(d,2)*p**4
                cases+=1
            for n in range(1,depth+1):
                no_swap=F(0)
                for word in product(range(d),repeat=n):
                    # Alternative pairs must have mutually distinct edges.
                    walk=[(0,)*d]
                    for i in word:
                        z=walk[-1]
                        walk.append(z[:i]+(z[i]+1,)+z[i+1:])
                    route=set(bonds(walk))
                    alt=set()
                    desc=0
                    for j,(i,k) in enumerate(zip(word,word[1:])):
                        if i<=k:
                            continue
                        z=walk[j]
                        mid=z[:k]+(z[k]+1,)+z[k+1:]
                        pair=set(bonds([z,mid,walk[j+2]]))
                        assert not pair & (route|alt) and len(pair)==2
                        alt.update(pair)
                        desc+=1
                    no_swap+=p**n*(1-p*p)**desc
                factor=1-F(d-1,2*d)*(2*p*p-p**4)
                assert S[n]<=no_swap
                assert no_swap**2<=(d*p)**(2*n)*factor**(n-1)
    print("PASS  {} midpoint losses with exact pair multiplicities and descent counts".format(cases))


def projected_moments():
    eps=EPSILON
    R=1+4*eps
    r=12
    assert R>=(1+eps)**2/(1-eps)
    assert (2*R-F(18,10))**2>=(R-1)*R*134
    assert 134*R<64*F(18,10)**2 and F(18,10)**5>2**4
    assert 4*r<=64 and 2*R<4 and 16*R*R<256 and 2*r>5*4
    assert (F(1,2)-F(64,24*6**2))/12**2>F(1,768)
    assert F(2,10*12**2)>F(1,768)  # pi squared < 10
    assert (64*12)**10>48**5*2**64
    assert F(1,16)**2+8*eps<F(1,16)
    # All steps rounded outwards to a rational grid.
    x=1-F(1,768)
    bounds={4:987,8:813,10:437,12:37}
    for i in range(1,17):
        z=x*x+8*eps
        x=F(-((-z.numerator*2**60)//z.denominator),2**60)
        if i in bounds:
            assert x<F(bounds[i],1000)
    assert x<=F(1,16)
    for d in range(128,4097):
        m=d//(4*r)
        assert F(1,4*r)<=F(2*m,d)<=F(1,2*r)
        assert 4*m*r<=d
    # Constants in (54), and the uniform strict bootstrap at d=128.
    assert F(64,3)**r<2**54
    assert 2**4*(2**55+F(1,128)*2**64)<2**64
    assert 4*2**64*16<=2**70
    assert (1+eps)*2*(4/eps)**4<2**66 and 70+66<=136
    d=128
    assert (1+eps)**6<F(102,100) and (1+eps)**130<2
    assert factorial(128)<2**717
    term=18*((1+eps)/d)**3
    total=term
    late=0
    for j in range(3,128):
        ratio=F((j+1)**2,j*d)*(1+eps)
        assert ratio<=(F(1,2) if j<60 else F(11,10))
        term*=ratio
        total+=term
        if j>=60:
            late+=term
    assert total<F(40,d**3) and late<F(1,d**3)
    a,b=2**136,F(2**718,d**128)
    assert a/b>=16 and a*b<=F(1,2**42)
    assert F(51,100*d*d)+F(40,d**3)+2**14*b+F(5,2**21)<eps
    # At small d the two-step test already precludes (53) at criticality.
    assert all(F(j-1,2*j**3)>(1+eps)**2-1 for j in range(2,64))
    assert F(63,2*64**3)<(1+eps)**2-1
    # Common-diagonal exchangeable covariance with deterministic total.
    for d in (128,129,192,256):
        m=d//(4*r)
        signs=[1]*m+[-1]*m+[0]*(d-2*m)
        assert sum(signs)==0 and sum(a*a for a in signs)==2*m
        var=sum(a*b*(d-1 if i==j else -1) for i,a in enumerate(signs)
                for j,b in enumerate(signs))
        assert var==2*d*m
    print("PASS  projection, moments, dyadic Fourier gaps, 3969 group sizes and the d >= 128 cutoff")


def parameter_and_cube():
    # Make the displayed value part of the regression test.
    proof = Path(__file__).resolve().with_name('main.tex').read_text(encoding='utf-8')
    # Ignore comments and restrict the check to the analytic estimate.
    source = re.sub(r"(?<!\\)%[^\n]*", "", proof)
    sec = source.split(r'\label{sec:high}', 1)[1].split(r'\label{sec:finite}', 1)[0]
    assigned = re.findall(r'\\epsilon\s*=\s*2\^\{-(\d+)\}', sec)
    assert assigned == ['14'] and '2^{-22}' not in sec, "Check the printed high-dimensional tolerance"
    d = 128
    loss = F(comb(d,2),d**4)
    assert loss == F(127,2**22) > F(1,2**22)
    assert F(1,2**int(assigned[0])) == F(1,2**14) == EPSILON > loss
    assert (4/EPSILON)**4 == 2**64
    for d in range(3,10):
        corners = [(F(1,d),)+tuple(F(s,d) for s in tail)
                   for tail in product((-1,1),repeat=d-1)]
        center = tuple(sum(a)/len(a) for a in zip(*corners))
        assert all(sum(map(abs,v))==1 for v in corners)
        assert center == (F(1,d),)+(0,)*(d-1)
        assert d*max(map(abs,center))==1 and sum(map(abs,center))<1
    # Constants in the moment to expected-count argument.
    assert F(1,2)**2/64 == F(1,256) and F(2,5)-F(1,8)>0
    for d,n in [(3,6),(4,5),(5,4)]:
        for z in compositions(n,d):
            dev = [d*x-n for x in z]
            assert sum(dev)==0
            assert abs(dev[0]-dev[1])<=sum(map(abs,dev))<=2*d*max(dev)
    print("PASS  printed tolerance, first loss, cube countermodel and endpoint-count constants")


def compositions(n,d):
    if d==1:
        yield (n,)
    else:
        for a in range(n+1):
            for rest in compositions(n-a,d-1):
                yield (a,)+rest


def translated_route(a,k):
    # i=0, j=1. Signed steps below use one-based labels.
    target = (a[0]-k,a[1]+k)+a[2:]
    if a[0]>=k:
        remaining=(target[0],target[1]-3)+a[2:]
        steps = [2,2,-1,2,1]+[l for l,t in enumerate(remaining,1) for _ in range(t)]
    else:
        h = k-a[0]
        positive = [l for l,t in enumerate(target,1) for _ in range(max(t,0))]
        steps = positive[:h+1]+[-1]*h+positive[h+1:]
    path = [(0,)*len(a)]
    for l in steps:
        y=list(path[-1])
        y[abs(l)-1] += 1 if l>0 else -1
        path.append(tuple(y))
    assert path[-1]==target
    return path


def slab_chains():
    count = def_count = 0
    for d,k in [(2,4),(3,5),(4,6),(5,4)]:
        A=2*k+6
        for a in compositions(A,d):
            path=translated_route(a,k)
            assert len(set(path))==len(path)
            levels=list(map(sum,path))
            assert levels[0]==0 and levels[-1]==A
            assert all(0<h<A for h in levels[1:-1])
            assert len(path)-1==A+2*max(1,k-a[0])<=A+2*k
            assert any(l>r for l,r in zip(levels,levels[1:]))
            chain=set(bonds(path))
            incident=set()
            for v,h in zip(path,levels):
                for l in range(d):
                    for change in (1,-1):
                        if 0<=h+change<=A:
                            w=v[:l]+(v[l]+change,)+v[l+1:]
                            incident.add(tuple(sorted((v,w))))
            assert chain<=incident and len(incident)<=2*d*(A+2*k+1)
            closed=incident-chain
            assert not chain & closed
            # Inside the slab there is no remaining open entrance or
            # exit off the chain. Orient its edges toward higher levels.
            front={path[0]}
            for _ in range(A):
                front={v for x,y in chain for u,v in ((x,y),(y,x))
                       if u in front and sum(v)==sum(u)+1}
            assert not front
            # The suffix displacement is unchanged under translation.
            # Check the bound for an unequal illustrative pair of g-values.
            beta=min(k*F(3,4)-2,1)
            gain=k*F(3,4)-(len(path)-1-A)
            assert gain>=beta-2*k*(a[0]<k)
            count+=1
            def_count+=int(a[0]<k)
    assert 0<def_count<count
    print('PASS  {} translated chains with {} deficient crossings and closed side exits'.format(count,def_count))


def translated_optima():
    # Three slabs in coordinates (height, first coordinate). Every edge
    # (l,x,dx) joins (l,x) to (l+1,x+dx). Absent edges are closed.
    # This finite family checks pointwise comparisons, not the full product law.
    k,A=4,14
    def edges(word,start,slab):
        x=start
        result=set()
        for r,t in enumerate(word):
            result.add((A*slab+r,x,t))
            x+=t
        return result

    def table(opened,mask):
        # BFS gives all shortest crossings for each pair of slab ends.
        # g(x,y)=2y. Keep an optimizer's crossed edges to locate a change.
        best={x:(0,()) for x in (-60,0,1,60)}
        for s in range(3):
            bot=s*A
            free=mask[s]
            nxt={}
            for start,(old,history) in best.items():
                queue=[(bot,start,())]
                seen={(bot,start)}
                for l,x,route in queue:
                    if l==bot+A:
                        score=old+2*(A-x+start)-len(route)
                        entry=score,history+((start,route),)
                        if x not in nxt or entry>nxt[x]:
                            nxt[x]=entry
                        continue
                    if len(route)>=A+2*k:
                        continue
                    for dx in (0,1):
                        choices=[(l+1,x+dx,(l,x,dx))]
                        if free and l>bot+1:
                            choices.append((l-1,x-dx,(l-1,x-dx,dx)))
                        for j,y,e in choices:
                            if e in opened and (j,y) not in seen:
                                seen.add((j,y))
                                queue.append((j,y,route+(e,)))
            best=nxt
        return max(best.values(),default=(-500,()))

    def force(opened,start,r):
        path=translated_route((r,A-r),k)
        path=[(A+x+y,start+x) for x,y in path]
        chain=set()
        for a,b in zip(path,path[1:]):
            (l,x),(h,y)=sorted([a,b])
            assert h==l+1 and y-x in (0,1)
            chain.add((l,x,y-x))
        prescribed=set()
        for l,x in path:
            for dx in (0,1):
                if l<2*A:
                    prescribed.add((l,x,dx))
                if l>A:
                    prescribed.add((l-1,x-dx,dx))
        return (opened-prescribed)|chain

    counts=defaultdict(int)
    u=F(2,7)
    for r in (0,2,4,7):
        for bits in product((0,1),repeat=6):
            word=[1]*r+[0]*(A-r)
            opened=edges([0]*A,0,0)|edges(word,0,1)
            if bits[0]:
                opened|=edges([0]*A,1,0)|edges(word,1,1)
            for z,flag in zip((r-k,r,r+1-k,r+1),bits[1:5]):
                if flag:
                    opened|=edges([0]*A,z,2)
            if bits[5]:
                for s in range(3):
                    opened|=edges([1]*A,60+s*A,s)
            # A separated trip requiring a particular nonempty subset of
            # flags. Its reversed step cannot be used in a disabled slab.
            if any(bits[:3]) and bits[4]:
                for s,needed in enumerate(bits[:3]):
                    if not needed:
                        opened|=edges([0]*A,-60,s)
                        continue
                    path=[(s*A+x+y,-60+x) for x,y in translated_route((k,A-k),k)]
                    for v,w in zip(path,path[1:]):
                        (l,x),(top,y)=sorted([v,w])
                        assert top==l+1 and y-x in (0,1)
                        opened.add((l,x,y-x))
            # Read the upper slab at D=(-k,k), so physical x becomes x+k.
            shifted={(l,x+(k if l>=2*A else 0),dx) for l,x,dx in opened}
            data={flags:table(opened,flags) for flags in product((0,1),repeat=3)}
            derivative=influences=F(0)
            for flags,(score,_) in data.items():
                h=sum(flags)
                derivative+=score*u**h*(1-u)**(3-h)*(h/u-(3-h)/(1-u))
                for s,z in enumerate(flags):
                    if not z:
                        alt=flags[:s]+(1,)+flags[s+1:]
                        assert data[alt][0]>=score
                        influences+=(data[alt][0]-score)*u**h*(1-u)**(2-h)
            assert derivative==influences>=0
            counts['positive']+=int(derivative>0)
            for a,b in product((0,1),repeat=2):
                off,on=(a,0,b),(a,1,b)
                old,new=data[off][0],data[on][0]
                other,route=table(shifted,off)
                counts['all']+=1
                if not route:
                    assert other-old+1-2*k<=0
                    counts['fallback']+=1
                    continue
                start,links=route[1]
                first=sum(z for l,x,z in links)
                assert len(links)==A
                deficient=first<k
                changed=force(opened,start,first)
                after=table(changed,off)[0]
                enabled,witness=table(changed,on)
                assert after<=old and enabled>=other+1-2*k*deficient
                W=max(0,other-old+1-2*k*deficient)
                if W>2*(new-old):
                    assert enabled>new and enabled-after>=W
                    x,trip=witness[1]
                    assert set(trip)&(changed-opened)
                    assert 2*abs(x-start)<=2*(A+2*k)
                    counts['recover']+=1
                    counts['deficient']+=int(deficient)
                else:
                    counts['direct']+=1
    assert all(counts[s] for s in ('recover','direct','deficient','fallback','positive'))
    print("PASS  {} shifted maxima, {} recovered changes, {} fallback cases and {} positive flag derivatives".format(
        counts['all'],counts['recover'],counts['fallback'],counts['positive']))


def first_return_checks():
    # A direct word enumeration, separate from the binomial-square recursion.
    count=0
    for d,n in [(2,6),(3,4),(4,3)]:
        q,f=return_counts(d,n)
        for s in range(1,n+1):
            groups=defaultdict(list)
            for word in product(range(d),repeat=s):
                x=[0]*d
                path=[]
                for j in word:
                    x[j]+=1
                    path.append(tuple(x))
                groups[path[-1]].append(path[:-1])
            first=sum(all(x!=y for x,y in zip(a,b)) for paths in groups.values()
                      for a in paths for b in paths)
            assert F(first,d**(2*s))==f[s]
            assert F(sum(len(g)**2 for g in groups.values()),d**(2*s))==q[s]
        for p in (F(1,4),F(3,5),F(7,8)):
            # At the last level only one-point marginals enter (62).
            values,fronts=distribution(d,p,n-1,with_fronts=True)
            last=defaultdict(F)
            for sites,prob in fronts[-1].items():
                preds=defaultdict(int)
                for x in sites:
                    for i in range(d):
                        preds[x[:i]+(x[i]+1,)+x[i+1:]]+=1
                for y,j in preds.items():
                    last[y]+=prob*(1-(1-p)**j)
            values.append(last)
            S=[sum(a.values()) for a in values]
            for t in range(2,n+1):
                for u in range(1,t):
                    v=t-u
                    bound=0
                    for i in range(1,u+1):
                        for j in range(1,v+1):
                            conv=defaultdict(F)
                            for x,w in values[i].items():
                                for y,l in values[j].items():
                                    conv[tuple(a+b for a,b in zip(x,y))]+=w*l
                            bound+=S[u-i]*S[v-j]*min((d*p)**(2*(i+j))*f[i+j],
                                                     sum(w*w for w in conv.values()))/2
                    assert 0<=S[u]*S[v]-S[t]<=bound
                    count+=1
    print("PASS  {} split estimates against exact small frontiers".format(count))


def return_counts(d, n):
    # Ordered pairs of words with the same endpoint. Index k tracks length.
    pairs = [1]+[0]*n
    for _ in range(d):
        pairs = [sum(comb(k,j)**2*pairs[k-j] for j in range(k+1))
                 for k in range(n+1)]
    q = [F(v,d**(2*k)) for k,v in enumerate(pairs)]
    first = [0]
    for k in range(1,n+1):
        first.append(pairs[k]-sum(first[j]*pairs[k-j] for j in range(1,k)))
        assert 0 < first[k] <= pairs[k]
    return q, [F(v,d**(2*k)) for k,v in enumerate(first)]


def moderate_dimensions():
    # Formula (61) through the loss table. Fractions everywhere.
    L, B = F(21,20), 64
    assert F(77,100)**2 > F(16,27)
    assert sum(F(11,10)**j / factorial(j) for j in range(8)) > 3
    for d0,d1,c,hmax in [(8,8,F(1013,1000),3),(9,127,F(1014,1000),35)]:
        last = 2*(B+hmax)-1
        q,first = return_counts(d0,last)
        assert first[2]==F(d0-1,d0**3)
        if d0==9:
            first[3:]=q[3:]
        terms = [first[s]*c**(2*s) for s in range(2,2*B-1)]
        bound = F(1)
        for n in range(1,B+1):
            bound = c*bound-L*sum(terms[:n-1])/2
        assert bound > F(108,100) > L
        W=L**2*sum(min(s-1,2*B-1-s)*v for s,v in enumerate(terms,2))/2
        assert W < F(31,1000)
        gamma = F(1)
        if d0==8:
            for j in range(B//2+1,last+1):
                assert q[j-1] <= F(6,5)*q[j]
            gamma=1-F(17,40)*(1-F(63,64)**4)
        A=L**4*sum(m*c**(2*m)*q[m]*gamma**((m-1)//2)
                    for m in range(B,last+1))
        R=F(0)
        for d in range(d0,d1+1):
            h=(11*d+39)//40
            assert 11*d<=40*h and h<=hmax
            R=max(R,F(77,100)**(d-1)*L**2*c**(4*h)*
                  (2+F(2*h,B)+c**2*(2+F(2*h+1,B))))
        capA,capR=((F(21,10000),F(881,1000)) if d0==8 else
                   (F(26,10000),F(69,100)))
        assert A<capA and R<capR
        assert W+A/(1-R)<F(31,1000)+capA/(1-capR)<L*(L-1)
    print('PASS  first returns, Young bounds and rational loss budgets for d = 8 through 127')


def finite_smoothing():
    # For a tiny slice compare convolutions with the exact autocorrelation
    # of the tent functions. Integrate the Fourier multiplier by extracting
    # the constant term, using the full d-coordinate lattice.
    def conv(A,B):
        C=defaultdict(F)
        for x,u in A.items():
            for y,v in B.items():
                C[tuple(i+j for i,j in zip(x,y))]+=u*v
        return C
    def norm2(A):
        return sum(x*x for x in A.values())
    examples=0
    for d in (2,3,4):
        zero=(0,)*d
        U={e:F(1,d) for e in compositions(1,d)}
        h=(11*d+39)//40
        for n in (1,2,3):
            for weights in (0,1):
                A={z:F(1+weights*sum((i+1)*v for i,v in enumerate(z)),5)
                   for z in compositions(n,d)}
                square=conv(A,A)
                autocorr=conv(square,{tuple(-j for j in z):x for z,x in square.items()})
                average=F(0)
                for i in range(d):
                    kernel={zero:F(1)}
                    for j in range(d):
                        if j==i:
                            continue
                        x=tuple(int(l==i)-int(l==j) for l in range(d))
                        kernel=conv(kernel,{zero:F(2,3),x:F(1,6),tuple(-v for v in x):F(1,6)})
                    fourier=conv(kernel,autocorr)[zero]
                    overlap=0
                    for z,weight in autocorr.items():
                        v=weight
                        for j,x in enumerate(z):
                            if i!=j:
                                v*=F(2,3) if x==0 else (F(1,6) if abs(x)==1 else 0)
                        overlap+=v
                    assert fourier==overlap
                    assert overlap<=F(77,100)**(d-1)*sum(A.values())**2*norm2(A)
                    average+=overlap/d
                for _ in range(2*h):
                    square=conv(square,U)
                assert norm2(square)<=average
                examples+=1
    print("PASS  {} finite cube smoothing and Fourier multiplier comparisons".format(examples))


def budget_obstructions():
    L,B=F(21,20),64
    for d in range(3,8):
        _,f=return_counts(d,2*B-2)
        c=F(1) if d<7 else F(126,125)
        if d==7:
            t=1-F(3,7)*(F(2,49)-F(1,49**2))
            assert c*c*t<1 and c<L
        W=L*L/2*sum(min(s-1,2*B-1-s)*c**(2*s)*f[s] for s in range(2,2*B-1))
        h=(11*d+39)//40
        # Square the comparison to allow even the unrounded sharp Young constant.
        q=L**2*c**(4*h)*(2+F(2*h,B)+c*c*(2+F(2*h+1,B)))
        assert F(16,27)**(d-1)*q*q>1
        assert W>L*(L-1)
        if d==7:
            assert W>F(546,10000)
    print("PASS  barriers to the fixed loss estimate and contraction in d = 3 through 7")



def matched_descents():
    # Compare the indicators, pair-exchange formula and Holder bound in
    # (65) on short words. For these examples use their own exact ratio u.
    checked=0
    for d,m in ((2,7),(3,5),(4,4),(8,3)):
        q,_=return_counts(d,m)
        u=max(q[i-1]/(d*q[i]) for i in range((m+1)//2+1,m+1))
        t=1-F(1,d*d)
        av=(1+t**4)/2
        gamma=av+(1-av)*u
        multiplicity=defaultdict(int)
        weighted=defaultdict(F)
        details=[]
        for word in product(range(d),repeat=m):
            z=tuple(word.count(j) for j in range(d))
            desc=[sum(word[i]>word[i+1] for i in range(parity,m-1,2))
                  for parity in (0,1)]
            multiplicity[z]+=1
            weighted[z]+=t**sum(desc)
            details.append((z,word,desc))
        den=d**(2*m)
        assert sum(n**2 for n in multiplicity.values())==q[m]*den
        # Entries of these arrays sum over the second word implicitly.
        factors=[]
        for parity in (0,1):
            places=tuple(range(parity,m-1,2))
            equal=[0]*(2**len(places))
            lhs=rhs=F(0)
            for z,word,desc in details:
                n=multiplicity[z]
                lhs+=n*t**(4*desc[parity])
                bits=sum(1<<j for j,i in enumerate(places) if word[i]==word[i+1])
                rhs+=n*av**(len(places)-bin(bits).count('1'))
                for mask in range(len(equal)):
                    if bits&mask==mask:
                        equal[mask]+=n
            for mask,number in enumerate(equal):
                j=bin(mask).count('1')
                assert F(number,den)<=q[m-j]/d**j<=q[m]*u**j
                checked+=1
            assert lhs==rhs<=q[m]*den*gamma**len(places)
            factors.append(lhs/den)
        exact=sum(w*w for w in weighted.values())/den
        assert exact**2<=factors[0]*factors[1]<=q[m]**2*gamma**(m-1)
    print("PASS  {} word-pair constraints, exchange averages and matched descent bounds".format(checked))


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def move(x, j, step=1):
    return x[:j] + (x[j] + step,) + x[j + 1:]


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


class Cone:
    """All directed paths, with one bit per distinct forward bond.

    A set bit in an environment indicates a closed edge. A path is stored as
    its unpenalized score, mask, direction word and list of traversed bits.
    """

    def __init__(self, h, n):
        self.h, self.d, self.n = h, len(h), n
        self.edges, self.paths = {}, []
        self.layers = [0] * n
        for word in product(range(self.d), repeat=n):
            x = (0,) * self.d
            route = []
            for i, j in enumerate(word):
                key = (x, j)
                bit = self.edges.setdefault(key, 1 << len(self.edges))
                self.layers[i] |= bit
                route.append(bit)
                x = move(x, j)
            base = sum(h[j] - 1 for j in word)
            self.paths.append((base, sum(route), word, tuple(route)))
        self.e = len(self.edges)
        assert self.e == (self.d * comb(n + self.d - 1, self.d) if n else 0)
        assert sum(self.layers) == (1 << self.e) - 1

    def score(self, closed, a):
        return max(base - a * pop(path & closed)
                   for base, path, _, _ in self.paths)

    def opt(self, closed, a):
        vals = [base - a * pop(path & closed)
                for base, path, _, _ in self.paths]
        best = max(vals)
        return best, [t[1] for val, t in zip(vals, self.paths) if val == best]


class Slab:
    def __init__(self, cone, s, length, j=0):
        self.cone = cone
        self.s, self.length, self.j = s, length, j
        self.small = Cone(cone.h, cone.n - length)
        self.bonds = sum(cone.layers[s:s + length])
        # Map each reduced edge to its original pre- or post-slab copy.
        pairs = []
        for (x, k), bit in self.small.edges.items():
            y = x if sum(x) < s else move(x, j, length)
            pairs.append((bit, cone.edges[y, k]))
        assert len(set(b for _, b in pairs)) == self.small.e
        assert not (sum(b for _, b in pairs) & self.bonds)
        self.pairs = pairs
        self.candidates = []
        for base, path, word, bits in cone.paths:
            if word[s:s + length] != (j,) * length:
                continue
            u = (0,) * cone.d
            for k in word[:s]:
                u = move(u, k)
            patch = 0
            for r in range(length):
                patch |= sum(cone.edges[move(u, j, r), k] for k in range(cone.d))
            new_open = sum(bits[s:s + length - 1])
            new_closed = patch ^ new_open
            assert pop(new_open) == length - 1
            assert pop(new_closed) == (cone.d - 1) * length + 1
            assert patch & ~self.bonds == 0
            # A directed path using an open line edge must encounter
            # at least one closed exit among the prescribed bonds.
            for _, other, _, _ in cone.paths:
                assert not other & new_open or other & new_closed
            self.candidates.append((base, path & ~self.bonds, new_open, new_closed))
        assert len(self.candidates) == len(self.small.paths)

    def reduced(self, closed):
        return sum(bit for bit, old in self.pairs if old & closed)

    def virtual(self, closed, a):
        # Maximize with an explicit fixed tie rule on position in the list.
        values = [(base - a * pop(closed & outside), -i)
                  for i, (base, outside, _, _) in enumerate(self.candidates)]
        value, idx = max(values)
        _, _, opened, shut = self.candidates[-idx]
        return value, opened, shut

    def check(self, closed, a, old_value):
        v, opened, shut = self.virtual(closed, a)
        assert (v, opened, shut) == self.virtual(closed ^ self.bonds, a)
        small_score = self.small.score(self.reduced(closed), a)
        assert v == small_score + self.length * (self.cone.h[self.j] - 1)
        diff = v - old_value
        assert diff <= a * self.length
        if diff <= a:
            return v, 0, 0
        changed = (closed & ~opened) | shut
        new_value, new_optima = self.cone.opt(changed, a)
        assert new_value >= v - a > old_value
        assert all(path & opened & closed for path in new_optima)
        assert all(path & shut for path in new_optima)
        assert all(path & self.bonds & changed for path in new_optima)
        return v, 1, int(len(new_optima) >= 2)


def weight(env, e, p):
    c = pop(env)
    return (p.denominator - p.numerator) ** c * p.numerator ** (e - c)


def exhaustive(h, n, length, p, a=3, b=2):
    """Exact product probabilities and all optimizing paths, including ties."""
    cone = Cone(h, n)
    assert cone.e == 12
    slabs = [Slab(cone, s, length) for s in range(n - length + 1)]
    mass = p.denominator ** cone.e
    rho = p ** (length - 1) * (1 - p) ** ((len(h) - 1) * length + 1)
    dist = [Counter() for _ in slabs]
    trigger = [0] * len(slabs)
    required = [0] * len(slabs)
    old_sum = lower_sum = paid_sum = hits = ties = 0
    for closed in range(1 << cone.e):
        w = weight(closed, cone.e, p)
        old, opts = cone.opt(closed, a)
        lower = cone.score(closed, b)
        old_sum += w * old
        lower_sum += w * lower
        paid_sum += w * pop(closed & opts[0])
        for path in opts:
            assert lower >= old + (a - b) * pop(closed & path)
        for idx, slab in enumerate(slabs):
            v, hit, tie = slab.check(closed, a, old)
            hits += hit
            ties += tie
            dist[idx][v] += w
            trigger[idx] += w * hit
            if all(path & slab.bonds & closed for path in opts):
                required[idx] += w
    small = slabs[0].small
    target = Counter()
    for closed in range(1 << small.e):
        v = small.score(closed, a) + length * (h[0] - 1)
        target[v] += weight(closed, small.e, p) * p.denominator ** (cone.e - small.e)
    assert sum(target.values()) == mass
    dev = sum(v * w for v, w in target.items()) - old_sum
    for idx in range(len(slabs)):
        assert dist[idx] == target
        assert required[idx] >= rho * trigger[idx]
        assert a * length * trigger[idx] >= dev - a * mass
    assert lower_sum >= old_sum + (a - b) * paid_sum
    assert paid_sum >= sum(required[::length])
    assert paid_sum >= (n // length) * rho * (dev - a * mass) / (a * length)
    assert hits > 0
    print(f"  d={len(h)} N={n} L={length} p={p}  "
          f"{1 << cone.e} arrays x {len(slabs)} placements, "
          f"{hits} strict triggers, {ties} with tied new optima")
    return ties


def full_interior(h, p, reverse):
    """A two-layer slab with one free step on either side, including ties.

    Enumerate all 2^20 environments. Group by exterior, then by the six
    slab bits outside the four prescribed bonds. There are 16 possible
    old patches per group and just one forced patch. A set bit is closed.
    """
    a, b = 5, 4
    cone = Cone(h, 4)
    slab = Slab(cone, 1, 2)
    # The entrance of a virtual maximizer may depend on the tie rule.
    # Use both lexicographic orders for that choice only. For the actual
    # optimizer every tied path must pay after a strict improvement.
    if reverse:
        slab.candidates.reverse()
    assert cone.e == 20 and pop(slab.bonds) == 10 and len(cone.paths) == 16
    # Summing 2^score over all paths bounds E[2^F_n(b)] by base^n.
    # Thus even the sign hypothesis on the limiting B-score is feasible.
    base = sum(F(2) ** (v - 1) for v in h) * (p + (1 - p) / 2**b)
    assert base == {0: F(799, 1024), 1: F(1035, 1600)}[h[1]] < 1

    def submasks(mask):
        s = mask
        while True:
            yield s
            if not s:
                return
            s = (s - 1) & mask

    # Separate the interior and exterior penalties so each of these
    # tables needs only 1024 rows. Path order is fixed throughout.
    charges = {s: [a * pop(s & path) for _, path, _, _ in cone.paths]
               for s in submasks(slab.bonds)}
    trigger, paid, entries = Counter(), Counter(), Counter()
    ties = groups = equal = escape = negative = 0
    for exterior in submasks(((1 << cone.e) - 1) ^ slab.bonds):
        v, opened, shut = slab.virtual(exterior, a)
        assert v == slab.small.score(slab.reduced(exterior), a) + 6
        patch = opened | shut
        assert pop(opened) == 1 and pop(shut) == 3
        entries[opened] += 1 << 10
        outside = [score - a * pop(exterior & path)
                   for score, path, _, _ in cone.paths]
        patches = tuple(submasks(patch))
        for rest in submasks(slab.bonds ^ patch):
            groups += 1
            forced = exterior | rest | shut
            new, opt = cone.opt(forced, a)
            all_pay = all(path & slab.bonds & forced for path in opt)
            all_use_line = all(path & opened and path & shut for path in opt)
            for old in patches:
                inside = rest | old
                costs = charges[inside]
                scores = [x - y for x, y in zip(outside, costs)]
                best = max(scores)
                i = pop(exterior | inside)
                if all(cost for score, cost in zip(scores, costs) if score == best):
                    paid[i] += 1
                gap = v - best
                assert gap <= 2 * a
                negative += gap < 0
                if gap > a:
                    assert new >= v - a > best and (old & opened)
                    assert all_use_line and all_pay
                    trigger[i] += 1
                    ties += len(opt) > 1
                if gap == a:
                    equal += 1
                    escape += not all_pay

    count = sum(trigger.values())
    assert len(entries) == 2 and sum(entries.values()) == 2**20
    assert groups == 2**16 and ties == (1344 if reverse else 2240)
    sizes = [327680, 720896] if reverse else [245760, 802816]
    assert sorted(entries.values()) == sizes
    if h == (4, 0):
        assert count == 145872 and escape == (27128 if reverse else 26688)
    else:
        assert h == (4, 1) and count == 141672
        assert negative == 21504 and equal == 328304
        assert escape == (27088 if reverse else 26668)
    # The required probability dominates p(1-p)^3 times the trigger
    # probability. Multiply the left side by (p+(1-p))^4, then compare
    # each coefficient of p^(24-k) (1-p)^k for all p simultaneously.
    for k in range(25):
        assert sum(comb(4, j) * paid[k - j] for j in range(5)) >= trigger[k - 3]
    order = "reverse" if reverse else "forward"
    print(f"  Interior h={h}, {order}, {2**20} arrays, {count} strict triggers, "
          f"{ties} tied new optima, {escape} escapes at equality")



def interior_checks():
    # Here both the prefix and the suffix can influence the chosen line.
    rng = Random(10673)
    tests = hits = ties = 0
    for h, n, length, j in [((0, 3), 7, 3, 1), ((3, 0, 1), 5, 3, 0),
                             ((0, -1, 3, 2), 5, 3, 2)]:
        cone = Cone(h, n)
        slabs = [Slab(cone, s, length, j) for s in range(1, n - length)]
        for i in range(250):
            closed = rng.getrandbits(cone.e)
            if i == 0:
                closed = (1 << cone.e) - 1
            old = cone.score(closed, 3)
            for slab in slabs:
                _, hit, tie = slab.check(closed, 3, old)
                tests += 1
                hits += hit
                ties += tie
    assert hits > 0 and ties > 0
    print(f"  Interior slabs, {tests} seeded tests, {hits} triggers, {ties} ties")


def unsealed_control():
    # Without sealing the side exit, an optimizer can escape without paying.
    # Directions have scores 2 and 0, penalty 3. Old first-layer edges
    # are both closed. In layer 2 only the sideways exit at e_1 is open.
    cone = Cone((3, 1), 2)
    slab = Slab(cone, 0, 2)
    side = cone.edges[(1, 0), 1]
    closed = ((1 << cone.e) - 1) ^ side
    old = cone.score(closed, 3)
    v, opened, shut = slab.virtual(closed, 3)
    assert v - old > 3
    unsealed = (closed & ~opened) | (shut & ~side)
    score, paths = cone.opt(unsealed, 3)
    assert score > old and any(not (path & unsealed) for path in paths)
    slab.check(closed, 3, old)
    print("  Negative control reproduced the escape through an unsealed exit")


def transport_records(d, k, cap):
    """Check the transport of retained steps for walks in a small lattice."""
    zero = (0,) * d
    steps = [(j, sign) for j in range(d) for sign in (-1, 1)]
    checked = 0
    counts = Counter()
    seen = {}
    for m in range(1, cap + 1):
        for word in product(steps, repeat=m):
            x = zero
            vertices = [x]
            for j, sign in word:
                x = move(x, j, sign)
                vertices.append(x)
            n = sum(x[:k])
            if n <= 0:
                continue
            # Check more than necessary. The final vertex can lie outside
            # the sublattice and self-intersections are allowed.
            level, y = 0, zero
            gaps = [[] for _ in range(n + 1)]
            retained = []
            for pos, (j, sign) in enumerate(word):
                if level < n and sum(vertices[pos + 1][:k]) == level + 1:
                    assert j < k and sign == 1 and sum(vertices[pos][:k]) == level
                    retained.append((pos, j))
                    level += 1
                else:
                    gaps[level].append((j, sign))
            assert level == n
            key = tuple(tuple(g) for g in gaps)
            shift, lifted = zero, []
            for level, (pos, j) in enumerate(retained):
                for t, sign in gaps[level]:
                    shift = move(shift, t, sign)
                assert sum(shift[:k]) == 0
                lifted.append(shift)
                assert add(y, shift) == vertices[pos]
                y = move(y, j)
                assert add(y, shift) == vertices[pos + 1]
            assert sum(abs(t) for t in sub(x, y)) <= m - n
            assert sum(map(len, key)) == m - n
            if key in seen:
                assert seen[key] == tuple(lifted)
            else:
                seen[key] = tuple(lifted)
                counts[(n, m - n)] += 1
            checked += 1
    for (n, r), count in counts.items():
        assert count <= comb(n + r, r) * (2 * d) ** r
    print(f"  d={d}, k={k}, lengths 1..{cap}, {checked} positive-level walks, "
          f"{len(seen)} distinct records")
    return checked


def detour_check(d):
    z = (0,) * d
    e = move(z, 0)
    routes = [[z, e]]
    for j in range(1, d):
        for s in (-1, 1):
            routes.append([z, move(z, j, s), move(e, j, s), e])
    x = z
    long_path = [z]
    for j, count in ((0, -1), (1, 2), (0, 3), (1, -2), (0, -1)):
        for _ in range(abs(count)):
            x = move(x, j, 1 if count > 0 else -1)
            long_path.append(x)
    routes.append(long_path)
    assert len(routes) == 2 * d
    edges = set()
    for route in routes:
        assert route[0] == z and route[-1] == e and 1 <= len(route) - 1 <= 9
        for x, y in zip(route, route[1:]):
            assert sum(abs(a - b) for a, b in zip(x, y)) == 1
            edge = tuple(sorted((x, y)))
            assert edge not in edges
            edges.add(edge)


def pivotal_check(d, n, p):
    """Exact closed-pivotal identity in the finite cones."""
    cone = Cone((1,) * d, n)
    outgoing = [[] for _ in range(n)]
    for (x, j), bit in cone.edges.items():
        outgoing[sum(x)].append((x, move(x, j), bit))
    target = {y for _, y, _ in outgoing[-1]}
    zero = (0,) * d
    exits = Counter()
    masses = Counter()
    derivative_scaled = 0
    prob_closed_piv = 0
    q = 1 - p
    for closed in range(1 << cone.e):
        w = weight(closed, cone.e, p)
        good = set(target)
        for layer in reversed(outgoing):
            good.update(x for x, y, bit in layer if y in good and not closed & bit)
        if zero in good:
            derivative_scaled += w * (cone.e * q - pop(closed))
            continue
        unable = frozenset(x for x, _ in cone.edges if x not in good)
        masses[unable] += w
        reached = {zero}
        for layer in outgoing:
            for x, y, bit in layer:
                if x not in reached:
                    continue
                if y in good:
                    assert closed & bit
                    exits[unable] += w
                elif not closed & bit:
                    reached.add(y)
        for bit in cone.edges.values():
            if closed & bit and any(path & closed == bit for _, path, _, _ in cone.paths):
                prob_closed_piv += w
    assert derivative_scaled == p * prob_closed_piv
    assert prob_closed_piv == sum(exits.values())
    # Recompute phi from the internal product measure independently for
    # each nontrivial W, rather than using the reachability sample above.
    for unable, mass in masses.items():
        inner = [(x, y) for layer in outgoing for x, y, _ in layer
                 if x in unable and y in unable]
        boundary = [x for layer in outgoing for x, y, _ in layer
                    if x in unable and y not in unable]
        total = 0
        for mask in range(1 << len(inner)):
            reached = {zero}
            for i, (x, y) in enumerate(inner):
                if x in reached and not mask & (1 << i):
                    reached.add(y)
            total += weight(mask, len(inner), p) * sum(x in reached for x in boundary)
        assert total * mass == exits[unable] * p.denominator ** len(inner)
    print(f"  Pivotal identity, d={d} n={n}, {len(masses)} failure sets")


def check_gap():
    count = 0
    for d in (2, 3, 4, 10, 128):
        for p in (F(1, 30), F(1, 2), F(9, 10), F(999, 1000)):
            for b in (1, 3, 10):
                a = b + 1
                for r in (F(1), F(2, 3), F(1, 4), F(1, 10)):
                    length = int(2 * a / r) + 1
                    delta = r / 2
                    rho = p ** (length - 1) * (1 - p) ** ((d - 1) * length + 1)
                    margin = (a - b) * rho * (length * delta - a) / (a * length**2)
                    c = min(delta, margin)
                    assert 0 < c <= delta and (1 + delta) * (1 - r) <= 1 - c
                    count += 1
    return count


def mean_score(h, n, a, p):
    cone = Cone(h, n)
    numerator = sum(weight(env, cone.e, p) * cone.score(env, a)
                    for env in range(1 << cone.e))
    return F(numerator, p.denominator ** cone.e)


def sprinkling_check(h, n, a, q, p):
    """Exhaust the pointwise one-layer comparison and its binomial bound."""
    assert 0 < q < p < 1
    cone = Cone(h, n)
    j = h.index(max(h))
    t = (p - q) / (1 - q)
    tests = 0
    for s in range(n):
        slab = Slab(cone, s, 1, j)
        for closed in range(1 << cone.e):
            v, minus_idx = max((base - a * pop(closed & (path & ~slab.bonds)), -i)
                               for i, (base, path, word, _) in enumerate(cone.paths)
                               if word[s] == j)
            extra = cone.paths[-minus_idx][3][s]
            assert v == slab.virtual(closed, a)[0]
            # Opening the designated edge alone is the worst case on
            # success, and retaining all old marks suffices on failure.
            assert cone.score(closed & ~extra, a) >= v
            tests += 1
    rhs = sum(comb(n, r) * t**r * (1-t)**(n-r)
              * (mean_score(h, n-r, a, q) + r*(h[j]-1)) for r in range(n+1))
    lhs = mean_score(h, n, a, p)
    assert lhs >= rhs
    print(f"  Sprinkling d={len(h)}, {tests} layer trials, "
          f"exact mean margin {lhs - rhs}")


def directed_checks():
    print("Directed slabs and exact Bernoulli weights")
    tied = exhaustive((3, 0), 3, 2, F(2, 3))
    tied += exhaustive((3, 1), 3, 3, F(1, 3))
    tied += exhaustive((3, 0, 1), 2, 2, F(3, 5))
    assert tied > 0
    interior_checks()
    for reverse in (False, True):
        full_interior((4, 0), F(1, 32), reverse)
        full_interior((4, 1), F(1, 100), reverse)
    unsealed_control()
    print("First-crossing transport")
    total = sum(transport_records(*args) for args in ((2, 2, 7), (3, 3, 6),
                                           (3, 2, 6), (4, 1, 5)))
    print(f"  {total} walk/subspace checks in total")
    for d in range(2, 129):
        detour_check(d)
    print("Edge-disjoint routes verified in dimensions 2 through 128")
    pivotal_check(2, 3, F(2, 3))
    pivotal_check(3, 2, F(3, 5))
    sprinkling_check((0, 3), 3, 4, F(1, 3), F(2, 3))
    sprinkling_check((3, 0, -1), 2, 5, F(1, 4), F(3, 5))
    print(f"Projection constant checked at {check_gap()} rational parameter choices")


def contact_moments():
    """Check the directed exponential-mass comparison with base two.

    For each array, count distinct open endpoints, then compare the
    tilted mass to the exponential of the penalized optimum. Average
    over the exact product law and compare to the independent frontier
    recursion. Check the one-layer oscillation by grouping all arrays
    with the same exterior.
    """
    cases = 0
    for h, n, a, p in [((3, 0), 3, 4, F(2, 3)), ((0, 2, -1), 2, 2, F(3, 5))]:
        d = len(h)
        tab = distribution(d, p, n)[n]
        cone = Cone(h, n)
        groups = [dict() for _ in range(n)]
        tilts = {}
        for score, mask, word, _ in cone.paths:
            x = tuple(word.count(i) for i in range(d))
            tilts[mask] = (x, F(2)**score)
        moment = F(0)
        for closed in range(1 << cone.e):
            ends = dict(t for mask, t in tilts.items() if not mask & closed)
            value = cone.score(closed, a)
            mass = sum(ends.values(), F(0))
            assert mass <= len(ends) * F(2)**value
            moment += mass * weight(closed, cone.e, p)
            for mask, group in zip(cone.layers, groups):
                exterior = closed & ~mask
                lo, hi = group.get(exterior, (value, value))
                group[exterior] = min(lo, value), max(hi, value)
            cases += 1
        assert all(hi - lo <= a for group in groups for lo, hi in group.values())
        assert moment / p.denominator**cone.e == sum(
            prob * F(2)**(sum(i*j for i, j in zip(z, h))-n) for z, prob in tab.items())
    print(f"  Tilted endpoint masses and layer oscillation on {cases} arrays")


def main():
    checks = (detours, bypass, oriented_slabs, strip_shortcuts, local_product_test,
              signed_arms, link_accounting, records, geometry, selection_bounds,
              finite_scale_descent, component_boundaries, subdivided_fans,
              tilted_counts, graph_examples, forced_edge_and_mixtures,
              count_reductions, fractional_allocation, midpoint_tests,
              projected_moments, parameter_and_cube, slab_chains,
              translated_optima, first_return_checks, moderate_dimensions,
              finite_smoothing, budget_obstructions, matched_descents)
    for test in checks:
        test()
    assert len(checks) == 28
    print(f"{len(checks)} groups passed.")
    directed_checks()
    contact_moments()
    print("PASS  directed suite and contact comparisons. Finite checks only.")


if __name__ == "__main__":
    main()
