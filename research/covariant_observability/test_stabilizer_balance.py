"""Independent numerical controls for StabilizerBalance, OctonionSpectrum and
OctonionStabilizer. Bounded measurement, not a proof; the Lean files are not read.
Run: python research/covariant_observability/test_stabilizer_balance.py
"""
from __future__ import annotations

import collections
import itertools
import json

import numpy as np

from test_sheaf_holography import left

SEED = 20270103
rng = np.random.default_rng(SEED)


def graph(n, extra):
    """Random connected multigraph: a random tree plus `extra` edges (loops allowed)."""
    edges = [(k, int(rng.integers(k))) for k in range(1, n)]
    return edges + [tuple(int(v) for v in rng.integers(n, size=2)) for _ in range(extra)]


def section_dim(n, edges, ts):
    m = len(ts[0])
    d = np.zeros((m * len(edges), m * n), dtype=complex)
    for r, ((a, b), t) in enumerate(zip(edges, ts)):
        d[m*r:m*r+m, m*a:m*a+m] += np.eye(m)
        d[m*r:m*r+m, m*b:m*b+m] -= t
    return m * n - int(np.linalg.matrix_rank(d, tol=1e-8))


def monodromy_order(n, edges, ts, cap=5000):
    """Order of the closed-walk group at vertex 0, by spanning tree and closure."""
    m = len(ts[0])
    h = {0: np.eye(m, dtype=complex)}          # x_v = h_v x_0
    while len(h) < n:
        for (a, b), t in zip(edges, ts):
            if b in h and a not in h:
                h[a] = t @ h[b]
            elif a in h and b not in h:
                h[b] = np.linalg.inv(t) @ h[a]
    gens = [np.linalg.inv(h[a]) @ t @ h[b] for (a, b), t in zip(edges, ts)]
    def key(g):
        return tuple((np.round(g, 6) + 0.0).ravel())
    seen, todo = {key(np.eye(m, dtype=complex))}, [np.eye(m, dtype=complex)]
    while todo:
        g = todo.pop()
        for s in gens:
            p = s @ g
            k = key(p)
            if k not in seen:
                seen.add(k)
                todo.append(p)
                if len(seen) > cap:
                    raise SystemExit("monodromy group larger than expected")
    return len(seen)


def labels_with_section(draw, phases, n, edges):
    """Random labels, redrawn edge by edge until some section survives. Uniform
    labels almost always give dimension 0, where the law says nothing."""
    ts = []
    for k in range(len(edges)):
        for _ in range(40):
            t = draw()
            live = [p * t for p in phases if section_dim(n, edges[:k+1], ts + [p * t]) > 0]
            if live:
                ts.append(live[rng.integers(len(live))])
                break
        else:
            return None
    return ts


def count_law(draw, phases, m, trials, max_n=4, max_extra=5):
    """Every nonzero dimension must satisfy dim * |monodromy| = m."""
    dims, bad = collections.Counter(), 0
    for trial in range(trials):
        n = int(rng.integers(1, max_n + 1))
        edges = graph(n, int(rng.integers(1, max_extra + 1)))
        ts = [draw() for _ in edges] if trial % 4 == 0 else \
            labels_with_section(draw, phases, n, edges)
        if ts is None:
            continue
        d = section_dim(n, edges, ts)
        dims[d] += 1
        bad += d != 0 and d * monodromy_order(n, edges, ts) != m
    return {"dims": {int(k): v for k, v in sorted(dims.items())}, "violations": int(bad)}


def basis_unit(m):
    ls = [left(e) for e in np.eye(m)]
    return lambda: rng.choice([1, -1]) * ls[rng.integers(m)]


def weyl(d, n):
    """Random Weyl operator on (Z/d)^n with a d-th root of unity as scalar."""
    w = np.exp(2j * np.pi / d)
    pts = list(itertools.product(range(d), repeat=n))
    idx = {p: i for i, p in enumerate(pts)}

    def draw():
        c, a, t = rng.integers(d), rng.integers(d, size=n), rng.integers(d, size=n)
        out = np.zeros((d**n, d**n), dtype=complex)
        for p in pts:
            q = tuple(int(v) for v in (np.array(p) + t) % d)
            out[idx[p], idx[q]] = w ** int((c + a @ np.array(p)) % d)
        return out
    return draw


def signed_bases():
    """Sign changes of the basis that turn all eight units into Weyl operators."""
    ls = [left(e) for e in np.eye(8)]
    chars = {tuple(s * (-1) ** bin(a & j).count("1") for j in range(8))
             for a in range(8) for s in (1, -1)}
    good = []
    for e in itertools.product([1, -1], repeat=7):
        d = np.diag((1,) + e)
        if all(tuple(int((d @ l @ d)[j, j ^ i]) for j in range(8)) in chars
               for i, l in enumerate(ls)):
            good.append((1,) + e)
    return {"count": len(good), "standard_basis_works": (1,) * 8 in good,
            "lean_choice_works": (1,) * 7 + (-1,) in good}


def never_seven(trials=1500):
    """Gauge-generated labels on small graphs, which always have a section."""
    dims = collections.Counter()
    for _ in range(trials):
        n = int(rng.integers(1, 6))
        edges = graph(n, int(rng.integers(1, 5)))
        g = rng.normal(size=(n, 8))
        # left(a) @ b is the product a*b; conj flips the imaginary part
        cj = np.array([1] + [-1] * 7)
        ts = [left(left(g[a]) @ (cj * g[b]) / (g[b] @ g[b])) for a, b in edges]
        dims[section_dim(n, edges, ts)] += 1
    reflection = np.diag([-1.0] + [1.0] * 7)
    return {"dims": {int(k): v for k, v in sorted(dims.items())},
            "reflection_control": section_dim(1, [(0, 0)], [reflection])}


def main():
    res = {
        "seed": SEED,
        "signed_bases": signed_bases(),
        "octonion_units": count_law(basis_unit(8), [1, -1], 8, 600, 6, 9),
        "two_qutrits": count_law(weyl(3, 2), [np.exp(2j*np.pi*k/3) for k in range(3)], 9, 300),
        "one_ququart": count_law(weyl(4, 1), [1, 1j, -1, -1j], 4, 300),
        "sedenion_units_control": count_law(basis_unit(16), [1, -1], 16, 300),
        "never_seven": never_seven(),
    }
    sb, o = res["signed_bases"], res["octonion_units"]
    checks = {
        "basis": sb["lean_choice_works"] and not sb["standard_basis_works"],
        "octonion_law": o["violations"] == 0 and set(o["dims"]) == {0, 1, 2, 4, 8},
        "qutrit_law": res["two_qutrits"]["violations"] == 0
        and set(res["two_qutrits"]["dims"]) == {0, 1, 3, 9},
        "ququart_law": res["one_ququart"]["violations"] == 0
        and set(res["one_ququart"]["dims"]) == {0, 1, 2, 4},
        "sedenions_break_the_law": res["sedenion_units_control"]["violations"] > 0,
        "no_seven": 7 not in res["never_seven"]["dims"],
        "reflection_gives_seven": res["never_seven"]["reflection_control"] == 7,
    }
    res["checks"] = checks
    print(json.dumps(res, indent=2))
    if not all(checks.values()):
        raise SystemExit("failed: " + ", ".join(c for c, v in checks.items() if not v))


if __name__ == "__main__":
    main()
