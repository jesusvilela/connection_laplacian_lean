"""Independent numerical controls for OctonionBalance.lean.

Bounded measurement, not a proof. Octonions are rebuilt by a recursive
Cayley-Dickson product; the Lean files are not read.
Run: python research/covariant_observability/test_octonion_balance.py
"""
from __future__ import annotations

import collections
import itertools
import json

import numpy as np

from test_sheaf_holography import cd, conj, kdim, left

SEED = 20270102
rng = np.random.default_rng(SEED)
I8 = np.eye(8)


def unit(m=8):
    v = rng.normal(size=m)
    return v / np.linalg.norm(v)


def operator(n, edges, qs):
    m = len(qs[0])
    d = np.zeros((m * len(edges), m * n))
    for r, ((a, b), q) in enumerate(zip(edges, qs)):
        d[m*r:m*r+m, m*a:m*a+m] += np.eye(m)
        d[m*r:m*r+m, m*b:m*b+m] -= left(q)
    return d


def cycle(n):
    return [(k, (k + 1) % n) for k in range(n)]


def gauge(g, edges):
    return [cd(g[a], conj(g[b])) for a, b in edges]


def existence():
    """Gauge => g is a section. Section => it is a gauge. Generic => neither."""
    worst, generic_zero, trials = 0.0, 0, 200
    for _ in range(trials):
        n = int(rng.integers(3, 7))
        edges = [(k, k + 1) for k in range(n - 1)] + [
            tuple(map(int, rng.choice(n, 2, replace=False))) for _ in range(3)]
        g = [unit() for _ in range(n)]
        qs = gauge(g, edges)
        worst = max(worst, float(np.abs(operator(n, edges, qs) @ np.concatenate(g)).max()))
        # recover the transport from an arbitrary section, not from g itself
        d = operator(n, edges, qs)
        null = np.linalg.svd(d)[2][-kdim(d):]
        x = (rng.normal(size=len(null)) @ null).reshape(n, 8)
        for (a, b), q in zip(edges, qs):
            worst = max(worst, float(np.abs(cd(x[a], conj(x[b])) / (x[b] @ x[b]) - q).max()))
        generic_zero += kdim(operator(n, edges, [unit() for _ in edges])) == 0
    return {"trials": trials, "max_error": worst, "generic_without_section": generic_zero}


def cycle_dims():
    return {n: dict(collections.Counter(
        kdim(operator(n, cycle(n), gauge([unit() for _ in range(n)], cycle(n))))
        for _ in range(100))) for n in range(1, 9)}


def k4():
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 1)]
    witness = kdim(operator(4, edges, [I8[i] for i in (3, 5, 2, 1, 6, 7)]))
    generic = collections.Counter(
        kdim(operator(4, edges, gauge([unit() for _ in range(4)], edges))) for _ in range(100))
    quaternion = collections.Counter(
        kdim(operator(4, edges, gauge([unit(4) for _ in range(4)], edges))) for _ in range(100))
    return {"witness_dim": witness, "generic_gauge": dict(generic), "quaternion_gauge": dict(quaternion)}


def word_for(target, n=7):
    """n unit octonions whose left multiplications compose to `target`."""
    def prod(z):
        m = I8
        for v in z:
            m = m @ left(v / np.linalg.norm(v))
        return m
    for _ in range(60):
        z = rng.normal(size=(n, 8))
        for _ in range(60):
            z /= np.linalg.norm(z, axis=1, keepdims=True)
            r = (prod(z) - target).ravel()
            if np.abs(r).max() < 1e-12:
                return list(z)
            ls = [left(v) for v in z]
            cols = []
            for k in range(n):
                pre, post = I8, I8
                for m in ls[:k]:
                    pre = pre @ m
                for m in ls[k + 1:]:
                    post = post @ m
                for e in I8:
                    cols.append((pre @ left(e - (e @ z[k]) * z[k]) @ post).ravel())
            z = z - np.linalg.lstsq(np.array(cols).T, r, rcond=1e-9)[0].reshape(n, 8)
    raise SystemExit("no word found")


def spectrum():
    """Realize dimensions 6, 5, ..., 0 by 7-cycles wedged at one vertex. Each
    cycle has monodromy a half turn in one coordinate plane."""
    words, out = [], {}
    for k in range(7):
        t = np.eye(8)
        t[k, k] = t[k + 1, k + 1] = -1
        words.append(word_for(t))
        n, edges, qs = 1, [], []
        for w in words:
            vs = [0] + list(range(n, n + 6))
            edges += [(vs[i], vs[(i + 1) % 7]) for i in range(7)]
            qs += w
            n += 6
        out[k + 1] = kdim(operator(n, edges, qs))
    return out


def orientation():
    """det of every left multiplication is +1: why dimension 7 is impossible."""
    return float(max(abs(np.linalg.det(left(unit())) - 1) for _ in range(200)))


def main():
    res = {"seed": SEED, "existence": existence(), "cycle_dims": cycle_dims(),
           "k4": k4(), "wedge_dims": spectrum(), "max_det_defect": orientation()}
    ex, k = res["existence"], res["k4"]
    checks = {
        "existence_survives": ex["max_error"] < 1e-9,
        "negative_control": ex["generic_without_section"] == ex["trials"],
        "cycles": [list(v) for v in res["cycle_dims"].values()] == [[8], [8], [4], [4], [2], [2], [2], [2]],
        "k4_witness": k["witness_dim"] == 1 and list(k["generic_gauge"]) == [1],
        "k4_quaternion_control": list(k["quaternion_gauge"]) == [4],
        "all_but_seven": list(res["wedge_dims"].values()) == [6, 5, 4, 3, 2, 1, 0],
        "orientation": res["max_det_defect"] < 1e-12,
    }
    res["checks"] = checks
    print(json.dumps(res, indent=2, default=lambda o: o.item() if hasattr(o, "item") else str(o)))
    if not all(checks.values()):
        raise SystemExit("failed: " + ", ".join(c for c, v in checks.items() if not v))


if __name__ == "__main__":
    main()
