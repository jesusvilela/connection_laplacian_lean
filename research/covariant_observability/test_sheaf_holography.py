"""Independent numerical controls for the sheaf boundary-reduction modules.

Nothing here is a proof, and nothing here reads the Lean files: every object is
rebuilt from its definition in numpy. Each positive claim has a matched
negative control in which one hypothesis is removed.
Run: python research/covariant_observability/test_sheaf_holography.py
"""
from __future__ import annotations

import itertools
import json

import numpy as np

SEED = 20270101
rng = np.random.default_rng(SEED)
TOL = 1e-8


def kdim(m: np.ndarray) -> int:
    if min(m.shape) == 0:
        return m.shape[1]
    s = np.linalg.svd(m, compute_uv=False)
    return m.shape[1] - int((s > TOL * max(1.0, s[0])).sum())


def schur(m, b, i):
    return m[np.ix_(b, b)] - m[np.ix_(b, i)] @ np.linalg.solve(m[np.ix_(i, i)], m[np.ix_(i, b)])


def err(a, b):
    return float(np.abs(a - b).max() / max(1.0, np.abs(b).max())) if a.size else 0.0


def components(n, edges):
    c = list(range(n))
    for a, b in edges:
        ca, cb = c[a], c[b]
        c = [ca if t == cb else t for t in c]
    return c


def random_sheaf(planted):
    """Stalks of different sizes, a directed multigraph, loops allowed.
    `planted` builds restriction maps that share a 1-dimensional section."""
    n = int(rng.integers(3, 7))
    dims = rng.integers(1, 5, n)
    edges = [tuple(map(int, rng.integers(0, n, 2))) for _ in range(int(rng.integers(n - 1, 2 * n)))]
    sec = [rng.normal(size=d) for d in dims]
    maps = []
    for a, b in edges:
        h = int(max(dims[a], dims[b]) + rng.integers(0, 2))
        ra, rb = rng.normal(size=(h, dims[a])), rng.normal(size=(h, dims[b]))
        if planted:
            gap = ra @ sec[a] - rb @ sec[b]
            if a == b:
                ra = ra - np.outer(gap, sec[a]) / (sec[a] @ sec[a])
            else:
                rb = rb + np.outer(gap, sec[b]) / (sec[b] @ sec[b])
        maps.append((ra, rb))
    return n, dims, edges, maps


def coboundary(dims, edges, maps):
    off = np.concatenate([[0], np.cumsum(dims)])
    rows = []
    for (a, b), (ra, rb) in zip(edges, maps):
        r = np.zeros((ra.shape[0], off[-1]))
        r[:, off[a]:off[a + 1]] += ra
        r[:, off[b]:off[b + 1]] -= rb
        rows.append(r)
    return np.vstack(rows), off


def sheaf_suite(trials=400):
    out = dict(cases=0, nonzero_section_spaces=0, kernel_mismatch=0, max_rebuild=0.0,
               max_frame=0.0, max_tower=0.0, max_dirichlet_gap=0.0)
    for t in range(trials):
        n, dims, edges, maps = random_sheaf(planted=t % 2 == 0)
        if any(np.linalg.matrix_rank(r) < r.shape[1] for pair in maps for r in pair):
            continue
        d, off = coboundary(dims, edges, maps)
        lap = d.T @ d
        comp = components(n, edges)
        # one vertex per component, then a few more: the boundary meets everything
        bv = {comp.index(c) for c in set(comp)} | {v for v in range(n) if rng.random() < 0.25}
        if len(bv) == n:
            continue
        idx = lambda vs: [k for v in sorted(vs) for k in range(off[v], off[v + 1])]
        iv = set(range(n)) - bv
        b, i = idx(bv), idx(iv)
        if np.linalg.cond(lap[np.ix_(i, i)]) > 1e7:
            continue
        s = schur(lap, b, i)
        out["cases"] += 1
        k = kdim(d)
        out["nonzero_section_spaces"] += k > 0
        out["kernel_mismatch"] += kdim(s) != k
        # exact reconstruction of global sections from the boundary
        if k:
            null = np.linalg.svd(lap)[2][-k:].T
            rebuilt = -np.linalg.solve(lap[np.ix_(i, i)], lap[np.ix_(i, b)] @ null[b])
            out["max_rebuild"] = max(out["max_rebuild"], err(rebuilt, null[i]))
        # independent invertible frames, one per vertex
        fr = [np.linalg.qr(rng.normal(size=(x, x)))[0] @ np.diag(rng.uniform(.5, 2, x)) for x in dims]
        d2, _ = coboundary(dims, edges, [(ra @ fr[a], rb @ fr[e]) for (a, e), (ra, rb) in zip(edges, maps)])
        s2 = schur(d2.T @ d2, b, i)
        g = np.zeros((off[-1], off[-1]))
        for v in range(n):
            g[off[v]:off[v + 1], off[v]:off[v + 1]] = fr[v]
        gb = g[np.ix_(b, b)]
        out["max_frame"] = max(out["max_frame"], err(s2, gb.T @ s @ gb))
        # two stages equal one
        if len(iv) > 1:
            cut = set(sorted(iv)[:1])
            mid = idx(bv | cut)
            one = schur(lap, mid, idx(iv - cut))
            pb = [mid.index(x) for x in b]
            pi = [mid.index(x) for x in idx(cut)]
            out["max_tower"] = max(out["max_tower"], err(schur(one, pb, pi), s))
        # Dirichlet: no extension has less energy than the reduced form
        y = rng.normal(size=len(b))
        x = rng.normal(size=off[-1])
        x[b] = y
        out["max_dirichlet_gap"] = max(out["max_dirichlet_gap"], float(y @ s @ y - x @ lap @ x))
    return out


def sheaf_negative_controls():
    """Drop injectivity, then drop the boundary condition: the interior block
    must be singular, so the hypotheses are doing work."""
    # path 0 - 1 with a zero restriction at the interior vertex
    d = np.hstack([np.eye(2), -np.array([[1.0, 0], [0, 0]])])
    a = kdim((d.T @ d)[2:, 2:])
    # two components, boundary only in the first
    d = np.zeros((2, 4)); d[0, :2] = [1, -1]; d[1, 2:] = [1, -1]
    b = kdim((d.T @ d)[1:, 1:])
    return {"noninjective_interior_nullity": a, "missed_component_interior_nullity": b}


def z2_half_gram():
    """halfOrientedGram_eq_laplacian on every graph with at most 4 vertices,
    every wrap choice, both modes."""
    sx, n_cases, bad = np.array([[0, 1], [1, 0]]), 0, 0
    for n in range(1, 5):
        pairs = list(itertools.combinations(range(n), 2))
        for state in itertools.product((0, 1, 2), repeat=len(pairs)):  # absent, plain, wrap
            for mobius in (False, True):
                lap, rows = np.zeros((2 * n, 2 * n)), []
                for (a, b), st in zip(pairs, state):
                    if not st:
                        continue
                    u = sx if (st == 2 and mobius) else np.eye(2)
                    for s, t in ((a, b), (b, a)):
                        lap[2*s:2*s+2, 2*s:2*s+2] += np.eye(2)
                        lap[2*s:2*s+2, 2*t:2*t+2] -= u
                        r = np.zeros((2, 2 * n)); r[:, 2*s:2*s+2] += np.eye(2); r[:, 2*t:2*t+2] -= u
                        rows.append(r)
                d = np.vstack(rows) if rows else np.zeros((0, 2 * n))
                n_cases += 1
                bad += not np.array_equal(d.T @ d / 2, lap)
    return {"cases": n_cases, "mismatches": bad}


def conj(x):
    return np.concatenate([x[:1], -x[1:]])


def cd(x, y):
    """Cayley-Dickson product (a,b)(c,d) = (ac - d*b, da + bc*), recursively."""
    if len(x) == 1:
        return x * y
    h = len(x) // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    return np.concatenate([cd(a, c) - cd(conj(d), b), cd(d, a) + cd(b, conj(c))])


def left(q):
    return np.column_stack([cd(q, e) for e in np.eye(len(q))])


def parallel_dim(n, edges, qs):
    m = len(qs[0])
    d = np.zeros((m * len(edges), m * n))
    for r, ((a, b), q) in enumerate(zip(edges, qs)):
        d[m*r:m*r+m, m*a:m*a+m] += np.eye(m)
        d[m*r:m*r+m, m*b:m*b+m] -= left(q)
    return kdim(d)


def hypercomplex():
    unit = lambda m: (lambda v: v / np.linalg.norm(v))(rng.normal(size=m))
    tri = [(0, 1), (1, 2), (2, 0)]
    seen = {}
    for m in (1, 2, 4):  # associative: R, C, H
        dims = set()
        for t in range(200):
            n = int(rng.integers(3, 6))
            edges = [(k, k + 1) for k in range(n - 1)] + [
                tuple(map(int, rng.integers(0, n, 2))) for _ in range(2)]
            if t % 2:
                g = [unit(m) for _ in range(n)]
                qs = [cd(g[a], conj(g[b])) for a, b in edges]
            else:
                qs = [unit(m) for _ in edges]
            dims.add(parallel_dim(n, edges, qs))
        seen[m] = sorted(dims)
    e = np.eye(8)
    # the quaternion subalgebra: i, j, k with ijk = -1
    octo = parallel_dim(3, tri, [e[1], e[2], e[3]])
    quat = parallel_dim(3, tri, [np.eye(4)[1], np.eye(4)[2], np.eye(4)[3]])
    norm = max(abs(np.linalg.norm(cd(x, y)) - 1) for x, y in ((unit(8), unit(8)) for _ in range(200)))
    return {"associative_dims_by_algebra": seen, "octonion_triangle_dim": octo,
            "quaternion_triangle_dim": quat, "octonion_norm_defect": float(norm)}


def main():
    res = {"seed": SEED, "sheaf": sheaf_suite(), "negative": sheaf_negative_controls(),
           "z2_half_gram": z2_half_gram(), "hypercomplex": hypercomplex()}
    s, h = res["sheaf"], res["hypercomplex"]
    checks = {
        "enough_cases": s["cases"] >= 200 and s["nonzero_section_spaces"] >= 50,
        "kernel": s["kernel_mismatch"] == 0,
        "rebuild": s["max_rebuild"] < 1e-5,
        "frame": s["max_frame"] < 1e-5,
        "tower": s["max_tower"] < 1e-5,
        "dirichlet": s["max_dirichlet_gap"] < 1e-6,
        "negative_controls": all(v > 0 for v in res["negative"].values()),
        "half_gram": res["z2_half_gram"]["mismatches"] == 0,
        "all_or_nothing": all(d == [0, m] for m, d in h["associative_dims_by_algebra"].items()),
        "octonion_partial": h["octonion_triangle_dim"] == 4 and h["octonion_norm_defect"] < 1e-12,
        "quaternion_zero": h["quaternion_triangle_dim"] == 0,
    }
    res["checks"] = checks
    print(json.dumps(res, indent=2, default=lambda o: o.item() if hasattr(o, "item") else str(o)))
    if not all(checks.values()):
        raise SystemExit("failed: " + ", ".join(k for k, v in checks.items() if not v))


if __name__ == "__main__":
    main()
