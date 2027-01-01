# What survives of balance over the octonions

**Dev-only research note, 1 January 2027.** Follows [SHEAF_HOLOGRAPHY.md](SHEAF_HOLOGRAPHY.md). Labels: P-Lean compiled and axiom-audited, P-math conventional argument needing review, M bounded measurement, H open.

## Setting

A finite graph carries a nonzero octonion \(q_e\) on each directed edge, acting by left multiplication. A field \(x\) is parallel when \(x_{src(e)}=q_e\,x_{dst(e)}\) on every edge. The transport is a *pure gauge* when \(q_e=g_{src(e)}\,g_{dst(e)}^{-1}\) for some nowhere-zero field \(g\).

Over a division ring "balanced" means two things at once: a section exists, and all others are right multiples of it. Over the octonions these come apart.

## 1. Existence survives (P-Lean)

On every connected graph, a nonzero parallel section exists exactly when the transport is a pure gauge (`oct_exists_parallel_iff_pureGauge`).

The reason is short. If \(x=q y\) with \(y\ne0\), then \(q=x y^{-1}\), because \((q y)y^{-1}=q\). Conversely \((g h^{-1})h=g\). Both are the right alternative law, which octonions satisfy. Each edge involves only two octonions at a time, and any two octonions generate an associative algebra. So a single edge never sees the failure of associativity.

## 2. Rigidity becomes an associator condition (P-Lean)

Let \(g\) be a section. The field \(g_v c\) is a section exactly when

\[(q_e\,g_{dst(e)})\,c=q_e\,(g_{dst(e)}\,c)\quad\text{on every edge}\]

(`octParallel_mul_const_iff`). Here a third octonion enters, and associativity matters. Over a division ring the condition is empty, which is the old rigidity theorem. Not every section has the form \(g_v c\), so this describes right multiples, not the whole section space.

## 3. Which dimensions occur

A section is fixed by its value at one vertex, so the section space has real dimension at most 8 (`finrank_octSections_le`, P-Lean). Within that bound:

| Dimension | Where | Label |
|---|---|---|
| 8 | trivial transport | immediate |
| 6, 5, 3 | 7-cycles sharing one vertex | M |
| 4 | triangle with i, j, k | P-Lean |
| 2 | generic gauge on a cycle of length 5 to 8 | M |
| 1 | K₄ with six different imaginary units | P-Lean (`finrank_octK4`) |
| 0 | generic transport on a graph with enough cycles | M |
| **7** | **never** | P-Lean (`finrank_octSections_ne_seven`) |

**Why 7 is impossible (P-Lean; the formal proof, in [STABILIZER_BALANCE.md](STABILIZER_BALANCE.md), gets the determinant from square roots instead of connectedness).** Suppose the space has dimension 7. Transport round a closed walk at a vertex \(v\) is a composite of left multiplications and their inverses. Left multiplication by \(q\) is \(|q|\) times an orthogonal map of determinant 1, since the unit sphere is connected and contains 1. The composite fixes nonzero vectors, so its scale factor is 1 and it lies in SO(8). An element of SO(8) fixing a 7-dimensional subspace is the identity. So every closed walk acts trivially and the dimension is 8, a contradiction. The same argument shows that on a graph with one independent cycle the dimension is even (P-math).

Over ℍ, K₄ allows only 0 or 4.

**Generic gauges on one cycle (M).** Length 1 or 2 gives 8, length 3 or 4 gives 4, length 5 to 8 gives 2. On K₄ and K₅ a generic gauge gives 1: the gauge and its real multiples are the only sections.

## 4. Basis units: always 0 or a power of two (P-Lean)

If every label is \(\pm1\) or \(\pm e_i\), the dimension is 0, 1, 2, 4 or 8, on any connected graph (`finrank_octSections_basis`). The formal proof uses only that closed walks are scalar or traceless; see [STABILIZER_BALANCE.md](STABILIZER_BALANCE.md).

**Proof on paper.** The operators \(L_1,\dots,L_7\) square to \(-1\) and anticommute, and their product is \(\pm1\). So closed walks act by signed products of distinct \(L_i\). Two such products commute or anticommute, and each squares to \(\pm1\). If a nonzero vector is fixed, \(-1\) is not in the monodromy group, so the group is commutative and every element squares to 1. Hence it has \(2^k\) elements. Each product of between one and six distinct \(L_i\) anticommutes with some \(L_j\), so its trace is 0. The fixed space has dimension equal to the average trace, \(8/2^k\). This is the counting rule of a stabilizer code on three qubits. The random searches agree: only 0, 1, 2, 4 and 8 appeared.

The dimensions 3, 5 and 6 therefore need labels that are not basis units.

## 5. Reading

For associative transport, a section remembers the gauge up to a constant of the algebra. For a generic octonionic gauge on K₄ or K₅, it remembers it up to a real number (M). Losing associativity does not destroy balance; it removes the freedom left inside it.

## Not claimed

No novelty. Alternativity of the octonions and the generation of SO(8) by their left multiplications are classical. A brief search on 1 January 2027 found gain graphs over groups and related work on quasigroups, and nothing on this exact statement, but that is not a literature review.

## Open (H)

- A proof of the generic cycle values 4, 4, 2, 2, ...
- A label-level rule for the dimension when the transports are not basis units.
