# Boundary reduction beyond ℤ/2: sheaves, frames, towers, octonions

**Dev-only research note, 1 January 2027.** Nothing here amends the submitted manuscript or `main`. Statements marked P-Lean are compiled and axiom-audited; M is a bounded numerical check.

## The idea

The finished theorem counts the kernel of a connection Laplacian on the whole graph. Here we keep only a set of boundary vertices, eliminate the rest, and ask what survives. For a symmetric matrix split into boundary and interior,

\[
M=\begin{pmatrix}A&B\\ B^T&D\end{pmatrix},\qquad \Sigma=A-BD^{-1}B^T .
\]

Σ acts on the boundary alone. Three things are true of it under explicit hypotheses: it has the same kernel dimension as the whole, the interior can be rebuilt exactly from it, and it does not depend on the frames chosen in the interior.

## From the vocabulary to the theorems

The programme's words are used here only where they name a definite object.

| Word | Object in this note | Lean |
|---|---|---|
| fibre bundle, sheaf | any finite directed multigraph with a real stalk on each vertex and edge, and two restriction maps per edge | `FiberSheaf` |
| hyperdimensional | each stalk has any finite dimension, and stalks may differ from vertex to vertex | `FiberSheaf.F`, `.H` |
| global section | a field that agrees along every edge; these are exactly the kernel of the Laplacian | `ker_laplacian_iff` |
| holoportation | a global section is rebuilt exactly, and uniquely, from its boundary values | `section_eq_extend`, `isSection_extend_iff` |
| moving frame | an independent invertible matrix at every vertex; interior frames cancel, boundary frames act by congruence | `sheafSchur_reframe` |
| n-cosmo | a chain of nested boundaries; reducing in two stages equals reducing once, so any finite chain collapses | `boundarySchur_tower` |
| hypercomplex | transport in any division ring (ℝ, ℂ, ℍ), then the octonions, where the division-ring theorem fails | `HypercomplexBalance` |
| n-manifold | **nothing here.** The base is a graph. No smooth manifold, curvature or continuum limit is used | none |

"n-cosmo" has no standard definition; the row above is a reading, not a definition of the term.

## Results

**1. Reduction (P-Lean).** If every restriction map is injective and the boundary meets every connected component, the interior block is invertible and dim ker Σ equals the dimension of the space of global sections (`sheafSchur_kernel_dim`). Both hypotheses matter: dropping either one gives a singular interior in the test script.

**2. Least energy (P-Lean).** For a positive semidefinite M with invertible interior, yᵀΣy is the smallest energy among all extensions of y (`boundarySchur_energy_le`, attained by `boundarySchur_energy_eq`).

**3. The old theory is a special case (P-Lean).** For every finite `ConnGraph`, in both modes, half the oriented incidence Gram matrix is `ConnGraph.laplacian` (`halfOrientedGram_eq_laplacian`), and that is half the Laplacian of an explicit sheaf (`half_toSheaf_laplacian`). The first statement was the named open target in `OrientedGraphBridge.lean`.

**4. All or nothing (P-Lean).** On a connected graph with nonzero transports in a division ring, a nonzero parallel section exists exactly when the transport is a pure gauge (`exists_parallel_iff_pureGauge`), and then every parallel section is that one times a constant on the right (`parallel_eq_mul_const`). This is "balanced or not", without commutativity.

**5. The octonions break it (P-Lean).** Put the units i, j, k on a triangle. Over ℍ the holonomy is ijk = -1 and only the zero section is parallel. Over the octonions, i(j(kx)) is not (ijk)x: it sends (c, d) to (-c, d). The parallel sections form a real space of dimension 4, inside a fibre of dimension 8 (`finrank_octTriangle`). So "all or nothing" uses associativity.

**R (1 January 2027).** An earlier version of this paragraph concluded that the balanced/unbalanced distinction itself needs associativity. That was too strong. The criterion "a nonzero section exists exactly when the transport is a pure gauge" holds over the octonions without change; only the size of the section space is different. See [OCTONION_BALANCE.md](OCTONION_BALANCE.md).

## Evidence

- **P-Lean:** 26 declarations in `SchurTower`, `HypercomplexBalance` and `SheafBoundary`, audited by the `dev` workflow.
- **M:** [`test_sheaf_holography.py`](test_sheaf_holography.py) rebuilds every object in numpy without reading the Lean files. 381 random sheaves (257 with nonzero sections) give 0 kernel mismatches; 1,520 small graphs and modes give 0 mismatches for the half-Gram identity; section 5 is checked against an independent Cayley-Dickson product.
- **Not claimed:** novelty. Schur complements, their quotient law and the Dirichlet principle are classical; cellular sheaf Laplacians are due to [Hansen and Ghrist](https://arxiv.org/abs/1808.01513); quaternion-unit gain graphs are in the literature cited in the README.

## Open (H)

- Complex and quaternionic Hermitian stalks in Lean. The sheaf module is over ℝ; ℂ and ℍ enter only as real stalks.
- Octonionic transport on a general graph: answered in part in [OCTONION_BALANCE.md](OCTONION_BALANCE.md), which lists what is left.
- The pseudo-inverse case, where the boundary misses a component.
- Any continuum or manifold statement.
