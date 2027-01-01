import ConnectionLaplacian

/-!
Trust-boundary audit for the public theorem spine.

This file is compiled separately in CI.  Its output is checked by
`scripts/audit_trust.py`; only Lean/Mathlib's standard logical axioms are
allowed.  A project-local axiom entering any representative end theorem makes
the workflow fail.
-/

#print axioms ConnectionLaplacian.ConnGraph.cover_charpoly_eq_scalar_times_mobius
#print axioms ConnectionLaplacian.ConnGraph.cover_charpoly_roots_eq_union
#print axioms ConnectionLaplacian.ConnGraph.cover_charpoly_root_count_eq_sum
#print axioms ConnectionLaplacian.ConnGraph.isBalanced_iff_closedWalk_wrap_even
#print axioms ConnectionLaplacian.ConnGraph.signedLaplacianMobius_posSemidef
#print axioms ConnectionLaplacian.ConnGraph.numBalancedComponents_monotone_remove_nonwrap_nonbridge
#print axioms ConnectionLaplacian.ConnGraph.mobius_charpoly_roots_eq_union
#print axioms ConnectionLaplacian.ConnGraph.frobenius_laplacian_decomposes
#print axioms ConnectionLaplacian.ConnGraph.trace_mul_scalar_signed_eq

/-! Full n-cycle characteristic polynomials and spectral multisets (n ≥ 3).
     Includes the independently checked Fourier eigen-equations, invertible
     Vandermonde assembly, complex formulas, and real cosine descent. -/
#print axioms ConnectionLaplacian.Cycle.charpoly_of_vandermonde_eigenbasis
#print axioms ConnectionLaplacian.Cycle.scalarCycle_eigenvector_complex
#print axioms ConnectionLaplacian.Cycle.signedCycle_eigenvector_complex
#print axioms ConnectionLaplacian.Cycle.scalarCycle_charpoly_complex
#print axioms ConnectionLaplacian.Cycle.signedCycle_charpoly_complex
#print axioms ConnectionLaplacian.Cycle.scalarCycle_charpoly_real
#print axioms ConnectionLaplacian.Cycle.signedCycle_charpoly_real
#print axioms ConnectionLaplacian.Cycle.scalarCycle_roots_real
#print axioms ConnectionLaplacian.Cycle.signedCycle_roots_real

/-! Matrix-identification assumptions are explicit in the graph-level
     transfer statements; no theorem assumes a graph is a cycle merely
     because it has the right number of vertices. -/
#print axioms ConnectionLaplacian.Cycle.scalarCycle_charpoly_of_graph_reindex
#print axioms ConnectionLaplacian.Cycle.signedCycle_charpoly_of_graph_reindex
#print axioms ConnectionLaplacian.Cycle.scalarCycle_roots_of_graph_reindex
#print axioms ConnectionLaplacian.Cycle.signedCycle_roots_of_graph_reindex
#print axioms ConnectionLaplacian.Cycle.mobius_connection_roots_of_cycle_reindex

/-! Added with the 2026-10-18 review adjudication: the bridge-deletion
     theorem without the unused non-wrap hypothesis, and the flat trace. -/
#print axioms ConnectionLaplacian.ConnGraph.numBalancedComponents_monotone_remove_nonbridge
#print axioms ConnectionLaplacian.ConnGraph.trace_laplacian_flat

/-! L18: all-negative Russell Z/2 specialization. -/
#print axioms ConnectionLaplacian.ConnGraph.allNegative_signed_eq_signless
#print axioms ConnectionLaplacian.ConnGraph.allNegative_balanced_iff_bipartite
#print axioms ConnectionLaplacian.ConnGraph.allNegative_balanced_count_eq_bipartite
#print axioms ConnectionLaplacian.ConnGraph.allNegative_signless_kernel_dim
#print axioms ConnectionLaplacian.ConnGraph.allNegative_connection_kernel_dim

/-! L19: abstract finite-dimensional moving-frame covariance for matrix jets. -/
#print axioms ConnectionLaplacian.RussellMovingFrame.covariantDerivative_transport

/-! L20: typed four-edge crosscovariance path defect and rank. -/
#print axioms ConnectionLaplacian.RussellGaugeObstruction.inverse_middle_block
#print axioms ConnectionLaplacian.RussellGaugeObstruction.obstruction_natural
#print axioms ConnectionLaplacian.RussellGaugeObstruction.rank_covariant
#print axioms ConnectionLaplacian.RussellGaugeObstruction.obstruction_rank_invariant
#print axioms ConnectionLaplacian.RussellMovingFrame.gaugeConnection_intertwines

/-! L21: spectral pencil similarity and characteristic polynomial transport. -/
#print axioms ConnectionLaplacian.RussellGaugeObstruction.spectralPencil_covariant
#print axioms ConnectionLaplacian.RussellGaugeObstruction.charpoly_inverse_conjugate
#print axioms ConnectionLaplacian.RussellGaugeObstruction.spectralPencil_charpoly_invariant

/-! Boundary reduction (Schur complement) and kernel dimension. -/
#print axioms ConnectionLaplacian.finrank_ker_fromBlocks_eq_schur
#print axioms ConnectionLaplacian.finrank_ker_boundarySchur
#print axioms ConnectionLaplacian.ConnGraph.isUnit_interior_det
#print axioms ConnectionLaplacian.ConnGraph.signedSchur_kernel_dim
#print axioms ConnectionLaplacian.ConnGraph.laplacian_mobius_posSemidef
#print axioms ConnectionLaplacian.ConnGraph.connectionSchur_kernel_dim
