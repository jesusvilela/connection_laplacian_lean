/-
ConnectionLaplacian/SchurKernel.lean

**Boundary reduction (Schur complement) preserves the kernel dimension.**

Split the vertices into a boundary `p` and its complement, the interior.
Eliminating the interior of a Laplacian `M` leaves the Schur complement

    M / interior = M_pp − M_pi · (M_ii)⁻¹ · M_ip,

a matrix indexed by the boundary alone. This file proves:

* `finrank_ker_fromBlocks_eq_schur` — over any field, if the eliminated
  block is invertible then the Schur complement has the same kernel
  dimension as the full matrix;
* `isUnit_interior_det` — for the signed Laplacian the interior block is
  invertible as soon as every vertex is joined to some boundary vertex;
* `signedSchur_kernel_dim` — hence the reduced signed Laplacian still has
  kernel dimension equal to the number of balanced components of `G`;
* `connectionSchur_kernel_dim` — the same for the full two-fibre connection
  Laplacian, with value `numComponents + numBalancedComponents`.

The ingredients are classical (Schur complements, Kron reduction, Zaslavsky
balance). No novelty is claimed for the statements.

NOT proved here: that the reduced matrix is itself the Laplacian of a
`ConnGraph` (in general it is a weighted signed matrix), nor the expansion
of the Schur complement as a signed sum over interior walks.
-/

import ConnectionLaplacian.L8_Recognition
import ConnectionLaplacian.L13_PSD
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace ConnectionLaplacian

open Matrix BigOperators FiniteDimensional

/-! ### Linear algebra -/

section LinearAlgebra

variable {K m n : Type*} [Field K] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- Eliminating an invertible block does not change the kernel dimension. -/
theorem finrank_ker_fromBlocks_eq_schur
    (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K) (D : Matrix n n K)
    (hD : IsUnit D.det) :
    finrank K (LinearMap.ker (toLin' (fromBlocks A B C D))) =
      finrank K (LinearMap.ker (toLin' (A - B * D⁻¹ * C))) := by
  have hDD : D⁻¹ * D = 1 := nonsing_inv_mul D hD
  have hDD' : D * D⁻¹ = 1 := mul_nonsing_inv D hD
  -- On the kernel the interior part is determined by the boundary part.
  have solve : ∀ x : m ⊕ n → K, fromBlocks A B C D *ᵥ x = 0 →
      x ∘ Sum.inr = -(D⁻¹ *ᵥ (C *ᵥ (x ∘ Sum.inl))) := by
    intro x hx
    have h2 : C *ᵥ (x ∘ Sum.inl) + D *ᵥ (x ∘ Sum.inr) = 0 := by
      have := congrArg (· ∘ Sum.inr) hx
      simpa [fromBlocks_mulVec] using this
    have h3 : D⁻¹ *ᵥ (D *ᵥ (x ∘ Sum.inr)) = x ∘ Sum.inr := by
      rw [mulVec_mulVec, hDD, one_mulVec]
    rw [← h3, eq_neg_of_add_eq_zero_right h2, mulVec_neg]
  refine LinearEquiv.finrank_eq
    { toFun := fun x => ⟨x.1 ∘ Sum.inl, ?_⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      invFun := fun y => ⟨Sum.elim y.1 (-(D⁻¹ *ᵥ (C *ᵥ y.1))), ?_⟩
      left_inv := ?_
      right_inv := fun y => rfl }
  · have hx : fromBlocks A B C D *ᵥ x.1 = 0 := by
      have h := x.2
      rwa [LinearMap.mem_ker, toLin'_apply] at h
    have h1 : A *ᵥ (x.1 ∘ Sum.inl) + B *ᵥ (x.1 ∘ Sum.inr) = 0 := by
      have := congrArg (· ∘ Sum.inl) hx
      simpa [fromBlocks_mulVec] using this
    rw [LinearMap.mem_ker, toLin'_apply, sub_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, ← h1, solve x.1 hx, mulVec_neg, sub_eq_add_neg]
  · have hy : (A - B * D⁻¹ * C) *ᵥ y.1 = 0 := by
      have h := y.2
      rwa [LinearMap.mem_ker, toLin'_apply] at h
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at hy
    rw [LinearMap.mem_ker, toLin'_apply, fromBlocks_mulVec]
    have e1 : (Sum.elim y.1 (-(D⁻¹ *ᵥ (C *ᵥ y.1)))) ∘ Sum.inl = y.1 := rfl
    have e2 : (Sum.elim y.1 (-(D⁻¹ *ᵥ (C *ᵥ y.1)))) ∘ Sum.inr =
        -(D⁻¹ *ᵥ (C *ᵥ y.1)) := rfl
    rw [e1, e2, mulVec_neg, mulVec_neg, ← sub_eq_add_neg, hy,
      mulVec_mulVec _ D, hDD', one_mulVec, add_neg_cancel]
    ext (i | i) <;> rfl
  · intro x
    have hx : fromBlocks A B C D *ᵥ x.1 = 0 := by
      have h := x.2
      rwa [LinearMap.mem_ker, toLin'_apply] at h
    apply Subtype.ext
    funext i
    rcases i with i | i
    · rfl
    · exact (congrFun (solve x.1 hx) i).symm

/-- Kernel dimension is unchanged by relabelling the index type. -/
theorem finrank_ker_submatrix_equiv (M : Matrix m m K) (e : n ≃ m) :
    finrank K (LinearMap.ker (toLin' (M.submatrix e e))) =
      finrank K (LinearMap.ker (toLin' M)) := by
  have key : ∀ x : n → K, M.submatrix e e *ᵥ x = (M *ᵥ (x ∘ e.symm)) ∘ e := by
    intro x
    exact submatrix_mulVec_equiv M x e e
  refine LinearEquiv.finrank_eq
    (LinearEquiv.ofSubmodules (LinearEquiv.funCongrLeft K K e.symm) _ _ ?_)
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_ker, toLin'_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [key] at hx
    funext v
    simpa using congrFun hx (e.symm v)
  · intro hy
    refine ⟨y ∘ e, ?_, ?_⟩
    · rw [key]
      have : (y ∘ e) ∘ e.symm = y := by funext v; simp
      rw [this, hy]; rfl
    · funext v; simp [LinearEquiv.funCongrLeft, LinearMap.funLeft]

end LinearAlgebra

/-! ### Boundary reduction of a real positive-semidefinite matrix -/

section Boundary

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
  (p : V → Prop) [DecidablePred p]

/-- The Schur complement obtained by eliminating every index outside `p`. -/
noncomputable def boundarySchur : Matrix {v // p v} {v // p v} ℝ :=
  M.toBlock p p -
    M.toBlock p (fun v => ¬ p v) *
      (M.toBlock (fun v => ¬ p v) (fun v => ¬ p v))⁻¹ *
        M.toBlock (fun v => ¬ p v) p

variable {M p}

/-- If a kernel vector of a PSD matrix is determined by its values on `p`,
the block eliminated by `boundarySchur` is invertible. -/
theorem isUnit_det_interior_of_determined (hM : M.PosSemidef)
    (hdet : ∀ x : V → ℝ, M *ᵥ x = 0 → (∀ v, p v → x v = 0) → x = 0) :
    IsUnit (M.toBlock (fun v => ¬ p v) (fun v => ¬ p v)).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  rw [mulVecLin_apply] at hw
  -- Extend `w` by zero to the boundary.
  let x : V → ℝ := fun v => if h : ¬ p v then w ⟨v, h⟩ else 0
  have hxp : ∀ v, p v → x v = 0 := fun v hv => by simp [x, hv]
  have hxi : ∀ v : {v // ¬ p v}, x v = w v := fun v => by simp [x, v.2]
  have hMx : ∀ v : {v // ¬ p v}, (M *ᵥ x) v = 0 := by
    intro v
    have h := congrFun hw v
    simp only [mulVec, dotProduct, toBlock_apply, Pi.zero_apply] at h ⊢
    rw [← h, ← Fintype.sum_subtype_add_sum_subtype (fun v => p v)]
    rw [Finset.sum_eq_zero (fun (u : {v // p v}) _ => by rw [hxp u u.2, mul_zero]),
      zero_add]
    exact Finset.sum_congr rfl fun u _ => by rw [hxi u]
  have henergy : star x ⬝ᵥ (M *ᵥ x) = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : p v
    · simp [hxp v hv]
    · rw [hMx ⟨v, hv⟩, mul_zero]
  have hker : M *ᵥ x = 0 := (hM.dotProduct_mulVec_zero_iff x).mp henergy
  have hx0 := hdet x hker hxp
  funext v
  rw [← hxi v, hx0]; rfl

/-- Boundary reduction preserves the kernel dimension. -/
theorem finrank_ker_boundarySchur (hM : M.PosSemidef)
    (hdet : ∀ x : V → ℝ, M *ᵥ x = 0 → (∀ v, p v → x v = 0) → x = 0) :
    finrank ℝ (LinearMap.ker (toLin' (boundarySchur M p))) =
      finrank ℝ (LinearMap.ker (toLin' M)) := by
  have hblocks : M.submatrix (Equiv.sumCompl p) (Equiv.sumCompl p) =
      fromBlocks (M.toBlock p p) (M.toBlock p fun v => ¬ p v)
        (M.toBlock (fun v => ¬ p v) p)
        (M.toBlock (fun v => ¬ p v) fun v => ¬ p v) := by
    ext (i | i) (j | j) <;> rfl
  rw [← finrank_ker_submatrix_equiv M (Equiv.sumCompl p), hblocks,
    finrank_ker_fromBlocks_eq_schur _ _ _ _
      (isUnit_det_interior_of_determined hM hdet)]
  rfl

end Boundary

/-! ### The signed Laplacian -/

namespace ConnGraph

variable (G : ConnGraph)

/-- Every vertex is joined by a walk to some boundary vertex; equivalently,
the boundary meets every connected component. -/
def BoundaryMeets (p : G.V → Prop) : Prop :=
  ∀ v, ∃ b, p b ∧ G.graph.Reachable v b

/-- Along an edge, a kernel vector of the signed Laplacian only changes sign,
so its zero set is closed under adjacency. -/
private lemma signed_ker_zero_of_adj {x : G.V → ℝ}
    (hx : G.signedLaplacianMobius *ᵥ x = 0) {u v : G.V}
    (h : G.graph.Adj u v) (hv : x v = 0) : x u = 0 := by
  have hq := G.signedLaplacianMobius_quadForm_eq x
  rw [hx, dotProduct_zero] at hq
  have hsum : ∑ i : G.V, ∑ j : G.V,
      (if G.graph.Adj i j then (x i + G.signedWeight i j * x j) ^ 2 else 0) = 0 := by
    have h2 := (mul_eq_zero.mp hq.symm).resolve_left (by norm_num)
    convert h2
  have hnn : ∀ i j : G.V, 0 ≤
      (if G.graph.Adj i j then (x i + G.signedWeight i j * x j) ^ 2 else 0) := by
    intro i j; split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)).mp hsum u (Finset.mem_univ u)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => hnn u j)).mp h1 v (Finset.mem_univ v)
  rw [if_pos h, hv, mul_zero, add_zero] at h2
  exact pow_eq_zero_iff two_ne_zero |>.mp h2

/-- A kernel vector of the signed Laplacian vanishing on a boundary that meets
every component vanishes identically. -/
theorem signed_ker_determined {p : G.V → Prop} (hp : G.BoundaryMeets p)
    (x : G.V → ℝ) (hx : G.signedLaplacianMobius *ᵥ x = 0)
    (hb : ∀ v, p v → x v = 0) : x = 0 := by
  funext v
  obtain ⟨b, hpb, ⟨w⟩⟩ := hp v
  have : ∀ {a c : G.V}, G.graph.Walk a c → x c = 0 → x a = 0 := by
    intro a c w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hc => G.signed_ker_zero_of_adj hx h (ih hc)
  exact this w (hb b hpb)

variable (p : G.V → Prop) [DecidablePred p]

/-- The interior block of the signed Laplacian is invertible whenever the
boundary meets every component. No balance hypothesis is needed. -/
theorem isUnit_interior_det (hp : G.BoundaryMeets p) :
    IsUnit (G.signedLaplacianMobius.toBlock
      (fun v => ¬ p v) (fun v => ¬ p v)).det :=
  isUnit_det_interior_of_determined G.signedLaplacianMobius_posSemidef
    (G.signed_ker_determined hp)

/-- **Main theorem.** After eliminating the interior, the signed Laplacian
still counts the balanced components of the original graph. -/
theorem signedSchur_kernel_dim (hp : G.BoundaryMeets p) :
    finrank ℝ (LinearMap.ker
      (toLin' (boundarySchur G.signedLaplacianMobius p))) =
      G.numBalancedComponents := by
  rw [finrank_ker_boundarySchur G.signedLaplacianMobius_posSemidef
    (G.signed_ker_determined hp), G.signedLaplacian_kernel_dim_general]

/-! ### The full two-fibre connection Laplacian -/

/-- Fibrewise sum `x ↦ x(·,0) + x(·,1)`, as a matrix. -/
private noncomputable def fibreSum : Matrix G.V (G.V × Fin 2) ℝ :=
  fun v a => if v = a.1 then 1 else 0

/-- Fibrewise difference `x ↦ x(·,0) − x(·,1)`, as a matrix. -/
private noncomputable def fibreDiff : Matrix G.V (G.V × Fin 2) ℝ :=
  fun v a => if v = a.1 then (if a.2 = 0 then 1 else -1) else 0

private lemma two_mul_laplacian_entry (u v : G.V) (i j : Fin 2) :
    2 * G.laplacian true (u, i) (v, j) =
      G.scalarLaplacian u v +
        (if i = 0 then 1 else -1) * G.signedLaplacianMobius u v *
          (if j = 0 then 1 else -1) := by
  show 2 * (G.laplacianBlock true u v) i j = _
  by_cases huv : u = v
  · subst huv
    have hna : ¬ G.graph.Adj u u := SimpleGraph.irrefl _
    have hb : G.laplacianBlock true u u = (G.degree u : ℝ) • I₂ := by
      unfold laplacianBlock degreeBlockMatrix adjacencyMatrix
      rw [Matrix.sub_apply, if_pos rfl, dif_neg hna, sub_zero]
    have h0 : G.scalarLaplacian u u = (G.degree u : ℝ) := by
      unfold scalarLaplacian SimpleGraph.lapMatrix SimpleGraph.degMatrix
      rw [Matrix.sub_apply, diagonal_apply_eq, SimpleGraph.adjMatrix_apply,
        if_neg hna, sub_zero]
      rfl
    have h1 : G.signedLaplacianMobius u u = (G.degree u : ℝ) := by
      unfold signedLaplacianMobius; rw [if_pos rfl]; rfl
    rw [hb, h0, h1, Matrix.smul_apply, smul_eq_mul]
    generalize (G.degree u : ℝ) = d
    fin_cases i <;> fin_cases j <;> norm_num [I₂] <;> ring
  · have h0 : G.scalarLaplacian u v = if G.graph.Adj u v then -1 else 0 := by
      unfold scalarLaplacian SimpleGraph.lapMatrix SimpleGraph.degMatrix
      rw [Matrix.sub_apply, diagonal_apply_ne _ huv, SimpleGraph.adjMatrix_apply]
      split_ifs <;> norm_num
    by_cases hadj : G.graph.Adj u v
    · have hb : G.laplacianBlock true u v =
          -G.edgeMatrix true ⟨s(u, v), (SimpleGraph.mem_edgeSet G.graph).mpr hadj⟩ := by
        unfold laplacianBlock degreeBlockMatrix adjacencyMatrix
        rw [Matrix.sub_apply, if_neg huv, dif_pos hadj, zero_sub]
      have h1 : G.signedLaplacianMobius u v =
          if G.wrap ⟨s(u, v), (SimpleGraph.mem_edgeSet G.graph).mpr hadj⟩
            then 1 else -1 := by
        unfold signedLaplacianMobius; rw [if_neg huv, dif_pos hadj]
      rw [hb, h0, h1, if_pos hadj, Matrix.neg_apply]
      unfold edgeMatrix
      by_cases hw : G.wrap ⟨s(u, v), (SimpleGraph.mem_edgeSet G.graph).mpr hadj⟩
      · rw [if_pos ⟨rfl, hw⟩, if_pos hw]
        fin_cases i <;> fin_cases j <;> norm_num [σx]
      · rw [if_neg (fun h => hw h.2), if_neg hw]
        fin_cases i <;> fin_cases j <;> norm_num [I₂]
    · have hb : G.laplacianBlock true u v = 0 := by
        unfold laplacianBlock degreeBlockMatrix adjacencyMatrix
        rw [Matrix.sub_apply, if_neg huv, dif_neg hadj, sub_zero]
      have h1 : G.signedLaplacianMobius u v = 0 := by
        unfold signedLaplacianMobius; rw [if_neg huv, dif_neg hadj]
      rw [hb, h0, h1, if_neg hadj, Matrix.zero_apply]
      ring

private lemma fibreSum_sandwich (M : Matrix G.V G.V ℝ) (a b : G.V × Fin 2) :
    (G.fibreSumᵀ * M * G.fibreSum) a b = M a.1 b.1 := by
  simp [fibreSum, mul_apply, transpose_apply]

private lemma fibreDiff_sandwich (M : Matrix G.V G.V ℝ) (a b : G.V × Fin 2) :
    (G.fibreDiffᵀ * M * G.fibreDiff) a b =
      (if a.2 = 0 then 1 else -1) * M a.1 b.1 * (if b.2 = 0 then 1 else -1) := by
  simp only [fibreDiff, mul_apply, transpose_apply]
  rw [Finset.sum_eq_single b.1 (fun c _ hc => by rw [if_neg hc, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  rw [Finset.sum_eq_single a.1 (fun c _ hc => by rw [if_neg hc, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]

private lemma two_smul_laplacian :
    (2 : ℝ) • G.laplacian true =
      G.fibreSumᵀ * G.scalarLaplacian * G.fibreSum +
        G.fibreDiffᵀ * G.signedLaplacianMobius * G.fibreDiff := by
  ext ⟨u, i⟩ ⟨v, j⟩
  rw [smul_apply, smul_eq_mul, add_apply, fibreSum_sandwich, fibreDiff_sandwich,
    two_mul_laplacian_entry]

private lemma two_smul_laplacian_posSemidef :
    ((2 : ℝ) • G.laplacian true).PosSemidef := by
  rw [G.two_smul_laplacian]
  have h1 := (SimpleGraph.posSemidef_lapMatrix (R := ℝ) G.graph).conjTranspose_mul_mul_same
    G.fibreSum
  have h2 := G.signedLaplacianMobius_posSemidef.conjTranspose_mul_mul_same G.fibreDiff
  rw [conjTranspose_eq_transpose_of_trivial] at h1 h2
  exact h1.add h2

/-- The two-fibre connection Laplacian is positive semidefinite. -/
theorem laplacian_mobius_posSemidef : (G.laplacian true).PosSemidef := by
  have h := G.two_smul_laplacian_posSemidef
  refine ⟨?_, fun x => ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact G.laplacian_symmetric true
  · have hx := h.2 x
    rw [smul_mulVec_assoc, dotProduct_smul, smul_eq_mul] at hx
    linarith

private lemma scalar_ker_determined {p : G.V → Prop} (hp : G.BoundaryMeets p)
    (x : G.V → ℝ) (hx : G.scalarLaplacian *ᵥ x = 0)
    (hb : ∀ v, p v → x v = 0) : x = 0 := by
  funext v
  obtain ⟨b, hpb, hr⟩ := hp v
  have h := (SimpleGraph.lapMatrix_toLin'_apply_eq_zero_iff_forall_reachable
    G.graph x).mp (by rw [toLin'_apply]; exact hx) v b hr
  rw [h, hb b hpb]; rfl

private lemma sum_fibres (f : G.V × Fin 2 → ℝ) (u : G.V) :
    (G.laplacian true *ᵥ f) (u, 0) + (G.laplacian true *ᵥ f) (u, 1) =
      (G.scalarLaplacian *ᵥ fun v => f (v, 0) + f (v, 1)) u := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have a := G.two_mul_laplacian_entry u v 0 0
  have b := G.two_mul_laplacian_entry u v 0 1
  have c := G.two_mul_laplacian_entry u v 1 0
  have d := G.two_mul_laplacian_entry u v 1 1
  simp only [if_true, one_ne_zero, if_false, one_mul, mul_one] at a b c d
  linear_combination (f (v, 0) / 2) * (a + c) + (f (v, 1) / 2) * (b + d)

private lemma sub_fibres (f : G.V × Fin 2 → ℝ) (u : G.V) :
    (G.laplacian true *ᵥ f) (u, 0) - (G.laplacian true *ᵥ f) (u, 1) =
      (G.signedLaplacianMobius *ᵥ fun v => f (v, 0) - f (v, 1)) u := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have a := G.two_mul_laplacian_entry u v 0 0
  have b := G.two_mul_laplacian_entry u v 0 1
  have c := G.two_mul_laplacian_entry u v 1 0
  have d := G.two_mul_laplacian_entry u v 1 1
  simp only [if_true, one_ne_zero, if_false, one_mul, mul_one] at a b c d
  linear_combination (f (v, 0) / 2) * (a - c) + (f (v, 1) / 2) * (b - d)

/-- A kernel vector of the connection Laplacian vanishing on both fibres over a
boundary that meets every component vanishes identically. -/
theorem laplacian_ker_determined {p : G.V → Prop} (hp : G.BoundaryMeets p)
    (x : G.V × Fin 2 → ℝ) (hx : G.laplacian true *ᵥ x = 0)
    (hb : ∀ a : G.V × Fin 2, p a.1 → x a = 0) : x = 0 := by
  have hs := G.scalar_ker_determined hp (fun v => x (v, 0) + x (v, 1))
    (by funext u; rw [← G.sum_fibres x u, hx]; simp)
    (fun v hv => by simp [hb (v, 0) hv, hb (v, 1) hv])
  have hd := G.signed_ker_determined hp (fun v => x (v, 0) - x (v, 1))
    (by funext u; rw [← G.sub_fibres x u, hx]; simp)
    (fun v hv => by simp [hb (v, 0) hv, hb (v, 1) hv])
  funext ⟨v, i⟩
  have h1 : x (v, 0) + x (v, 1) = 0 := congrFun hs v
  have h2 : x (v, 0) - x (v, 1) = 0 := congrFun hd v
  fin_cases i
  · show x (v, 0) = 0; linarith
  · show x (v, 1) = 0; linarith

/-- **Main theorem, full connection Laplacian.** Eliminating both fibres over
the interior preserves the kernel dimension `#components + #balanced`. -/
theorem connectionSchur_kernel_dim (hp : G.BoundaryMeets p) :
    finrank ℝ (LinearMap.ker
      (toLin' (boundarySchur (G.laplacian true) fun a => p a.1))) =
      G.numComponents + G.numBalancedComponents := by
  rw [finrank_ker_boundarySchur G.laplacian_mobius_posSemidef
    (G.laplacian_ker_determined hp)]
  simpa using G.connectionLaplacian_kernel_dim_general true

end ConnGraph

end ConnectionLaplacian
