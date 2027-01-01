import ConnectionLaplacian.Experimental.OctonionBalance
import ConnectionLaplacian.Experimental.StabilizerBalance
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Which dimensions can a space of octonionic sections have?

* `finrank_octSections_ne_seven`: never 7, on any connected graph with nonzero
  octonionic transports. Left multiplications are orientation-preserving
  similarities, and a group of those cannot fix exactly a hyperplane.
-/

namespace ConnectionLaplacian
namespace HypercomplexBalance

open Quaternion FiniteDimensional StabilizerBalance

/-! ### Left multiplication as an invertible map -/

lemma octConj_octConj (q : Oct) : octConj (octConj q) = q := by simp [octConj]

lemma octNormSq_octConj (q : Oct) : octNormSq (octConj q) = octNormSq q := by
  simp [octConj, octNormSq]

/-- Left multiplication by a nonzero octonion. -/
noncomputable def octLeft (q : Oct) (hq : q ≠ 0) : Oct ≃ₗ[ℝ] Oct where
  toFun := octMul q
  map_add' := octMul_add q
  map_smul' c x := octMul_smul c q x
  invFun := octMul (octInv q)
  left_inv x := by
    rw [octInv, smul_octMul, octConj_mul_cancel, smul_smul,
      inv_mul_cancel₀ (octNormSq_ne_zero hq), one_smul]
  right_inv x := by
    have h := octConj_mul_cancel (octConj q) x
    rw [octConj_octConj, octNormSq_octConj] at h
    show octMul q (octMul (octInv q) x) = x
    rw [octInv, smul_octMul, octMul_smul, h, smul_smul,
      inv_mul_cancel₀ (octNormSq_ne_zero hq), one_smul]

variable {V E : Type*} {src dst : E → V} {q : E → Oct}

lemma octSections_eq (hq : ∀ e, q e ≠ 0) :
    octSections src dst q = sections src dst fun e => octLeft (q e) (hq e) := rfl

lemma finrank_oct : finrank ℝ Oct = 8 := by
  rw [finrank_prod, Quaternion.finrank_eq_four]

/-! ### Seven is impossible -/

section Hyperplane

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

lemma det_id_add_smulRight (f : W →ₗ[ℝ] ℝ) (w : W) :
    LinearMap.det (LinearMap.id + f.smulRight w) = 1 + f w := by
  classical
  let b := finBasis ℝ W
  rw [← LinearMap.det_toMatrix b]
  have h : LinearMap.toMatrix b b (LinearMap.id + f.smulRight w) =
      1 + Matrix.col Unit (b.repr w) * Matrix.row Unit (fun i => f (b i)) := by
    rw [map_add, LinearMap.toMatrix_id]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.mul_apply, mul_comm]
  rw [h, Matrix.det_one_add_col_mul_row]
  congr 1
  conv_rhs => rw [← b.sum_repr w, map_sum]
  simp [Matrix.dotProduct, mul_comm]

/-- An orientation-preserving similarity that fixes a hyperplane is the identity.
`N` is a definite form, used only through the three listed properties. -/
lemma eq_one_of_fixes_hyperplane (N : W → ℝ) (hN0 : ∀ x, N x = 0 → x = 0)
    (hNs : ∀ (c : ℝ) x, N (c • x) = c ^ 2 * N x)
    (hNp : ∀ x w, N (x + w + w) - 2 * N (x + w) + N x = 2 * N w)
    (g : W ≃ₗ[ℝ] W) {c : ℝ} (hc : ∀ x, N (g x) = c * N x)
    (hdet : 0 < LinearMap.det (g : W →ₗ[ℝ] W)) (U : Submodule ℝ W)
    (hU : ∀ u ∈ U, g u = u) (hU0 : 0 < finrank ℝ U)
    (hdim : finrank ℝ U + 1 = finrank ℝ W) : g = 1 := by
  have hlt : U < ⊤ := lt_top_iff_ne_top.mpr fun h => by
    rw [h, finrank_top] at hdim; omega
  obtain ⟨f, hf, hUf⟩ := Submodule.exists_le_ker_of_lt_top U hlt
  have hker : U = LinearMap.ker f := by
    refine eq_of_le_of_finrank_le hUf ?_
    have h1 : LinearMap.ker f < ⊤ :=
      lt_top_iff_ne_top.mpr fun h => hf (LinearMap.ker_eq_top.mp h)
    have h2 := Submodule.finrank_lt h1
    omega
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra h; push_neg at h; exact hf (LinearMap.ext h)
  obtain ⟨x, hx⟩ : ∃ x, f x = 1 :=
    ⟨(f y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩
  obtain ⟨w, hw⟩ : ∃ w, g x = x + w := ⟨g x - x, by abel⟩
  have hg : ∀ z, g z = z + f z • w := by
    intro z
    have h1 : g (z - f z • x) = z - f z • x := hU _ (by
      rw [hker, LinearMap.mem_ker, map_sub, map_smul, hx, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, hw, smul_add] at h1
    have h2 := eq_add_of_sub_eq h1
    rw [h2]; abel
  have hdet' : LinearMap.det (g : W →ₗ[ℝ] W) = 1 + f w := by
    rw [← det_id_add_smulRight]; congr 1; ext z; exact hg z
  rw [hdet'] at hdet
  have hc1 : c = 1 := by
    haveI := finrank_pos_iff.mp hU0
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    have h1 := hc u
    rw [hU u u.2] at h1
    have h2 : N u ≠ 0 := fun h => hu (Subtype.ext (hN0 _ h))
    exact mul_right_cancel₀ h2 (by rw [one_mul]; exact h1.symm)
  have hw0 : w = 0 := by
    by_contra hne
    have hNw : N w ≠ 0 := fun h => hne (hN0 w h)
    have h1 := hc w
    have h2 : g w = (1 + f w) • w := by rw [hg, add_smul, one_smul]
    rw [h2, hNs, hc1] at h1
    have h3 : (1 + f w) ^ 2 = 1 := mul_right_cancel₀ hNw h1
    have h4 : f w = 0 := by nlinarith
    have h5 : g w = w := by rw [h2, h4, add_zero, one_smul]
    have h6 := hc x
    have h7 := hc (x + w)
    rw [hw, hc1, one_mul] at h6
    rw [map_add, hw, h5, hc1, one_mul] at h7
    have h8 := hNp x w
    exact hNw (by linarith)
  exact LinearEquiv.ext fun z => by rw [hg, hw0, smul_zero, add_zero]; rfl

/-- Orientation-preserving similarities of a definite form `N`. -/
def similarityGroup (N : W → ℝ) : Subgroup (W ≃ₗ[ℝ] W) where
  carrier := {g | (∃ c : ℝ, c ≠ 0 ∧ ∀ x, N (g x) = c * N x) ∧
    0 < LinearMap.det (g : W →ₗ[ℝ] W)}
  one_mem' := ⟨⟨1, one_ne_zero, fun x => (one_mul _).symm⟩, by
    show 0 < LinearMap.det (LinearMap.id : W →ₗ[ℝ] W)
    rw [LinearMap.det_id]; exact one_pos⟩
  mul_mem' := by
    rintro g h ⟨⟨c, hc, hg⟩, dg⟩ ⟨⟨d, hd, hh⟩, dh⟩
    refine ⟨⟨c * d, mul_ne_zero hc hd, fun x => ?_⟩, ?_⟩
    · show N (g (h x)) = _
      rw [hg, hh, mul_assoc]
    · show 0 < LinearMap.det ((g : W →ₗ[ℝ] W) ∘ₗ (h : W →ₗ[ℝ] W))
      rw [LinearMap.det_comp]; exact mul_pos dg dh
  inv_mem' := by
    rintro g ⟨⟨c, hc, hg⟩, dg⟩
    refine ⟨⟨c⁻¹, inv_ne_zero hc, fun x => ?_⟩, ?_⟩
    · have h := hg (g.symm x)
      rw [LinearEquiv.apply_symm_apply] at h
      show N (g.symm x) = _
      rw [h, inv_mul_cancel_left₀ hc]
    · have h : LinearMap.det (g.symm : W →ₗ[ℝ] W) * LinearMap.det (g : W →ₗ[ℝ] W) = 1 :=
        LinearEquiv.det_symm_mul_det g
      exact pos_of_mul_pos_left (h ▸ one_pos) dg.le

/-- **Codimension one never occurs** for orientation-preserving similarities. -/
theorem finrank_sections_ne_pred [Nonempty V] (N : W → ℝ) (hN0 : ∀ x, N x = 0 → x = 0)
    (hNs : ∀ (c : ℝ) x, N (c • x) = c ^ 2 * N x)
    (hNp : ∀ x w, N (x + w + w) - 2 * N (x + w) + N x = 2 * N w)
    {T : E → W ≃ₗ[ℝ] W} (hT : ∀ e, T e ∈ similarityGroup N)
    (hc : Connected src dst) (h2 : 2 ≤ finrank ℝ W) :
    finrank ℝ (sections src dst T) + 1 ≠ finrank ℝ W := by
  obtain ⟨G, hG, ⟨φ⟩⟩ := exists_monodromy (similarityGroup N) hT hc
  rw [φ.finrank_eq]
  intro hdim
  have htop : fixed G = ⊤ := by
    rw [eq_top_iff]
    intro w _ g hg
    obtain ⟨⟨c, _, hgc⟩, hdet⟩ := hG hg
    rw [eq_one_of_fixes_hyperplane N hN0 hNs hNp g hgc hdet (fixed G)
      (fun u hu => hu g hg) (by omega) hdim]
    rfl
  rw [htop, finrank_top] at hdim
  omega

end Hyperplane

lemma octNormSq_mul (x y : Oct) : octNormSq (octMul x y) = octNormSq x * octNormSq y := by
  simp only [octNormSq, octMul, normSq_def', Quaternion.sub_re, Quaternion.sub_imI,
    Quaternion.sub_imJ, Quaternion.sub_imK, Quaternion.add_re, Quaternion.add_imI,
    Quaternion.add_imJ, Quaternion.add_imK, Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re, Quaternion.star_imI,
    Quaternion.star_imJ, Quaternion.star_imK]
  ring

/-- A real number as an octonion. -/
noncomputable def octReal (r : ℝ) : Oct := (⟨r, 0, 0, 0⟩, 0)

lemma octReal_mul (r : ℝ) (x : Oct) : octMul (octReal r) x = r • x := by
  ext <;> simp [octMul, octReal, mul_comm]

lemma add_octMul (x y z : Oct) : octMul (x + y) z = octMul x z + octMul y z := by
  refine Prod.ext ?_ ?_
  · show (x.1 + y.1) * z.1 - star z.2 * (x.2 + y.2) =
      (x.1 * z.1 - star z.2 * x.2) + (y.1 * z.1 - star z.2 * y.2)
    noncomm_ring
  · show z.2 * (x.1 + y.1) + (x.2 + y.2) * star z.1 =
      (z.2 * x.1 + x.2 * star z.1) + (z.2 * y.1 + y.2 * star z.1)
    noncomm_ring

/-- `q (q x) = 2 Re(q) q x - |q|² x`. -/
lemma octMul_self_mul (q x : Oct) :
    octMul q (octMul q x) = (2 * q.1.re) • octMul q x - octNormSq q • x := by
  have h1 : octConj q + q = octReal (2 * q.1.re) := by
    ext <;> simp [octConj, octReal, two_mul]
  have h2 := octReal_mul (2 * q.1.re) (octMul q x)
  rw [← h1, add_octMul, octConj_mul_cancel] at h2
  rw [← h2, add_sub_cancel_left]

/-- Left multiplication by `q + r`, applied twice, is a multiple of left
multiplication by `q` when `r² = |q|²`: up to scale every `q` is a square. -/
lemma octMul_shift_sq (q x : Oct) (r : ℝ) (hr : r ^ 2 = octNormSq q) :
    octMul (q + octReal r) (octMul (q + octReal r) x) =
      (2 * (q.1.re + r)) • octMul q x := by
  rw [add_octMul, add_octMul q, octReal_mul, octReal_mul, octMul_add, octMul_smul,
    octMul_self_mul, ← hr]
  generalize octMul q x = y
  ext <;> simp <;> ring

private lemma pos_of_sq_eq {a d p : ℝ} (h : p * p = a ^ 8 * d) (ha : a ≠ 0) (hd : d ≠ 0) :
    0 < d := by
  have h2 : 0 < a ^ 8 := by positivity
  have h3 : 0 ≤ a ^ 8 * d := h ▸ mul_self_nonneg p
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h3 h2) hd.symm

/-- Left multiplication by any nonzero octonion preserves orientation. -/
lemma octLeft_det_pos (q : Oct) (hq : q ≠ 0) :
    0 < LinearMap.det (octLeft q hq : Oct →ₗ[ℝ] Oct) := by
  have hne : LinearMap.det (octLeft q hq : Oct →ₗ[ℝ] Oct) ≠ 0 :=
    (LinearEquiv.isUnit_det' (octLeft q hq)).ne_zero
  have hnn : 0 ≤ octNormSq q := add_nonneg normSq_nonneg normSq_nonneg
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ^ 2 = octNormSq q := ⟨_, Real.sq_sqrt hnn⟩
  by_cases h0 : q.1.re + r = 0
  · -- then `q` is real
    have hq1 : ∀ x, octMul q x = q.1.re • x := by
      have hr2 : r = -q.1.re := by linarith
      rw [hr2] at hr
      simp only [octNormSq, normSq_def'] at hr
      have sq0 : ∀ t : ℝ, t ^ 2 ≤ 0 → t = 0 := fun t ht =>
        pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ht (sq_nonneg t))
      obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := q
      simp only at hr
      have hb : b = 0 := sq0 b (by nlinarith [sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f, sq_nonneg g, sq_nonneg h])
      have hc : c = 0 := sq0 c (by nlinarith [sq_nonneg b, sq_nonneg d, sq_nonneg e, sq_nonneg f, sq_nonneg g, sq_nonneg h])
      have hd : d = 0 := sq0 d (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg e, sq_nonneg f, sq_nonneg g, sq_nonneg h])
      have he : e = 0 := sq0 e (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg f, sq_nonneg g, sq_nonneg h])
      have hf : f = 0 := sq0 f (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg g, sq_nonneg h])
      have hg : g = 0 := sq0 g (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f, sq_nonneg h])
      have hh : h = 0 := sq0 h (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f, sq_nonneg g])
      subst hb hc hd he hf hg hh
      intro x
      ext <;> simp [octMul] <;> ring
    have hL : (octLeft q hq : Oct →ₗ[ℝ] Oct) = q.1.re • LinearMap.id :=
      LinearMap.ext hq1
    rw [hL, LinearMap.det_smul, LinearMap.det_id, finrank_oct, mul_one] at hne ⊢
    exact lt_of_le_of_ne (by positivity) hne.symm
  · let P : Oct →ₗ[ℝ] Oct :=
      { toFun := octMul (q + octReal r)
        map_add' := octMul_add _
        map_smul' := fun c x => octMul_smul c _ x }
    have hP : P ∘ₗ P = (2 * (q.1.re + r)) • (octLeft q hq : Oct →ₗ[ℝ] Oct) :=
      LinearMap.ext fun x => octMul_shift_sq q x r hr
    have h1 := congrArg LinearMap.det hP
    rw [LinearMap.det_comp, LinearMap.det_smul, finrank_oct] at h1
    exact pos_of_sq_eq h1 (mul_ne_zero two_ne_zero h0) hne

/-- **Seven is impossible**, for arbitrary nonzero octonionic labels on any
connected graph. -/
theorem finrank_octSections_ne_seven [Nonempty V]
    (hq : ∀ e, q e ≠ 0) (hc : Connected src dst) :
    finrank ℝ (octSections src dst q) ≠ 7 := by
  have h := finrank_sections_ne_pred (src := src) (dst := dst) octNormSq
    (fun x hx => by_contra fun hne => octNormSq_ne_zero hne hx)
    (fun c x => by simp [octNormSq, normSq_def']; ring)
    (fun x w => by simp [octNormSq, normSq_def']; ring)
    (T := fun e => octLeft (q e) (hq e))
    (fun e => ⟨⟨octNormSq (q e), octNormSq_ne_zero (hq e), octNormSq_mul (q e)⟩,
      octLeft_det_pos _ _⟩) hc (by rw [finrank_oct]; norm_num)
  rw [finrank_oct, ← octSections_eq hq] at h
  omega

end HypercomplexBalance
end ConnectionLaplacian
