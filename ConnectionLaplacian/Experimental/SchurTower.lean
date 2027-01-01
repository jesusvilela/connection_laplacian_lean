import ConnectionLaplacian.SchurKernel

/-!
# Boundary reduction as an operation: reconstruction, energy, frames, towers

`SchurKernel.lean` shows that eliminating the interior keeps the kernel
dimension. This module records what the reduced operator *is*, for an
arbitrary real matrix `M` whose interior block is invertible:

* `bulk` rebuilds the interior from boundary data, and
  `mulVec_extend_bulk` shows that the rebuilt vector solves the bulk equations;
* `boundarySchur_energy_eq` / `boundarySchur_energy_le`: for a PSD matrix the
  boundary energy is the least bulk energy among all extensions;
* `boundarySchur_congr_frame`: an arbitrary invertible change of frame that
  respects the boundary/interior split passes through the reduction;
* `boundarySchur_tower`: eliminating in two stages equals eliminating at once.

All four are classical facts about Schur complements (Crabtree--Haynsworth,
Dirichlet principle). No novelty is claimed.
-/

namespace ConnectionLaplacian
namespace SchurTower

open Matrix BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
  (M : Matrix V V ℝ) (p : V → Prop) [DecidablePred p]

/-- Glue boundary and interior data into one vector. -/
def glue (y : {v // p v} → ℝ) (w : {v // ¬ p v} → ℝ) : V → ℝ :=
  fun v => if h : p v then y ⟨v, h⟩ else w ⟨v, h⟩

variable {p}

@[simp] lemma glue_boundary (y : {v // p v} → ℝ) (w : {v // ¬ p v} → ℝ)
    (v : {v // p v}) : glue p y w v = y v := by simp [glue, v.2]

@[simp] lemma glue_interior (y : {v // p v} → ℝ) (w : {v // ¬ p v} → ℝ)
    (v : {v // ¬ p v}) : glue p y w v = w v := by simp [glue, v.2]

lemma glue_restrict (x : V → ℝ) :
    glue p (fun v => x v) (fun v => x v) = x := by
  funext v; by_cases h : p v <;> simp [glue, h]

lemma mulVec_glue (y : {v // p v} → ℝ) (w : {v // ¬ p v} → ℝ) (v : V) :
    (M *ᵥ glue p y w) v =
      (∑ u : {v // p v}, M v u * y u) + ∑ u : {v // ¬ p v}, M v u * w u := by
  rw [mulVec, dotProduct, ← Fintype.sum_subtype_add_sum_subtype (fun v => p v)]
  simp

variable (p)

/-- The interior block. -/
abbrev interior : Matrix {v // ¬ p v} {v // ¬ p v} ℝ :=
  M.toBlock (fun v => ¬ p v) (fun v => ¬ p v)

/-- Interior values determined by boundary values: `-(M_ii)⁻¹ M_ip y`. -/
noncomputable def bulk (y : {v // p v} → ℝ) : {v // ¬ p v} → ℝ :=
  -((interior M p)⁻¹ *ᵥ (M.toBlock (fun v => ¬ p v) p *ᵥ y))

/-- Boundary data together with its reconstructed interior. -/
noncomputable def extend (y : {v // p v} → ℝ) : V → ℝ := glue p y (bulk M p y)

variable {M p}

/-- The reconstructed vector satisfies every interior equation, and its
boundary residual is exactly the reduced operator applied to the data. -/
theorem mulVec_extend_bulk (hD : IsUnit (interior M p).det)
    (y : {v // p v} → ℝ) :
    M *ᵥ extend M p y = glue p (boundarySchur M p *ᵥ y) 0 := by
  have hi : M.toBlock (fun v => ¬ p v) p *ᵥ y + interior M p *ᵥ bulk M p y = 0 := by
    rw [bulk, mulVec_neg, mulVec_mulVec _ (interior M p), mul_nonsing_inv _ hD,
      one_mulVec, add_neg_cancel]
  have hb : M.toBlock p p *ᵥ y + M.toBlock p (fun v => ¬ p v) *ᵥ bulk M p y =
      boundarySchur M p *ᵥ y := by
    rw [boundarySchur, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, bulk,
      mulVec_neg, ← sub_eq_add_neg]
  funext v
  rw [extend, mulVec_glue]
  by_cases h : p v
  · have := congrFun hb ⟨v, h⟩
    rw [show glue p (boundarySchur M p *ᵥ y) 0 v = (boundarySchur M p *ᵥ y) ⟨v, h⟩ by
      simp [glue, h], ← this]
    rfl
  · have := congrFun hi ⟨v, h⟩
    rw [show glue p (boundarySchur M p *ᵥ y) 0 v = 0 by simp [glue, h]]
    exact this

/-- Interior equations have a unique solution: any vector solving them is the
reconstruction of its own boundary values. -/
theorem eq_extend_of_interior (hD : IsUnit (interior M p).det) {x : V → ℝ}
    (hx : ∀ v, ¬ p v → (M *ᵥ x) v = 0) :
    x = extend M p (fun v => x v) := by
  have h1 : M.toBlock (fun v => ¬ p v) p *ᵥ (fun v => x v) +
      interior M p *ᵥ (fun v => x v) = 0 := by
    funext v
    have := hx v v.2
    rw [← glue_restrict (p := p) x, mulVec_glue] at this
    simpa using this
  have h2 : (fun v : {v // ¬ p v} => x v) = bulk M p (fun v => x v) := by
    have h3 : (interior M p)⁻¹ *ᵥ (interior M p *ᵥ (fun v => x v)) =
        fun v : {v // ¬ p v} => x v := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hD, one_mulVec]
    rw [← h3, eq_neg_of_add_eq_zero_right h1, mulVec_neg, bulk]
  conv_lhs => rw [← glue_restrict (p := p) x]
  rw [extend, ← h2]

/-- **Characterisation.** The reduced operator sends `y` to `z` iff some
extension of `y` has interior residual zero and boundary residual `z`. -/
theorem boundarySchur_mulVec_eq_iff (hD : IsUnit (interior M p).det)
    (y z : {v // p v} → ℝ) :
    boundarySchur M p *ᵥ y = z ↔
      ∃ x : V → ℝ, (∀ v : {v // p v}, x v = y v) ∧ M *ᵥ x = glue p z 0 := by
  constructor
  · rintro rfl
    exact ⟨extend M p y, fun v => by simp [extend], mulVec_extend_bulk hD y⟩
  · rintro ⟨x, hxy, hx⟩
    have hx' : x = extend M p y := by
      have h := eq_extend_of_interior hD (x := x)
        (fun v hv => by rw [hx]; simp [glue, hv])
      rwa [show (fun v : {v // p v} => x v) = y from funext hxy] at h
    rw [hx', mulVec_extend_bulk hD] at hx
    funext v
    simpa using congrFun hx v

/-- The bulk energy of the reconstruction is the boundary energy. -/
theorem boundarySchur_energy_eq (hD : IsUnit (interior M p).det)
    (y : {v // p v} → ℝ) :
    extend M p y ⬝ᵥ (M *ᵥ extend M p y) = y ⬝ᵥ (boundarySchur M p *ᵥ y) := by
  rw [mulVec_extend_bulk hD, dotProduct,
    ← Fintype.sum_subtype_add_sum_subtype (fun v => p v)]
  simp [extend, dotProduct]

/-- **Dirichlet principle.** For a PSD matrix, the boundary energy is the
minimum of the bulk energy over all ways of filling in the interior. -/
theorem boundarySchur_energy_le (hM : M.PosSemidef)
    (hD : IsUnit (interior M p).det) (x : V → ℝ) :
    (fun v : {v // p v} => x v) ⬝ᵥ (boundarySchur M p *ᵥ fun v => x v) ≤
      x ⬝ᵥ (M *ᵥ x) := by
  set y : {v // p v} → ℝ := fun v => x v with hy
  set e := extend M p y with he
  set d := x - e with hd
  have hdp : ∀ v, p v → d v = 0 := by
    intro v hv
    have : e v = x v := by rw [he, extend]; simp [glue, hv, hy]
    simp [hd, this]
  have horth : d ⬝ᵥ (M *ᵥ e) = 0 := by
    rw [he, mulVec_extend_bulk hD, dotProduct]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : p v
    · rw [hdp v hv, zero_mul]
    · simp [glue, hv]
  have hsymm : e ⬝ᵥ (M *ᵥ d) = d ⬝ᵥ (M *ᵥ e) := by
    have hT : Mᵀ = M := by
      have := hM.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have hnn : 0 ≤ d ⬝ᵥ (M *ᵥ d) := by simpa using hM.2 d
  have hx : x = e + d := by simp [hd]
  rw [← boundarySchur_energy_eq hD y, ← he]
  conv_rhs => rw [hx]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, horth, hsymm, horth]
  linarith

/-! ### Moving frames -/

/-- A frame change that does not mix boundary and interior. -/
def RespectsSplit (p : V → Prop) (P : Matrix V V ℝ) : Prop :=
  ∀ u v, ¬ (p u ↔ p v) → P u v = 0

private lemma toBlock_mul_split (q r : V → Prop) (A B : Matrix V V ℝ) :
    (A * B).toBlock q r = A.toBlock q p * B.toBlock p r +
      A.toBlock q (fun v => ¬ p v) * B.toBlock (fun v => ¬ p v) r := by
  ext a b
  rw [add_apply, mul_apply, mul_apply, toBlock_apply, mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun v => p v)]
  rfl

/-- **Frame covariance.** Under any invertible frame change `P` respecting the
split, `M ↦ P M Pᵀ` induces the same congruence on the reduced operator. The
frames need not be orthogonal and need not commute with anything. -/
theorem boundarySchur_congr_frame (P : Matrix V V ℝ) (hP : RespectsSplit p P)
    (hPi : IsUnit (interior P p).det) :
    boundarySchur (P * M * Pᵀ) p =
      P.toBlock p p * boundarySchur M p * (P.toBlock p p)ᵀ := by
  have z1 : P.toBlock p (fun v => ¬ p v) = 0 := by
    ext a b; exact hP _ _ (fun h => b.2 (h.mp a.2))
  have z2 : P.toBlock (fun v => ¬ p v) p = 0 := by
    ext a b; exact hP _ _ (fun h => a.2 (h.mpr b.2))
  have t (q r : V → Prop) : Pᵀ.toBlock q r = (P.toBlock r q)ᵀ := rfl
  have hPit : IsUnit (interior P p)ᵀ.det := by rwa [det_transpose]
  have e1 : (interior P p)ᵀ * ((interior P p)ᵀ)⁻¹ = 1 := mul_nonsing_inv _ hPit
  have e2 : (interior P p)⁻¹ * interior P p = 1 := nonsing_inv_mul _ hPi
  unfold boundarySchur
  simp only [toBlock_mul_split (p := p), t, z1, z2, transpose_zero, zero_mul, mul_zero,
    add_zero, zero_add, Matrix.zero_mul, Matrix.mul_zero]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  set A := P.toBlock p p
  set D := interior P p
  set B := M.toBlock p (fun v => ¬ p v)
  set C := M.toBlock (fun v => ¬ p v) p
  set N := M.toBlock (fun v => ¬ p v) (fun v => ¬ p v)
  calc A * B * Dᵀ * ((Dᵀ)⁻¹ * (N⁻¹ * D⁻¹)) * (D * C * Aᵀ)
      = A * B * (Dᵀ * (Dᵀ)⁻¹) * N⁻¹ * (D⁻¹ * D) * C * Aᵀ := by
        simp only [Matrix.mul_assoc]
    _ = A * (B * N⁻¹ * C) * Aᵀ := by
        rw [e1, e2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-! ### Towers of reductions -/

/-- If both interiors are invertible, so is the interior met at the second
stage of a two-stage reduction. -/
theorem isUnit_second_stage {q : V → Prop} [DecidablePred q]
    (hpq : ∀ v, p v → q v)
    (hq : IsUnit (interior M q).det) (hp : IsUnit (interior M p).det) :
    IsUnit (interior (boundarySchur M q) (fun v : {v // q v} => p v)).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit, ← coe_mulVecLin,
    ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  rw [mulVecLin_apply] at hw
  let x' : {v // q v} → ℝ := glue (fun v : {v // q v} => p v) 0 w
  have hx' : ∀ v : {v // q v}, ¬ p v → (boundarySchur M q *ᵥ x') v = 0 := by
    intro v hv
    have := congrFun hw ⟨v, hv⟩
    rw [mulVec_glue]
    simpa using this
  have hx0 := eq_extend_of_interior (M := M) hp (x := extend M q x') (fun v hv => by
    rw [mulVec_extend_bulk hq]
    by_cases hv' : q v
    · simpa [glue, hv'] using hx' ⟨v, hv'⟩ hv
    · simp [glue, hv'])
  have hb : (fun v : {v // p v} => extend M q x' v) = 0 := by
    funext v
    simp [extend, glue, hpq v v.2, x', v.2]
  rw [hb] at hx0
  have hz : extend M p (0 : {v // p v} → ℝ) = 0 := by
    funext v; by_cases hv : p v <;> simp [extend, glue, bulk, hv]
  funext v
  have := congrFun (hx0.trans hz) v.1.1
  simpa [extend, glue, v.1.2, x', v.2] using this

/-- **Tower law.** Reducing first to `q` and then to `p ⊆ q` gives the same
operator as reducing to `p` at once. Iterating it, a finite nested chain of
boundaries can be reduced in any number of stages. -/
theorem boundarySchur_tower {q : V → Prop} [DecidablePred q]
    (hpq : ∀ v, p v → q v)
    (hq : IsUnit (interior M q).det)
    (hp : IsUnit (interior M p).det)
    (y : {v // p v} → ℝ) (v : V) (hv : p v) :
    (boundarySchur (boundarySchur M q) (fun v : {v // q v} => p v) *ᵥ
        fun u => y ⟨u.1, u.2⟩) ⟨⟨v, hpq v hv⟩, hv⟩ =
      (boundarySchur M p *ᵥ y) ⟨v, hv⟩ := by
  have hpq' := isUnit_second_stage hpq hq hp
  set y' : {u : {v // q v} // p u} → ℝ := fun u => y ⟨u.1, u.2⟩
  obtain ⟨x', hx'y, hx'⟩ := (boundarySchur_mulVec_eq_iff hpq' y' _).mp rfl
  obtain ⟨x, hxx', hx⟩ := (boundarySchur_mulVec_eq_iff hq x' _).mp rfl
  have key : boundarySchur M p *ᵥ y =
      fun u : {v // p v} =>
        (boundarySchur (boundarySchur M q) (fun v : {v // q v} => p v) *ᵥ y')
          ⟨⟨u.1, hpq u.1 u.2⟩, u.2⟩ := by
    rw [boundarySchur_mulVec_eq_iff hp]
    refine ⟨x, fun u => ?_, ?_⟩
    · rw [hxx' ⟨u, hpq u u.2⟩, hx'y ⟨⟨u, hpq u u.2⟩, u.2⟩]
    · rw [hx, hx']
      funext u
      by_cases hu : p u
      · simp [glue, hu, hpq u hu]
      · by_cases hu' : q u <;> simp [glue, hu, hu']
  rw [key]

end SchurTower
end ConnectionLaplacian
