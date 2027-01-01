import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Balance with hypercomplex transport, and where it stops working

In the ℤ/2 theory a component is *balanced* iff its wrap edges come from a
vertex potential. Here the transport on each edge is a nonzero element of an
arbitrary division ring `K` (ℝ, ℂ, ℍ, ...), acting by left multiplication.
No commutativity is used.

* `exists_parallel_iff_pureGauge`: on a connected graph a nonzero parallel
  section exists iff the transport is a pure gauge, `q = g(src) * g(dst)⁻¹`.
  This is the noncommutative form of "balanced iff coboundary".
* `parallel_eq_mul_const`: two parallel sections differ by one constant on
  the right. So the sections form a right line or are zero: all or nothing.

The last part shows that this dichotomy uses **associativity**. For the
Cayley--Dickson double of ℍ (the octonions) a triangle carrying the units
`i, j, k` has parallel sections that are neither zero nor everything:

* `octTriangle_parallel_iff`: they are exactly the pairs `(0, d)`;
* `finrank_octTriangle`: a real space of dimension 4 inside dimension 8.

Gain graphs over ℍ are in the literature (e.g. Belardo et al. 2022); no
novelty is claimed.
-/

namespace ConnectionLaplacian
namespace HypercomplexBalance

section DivisionRing

variable {V E K : Type*} [DivisionRing K] (src dst : E → V) (q : E → K)

/-- A section carried to itself by every edge. -/
def IsParallel (x : V → K) : Prop := ∀ e, x (src e) = q e * x (dst e)

/-- Any two vertices are joined by a path of edges, in either direction. -/
def Connected : Prop :=
  ∀ u v : V, EqvGen (fun a b => ∃ e, src e = a ∧ dst e = b) u v

/-- The transport comes from a choice of invertible frame at each vertex. -/
def IsPureGauge : Prop :=
  ∃ g : V → K, (∀ v, g v ≠ 0) ∧ ∀ e, q e = g (src e) * (g (dst e))⁻¹

variable {src dst q}

/-- On a connected graph a parallel section vanishes nowhere or everywhere. -/
theorem IsParallel.zero_iff {x : V → K} (hx : IsParallel src dst q x)
    (hq : ∀ e, q e ≠ 0) (hc : Connected src dst) (u v : V) :
    x u = 0 ↔ x v = 0 := by
  induction hc u v with
  | rel a b h =>
    obtain ⟨e, rfl, rfl⟩ := h
    rw [hx e, mul_eq_zero, or_iff_right (hq e)]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Noncommutative balance criterion.** -/
theorem exists_parallel_iff_pureGauge [Nonempty V]
    (hq : ∀ e, q e ≠ 0) (hc : Connected src dst) :
    (∃ x, IsParallel src dst q x ∧ x ≠ 0) ↔ IsPureGauge src dst q := by
  constructor
  · rintro ⟨x, hx, hne⟩
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hne
    have hall : ∀ v, x v ≠ 0 := fun v h => hv₀ ((hx.zero_iff hq hc v v₀).mp h)
    refine ⟨x, hall, fun e => ?_⟩
    rw [hx e, mul_assoc, mul_inv_cancel₀ (hall _), mul_one]
  · rintro ⟨g, hg, hqg⟩
    refine ⟨g, fun e => ?_, fun h => ?_⟩
    · rw [hqg e, mul_assoc, inv_mul_cancel₀ (hg _), mul_one]
    · obtain ⟨v⟩ := ‹Nonempty V›
      exact hg v (congrFun h v)

/-- **All or nothing.** Given one nonzero parallel section `x`, every other is
`x * c` for a single constant `c`. -/
theorem parallel_eq_mul_const {x y : V → K}
    (hx : IsParallel src dst q x) (hy : IsParallel src dst q y)
    (hne : x ≠ 0) (hq : ∀ e, q e ≠ 0) (hc : Connected src dst) :
    ∃ c : K, ∀ v, y v = x v * c := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hne
  have hall : ∀ v, x v ≠ 0 := fun v h => hv₀ ((hx.zero_iff hq hc v v₀).mp h)
  refine ⟨(x v₀)⁻¹ * y v₀, fun v => ?_⟩
  -- `y - x * c` is parallel and vanishes at `v₀`.
  have hz : IsParallel src dst q (fun v => y v - x v * ((x v₀)⁻¹ * y v₀)) := by
    intro e
    show y (src e) - x (src e) * _ = q e * (y (dst e) - x (dst e) * _)
    rw [mul_sub, ← hy e, ← mul_assoc (q e), ← hx e]
  have h0 : y v₀ - x v₀ * ((x v₀)⁻¹ * y v₀) = 0 := by
    rw [← mul_assoc, mul_inv_cancel₀ (hv₀ : x v₀ ≠ 0), one_mul, sub_self]
  exact sub_eq_zero.mp ((hz.zero_iff hq hc v v₀).mpr h0)

/-- A loop with transport `q ≠ 1` kills every parallel section. -/
theorem eq_zero_of_loop {x : V → K} (hx : IsParallel src dst q x)
    (hq : ∀ e, q e ≠ 0) (hc : Connected src dst) (e : E)
    (hloop : src e = dst e) (hne : q e ≠ 1) : x = 0 := by
  have h := hx e
  rw [hloop] at h
  have h' : (q e - 1) * x (dst e) = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  have h0 := (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hne)
  funext v
  exact (hx.zero_iff hq hc v (dst e)).mpr h0

end DivisionRing

/-! ### The octonionic boundary -/

open Quaternion

/-- Octonions as pairs of quaternions. -/
abbrev Oct := ℍ[ℝ] × ℍ[ℝ]

/-- Cayley--Dickson product. -/
noncomputable def octMul (x y : Oct) : Oct :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

/-- The quaternion units, placed in the first factor. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

lemma octMul_left (a : ℍ[ℝ]) (y : Oct) : octMul (a, 0) y = (a * y.1, y.2 * a) := by
  simp [octMul]

lemma qijk : qi * (qj * qk) = -1 := by
  ext <;> simp [qi, qj, qk]

lemma qkji : qk * qj * qi = 1 := by
  ext <;> simp [qi, qj, qk]

private lemma eq_zero_of_neg_eq {a : ℍ[ℝ]} (h : -a = a) : a = 0 := by
  have h1 := congrArg Quaternion.re h
  have h2 := congrArg Quaternion.imI h
  have h3 := congrArg Quaternion.imJ h
  have h4 := congrArg Quaternion.imK h
  simp only [Quaternion.neg_re, Quaternion.neg_imI, Quaternion.neg_imJ,
    Quaternion.neg_imK] at h1 h2 h3 h4
  ext
  · show a.re = 0; linarith
  · show a.imI = 0; linarith
  · show a.imJ = 0; linarith
  · show a.imK = 0; linarith

/-- The octonion product is not associative. -/
theorem octMul_not_assoc :
    ∃ x y z : Oct, octMul (octMul x y) z ≠ octMul x (octMul y z) := by
  refine ⟨(qi, 0), (qj, 0), (0, 1), fun h => ?_⟩
  have h2 := congrArg (fun o : Oct => o.2.imK) h
  simp [octMul, qi, qj] at h2
  norm_num at h2

/-- Going once round the triangle with transports `i, j, k`. -/
noncomputable def octHolonomy (x : Oct) : Oct :=
  octMul (qi, 0) (octMul (qj, 0) (octMul (qk, 0) x))

theorem octHolonomy_apply (x : Oct) : octHolonomy x = (-x.1, x.2) := by
  simp only [octHolonomy, octMul_left]
  ext1
  · show qi * (qj * (qk * x.1)) = -x.1
    rw [← mul_assoc qj, ← mul_assoc qi, qijk]; exact neg_one_mul (x.1 : ℍ[ℝ])
  · show x.2 * qk * qj * qi = x.2
    rw [mul_assoc, mul_assoc, ← mul_assoc qk, qkji, mul_one]

/-- A parallel section over the triangle is determined by its value at one
vertex, which must be fixed by the holonomy; the fixed values are the `(0, d)`. -/
theorem octTriangle_parallel_iff (x : Fin 3 → Oct) :
    (x 0 = octMul (qi, 0) (x 1) ∧ x 1 = octMul (qj, 0) (x 2) ∧
      x 2 = octMul (qk, 0) (x 0)) ↔
    ((x 0).1 = 0 ∧ x 2 = octMul (qk, 0) (x 0) ∧ x 1 = octMul (qj, 0) (x 2)) := by
  have hfix : octHolonomy (x 0) = x 0 ↔ (x 0).1 = 0 := by
    rw [octHolonomy_apply, Prod.ext_iff]
    exact ⟨fun h => eq_zero_of_neg_eq h.1, fun h => ⟨by rw [h, neg_zero], rfl⟩⟩
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨hfix.mp (by rw [octHolonomy, ← h2, ← h1, ← h0]), h2, h1⟩
  · rintro ⟨h0, h2, h1⟩
    exact ⟨by rw [h1, h2]; exact (hfix.mpr h0).symm, h1, h2⟩

/-- The holonomy as a real linear map. -/
noncomputable def octHolonomyLin : Oct →ₗ[ℝ] Oct where
  toFun := octHolonomy
  map_add' x y := by
    simp only [octHolonomy_apply]; ext1 <;> simp [add_comm]
  map_smul' c x := by
    simp only [octHolonomy_apply]; ext1 <;> simp

/-- **Failure of all-or-nothing.** The parallel sections over the `i, j, k`
triangle form a space of real dimension 4, strictly between 0 and 8. -/
theorem finrank_octTriangle :
    FiniteDimensional.finrank ℝ
      (LinearMap.ker (octHolonomyLin - LinearMap.id)) = 4 := by
  have hker : LinearMap.ker (octHolonomyLin - LinearMap.id) =
      LinearMap.range (LinearMap.inr ℝ ℍ[ℝ] ℍ[ℝ]) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.mem_range, LinearMap.inr_apply, sub_eq_zero]
    show octHolonomy x = x ↔ _
    rw [octHolonomy_apply]
    constructor
    · intro h
      have : x.1 = 0 := eq_zero_of_neg_eq (congrArg Prod.fst h)
      exact ⟨x.2, by rw [← this]⟩
    · rintro ⟨d, rfl⟩; simp
  rw [hker, LinearMap.finrank_range_of_inj LinearMap.inr_injective,
    Quaternion.finrank_eq_four]

end HypercomplexBalance
end ConnectionLaplacian
