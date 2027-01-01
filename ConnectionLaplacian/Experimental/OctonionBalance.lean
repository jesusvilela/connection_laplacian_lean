import ConnectionLaplacian.Experimental.HypercomplexBalance
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# What survives of balance over the octonions

`HypercomplexBalance.lean` proves two things over a division ring: a nonzero
parallel section exists iff the transport is a pure gauge (*existence*), and
all sections are then right multiples of one (*rigidity*). Over the octonions
these separate.

* `oct_exists_parallel_iff_pureGauge`: **existence survives unchanged**, on
  every connected graph. It needs only the alternative law, never associativity.
* `octParallel_mul_const_iff`: rigidity is replaced by an exact condition. If
  `g` is a gauge, `v ↦ g v * c` is parallel iff the associator of
  `(q e, g (dst e), c)` vanishes on every edge.
* `finrank_octSections_le`: the space of sections has real dimension at most 8.
* `finrank_octK4`: on the complete graph `K₄` with one imaginary unit on each
  edge that dimension is exactly **1**. Over ℍ it could only be 0 or 4.
-/

namespace ConnectionLaplacian
namespace HypercomplexBalance

open Quaternion

/-! ### Alternative laws and inverses -/

/-- Squared norm of an octonion. -/
noncomputable def octNormSq (x : Oct) : ℝ := normSq x.1 + normSq x.2

/-- Octonion conjugation. -/
noncomputable def octConj (x : Oct) : Oct := (star x.1, -x.2)

lemma octNormSq_ne_zero {x : Oct} (hx : x ≠ 0) : octNormSq x ≠ 0 := by
  intro h
  have h1 : 0 ≤ normSq x.1 := normSq_nonneg
  have h2 : 0 ≤ normSq x.2 := normSq_nonneg
  unfold octNormSq at h
  exact hx (Prod.ext (normSq_eq_zero.mp (by linarith)) (normSq_eq_zero.mp (by linarith)))

section RingIdentities
variable {R : Type*} [Ring R] (a a' b b' c c' d d' : R)
private lemma ring1 : a' * (a * c - d' * b) - (a' * d' + c * b') * -b =
    a' * a * c + c * (b' * b) := by noncomm_ring
private lemma ring2 : (d * a + b * c') * a' + -b * (c' * a' - b' * d) =
    d * (a * a') + b * b' * d := by noncomm_ring
private lemma ring3 : (c * a' - -b' * d) * a - b' * (-b * c + d * a) =
    c * (a' * a) + b' * b * c := by noncomm_ring
private lemma ring4 : b * (c * a' - -b' * d) + (-b * c + d * a) * a' =
    d * (a * a') + b * b' * d := by noncomm_ring
end RingIdentities

private lemma snegH (b : ℍ[ℝ]) : star (-b) = -star b := star_neg b
private lemma addSmulH (r s : ℝ) (c : ℍ[ℝ]) : (r + s) • c = r • c + s • c := by
  ext <;> simp <;> ring
private lemma smulMulH (r : ℝ) (a b : ℍ[ℝ]) : (r • a) * b = r • (a * b) := by
  ext <;> simp <;> ring
private lemma mulSmulH (r : ℝ) (a b : ℍ[ℝ]) : a * (r • b) = r • (a * b) := by
  ext <;> simp <;> ring
private lemma smulSubH (r : ℝ) (a b : ℍ[ℝ]) : r • (a - b) = r • a - r • b := by
  ext <;> simp <;> ring
private lemma smulAddH (r : ℝ) (a b : ℍ[ℝ]) : r • (a + b) = r • a + r • b := by
  ext <;> simp <;> ring
private lemma starSmulH (r : ℝ) (a : ℍ[ℝ]) : star (r • a) = r • star a := by
  ext <;> simp

private lemma nl (a b c : ℍ[ℝ]) :
    star a * a * c + c * (star b * b) = (normSq a + normSq b) • c := by
  rw [star_mul_self, star_mul_self, coe_mul_eq_smul, mul_coe_eq_smul, addSmulH]

private lemma nr (a b c : ℍ[ℝ]) :
    c * (a * star a) + b * star b * c = (normSq a + normSq b) • c := by
  rw [self_mul_star, self_mul_star, coe_mul_eq_smul, mul_coe_eq_smul, addSmulH]

/-- Left alternative law, in the form `q̄ (q x) = |q|² x`. -/
lemma octConj_mul_cancel (q x : Oct) :
    octMul (octConj q) (octMul q x) = octNormSq q • x := by
  obtain ⟨a, b⟩ := q
  obtain ⟨c, d⟩ := x
  refine Prod.ext ?_ ?_
  · show star a * (a * c - star d * b) - star (d * a + b * star c) * -b =
      (normSq a + normSq b) • c
    rw [← nl, star_add, star_mul, star_mul, star_star]
    exact ring1 a (star a) b (star b) c (star d)
  · show (d * a + b * star c) * star a + -b * star (a * c - star d * b) =
      (normSq a + normSq b) • d
    rw [← nr, star_sub, star_mul, star_mul, star_star]
    exact ring2 a (star a) b (star b) (star c) d

/-- Right alternative law, in the form `(x ȳ) y = |y|² x`. -/
lemma octMul_conj_cancel (x y : Oct) :
    octMul (octMul x (octConj y)) y = octNormSq y • x := by
  obtain ⟨a, b⟩ := y
  obtain ⟨c, d⟩ := x
  refine Prod.ext ?_ ?_
  · show (c * star a - star (-b) * d) * a - star b * (-b * c + d * star (star a)) =
      (normSq a + normSq b) • c
    rw [star_star, snegH, addSmulH, ← mul_coe_eq_smul, ← coe_mul_eq_smul,
      ← star_mul_self, ← star_mul_self]
    exact ring3 a (star a) b (star b) c d
  · show b * (c * star a - star (-b) * d) + (-b * c + d * star (star a)) * star a =
      (normSq a + normSq b) • d
    rw [← nr, star_star, snegH]
    exact ring4 a (star a) b (star b) c d

/-- The same law with the conjugate outside: `(x y) ȳ = |y|² x`. -/
lemma octMul_mul_conj (x y : Oct) :
    octMul (octMul x y) (octConj y) = octNormSq y • x := by
  have h := octMul_conj_cancel x (octConj y)
  have h1 : octConj (octConj y) = y := by simp [octConj]
  have h2 : octNormSq (octConj y) = octNormSq y := by simp [octConj, octNormSq]
  rwa [h1, h2] at h

lemma octMul_smul (c : ℝ) (x y : Oct) : octMul x (c • y) = c • octMul x y := by
  refine Prod.ext ?_ ?_
  · show x.1 * (c • y.1) - star (c • y.2) * x.2 = c • (x.1 * y.1 - star y.2 * x.2)
    rw [starSmulH, mulSmulH, smulMulH, smulSubH]
  · show (c • y.2) * x.1 + x.2 * star (c • y.1) = c • (y.2 * x.1 + x.2 * star y.1)
    rw [starSmulH, mulSmulH, smulMulH, smulAddH]

lemma octMul_add (x y z : Oct) : octMul x (y + z) = octMul x y + octMul x z := by
  refine Prod.ext ?_ ?_
  · show x.1 * (y.1 + z.1) - star (y.2 + z.2) * x.2 =
      (x.1 * y.1 - star y.2 * x.2) + (x.1 * z.1 - star z.2 * x.2)
    rw [star_add]; noncomm_ring
  · show (y.2 + z.2) * x.1 + x.2 * star (y.1 + z.1) =
      (y.2 * x.1 + x.2 * star y.1) + (z.2 * x.1 + x.2 * star z.1)
    rw [star_add]; noncomm_ring

lemma smul_octMul (c : ℝ) (x y : Oct) : octMul (c • x) y = c • octMul x y := by
  refine Prod.ext ?_ ?_
  · show (c • x.1) * y.1 - star y.2 * (c • x.2) = c • (x.1 * y.1 - star y.2 * x.2)
    rw [mulSmulH, smulMulH, smulSubH]
  · show y.2 * (c • x.1) + (c • x.2) * star y.1 = c • (y.2 * x.1 + x.2 * star y.1)
    rw [mulSmulH, smulMulH, smulAddH]

lemma octMul_zero (x : Oct) : octMul x 0 = 0 := by simp [octMul]

/-- The inverse of an octonion (zero at zero). -/
noncomputable def octInv (x : Oct) : Oct := (octNormSq x)⁻¹ • octConj x

/-- `(x y⁻¹) y = x`. -/
theorem octMul_inv_cancel (x : Oct) {y : Oct} (hy : y ≠ 0) :
    octMul (octMul x (octInv y)) y = x := by
  rw [octInv, octMul_smul, smul_octMul, octMul_conj_cancel, smul_smul,
    inv_mul_cancel₀ (octNormSq_ne_zero hy), one_smul]

/-- `(q y) y⁻¹ = q`. -/
theorem octMul_mul_inv (q : Oct) {y : Oct} (hy : y ≠ 0) :
    octMul (octMul q y) (octInv y) = q := by
  rw [octInv, octMul_smul, octMul_mul_conj, smul_smul,
    inv_mul_cancel₀ (octNormSq_ne_zero hy), one_smul]

/-- No zero divisors. -/
theorem octMul_eq_zero {q : Oct} (hq : q ≠ 0) {x : Oct} : octMul q x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h2 := octConj_mul_cancel q x
    rw [h, octMul_zero] at h2
    exact (smul_eq_zero.mp h2.symm).resolve_left (octNormSq_ne_zero hq)
  · rintro rfl; exact octMul_zero q

/-! ### Balance on an arbitrary connected graph -/

variable {V E : Type*} (src dst : E → V) (q : E → Oct)

/-- A field carried to itself by every edge, with octonionic transport. -/
def IsOctParallel (x : V → Oct) : Prop := ∀ e, x (src e) = octMul (q e) (x (dst e))

/-- The transport comes from a nonzero octonion at each vertex. -/
def IsOctPureGauge : Prop :=
  ∃ g : V → Oct, (∀ v, g v ≠ 0) ∧ ∀ e, q e = octMul (g (src e)) (octInv (g (dst e)))

variable {src dst q}

theorem IsOctParallel.zero_iff {x : V → Oct} (hx : IsOctParallel src dst q x)
    (hq : ∀ e, q e ≠ 0) (hc : Connected src dst) (u v : V) : x u = 0 ↔ x v = 0 := by
  induction hc u v with
  | rel a b h =>
    obtain ⟨e, rfl, rfl⟩ := h
    rw [hx e, octMul_eq_zero (hq e)]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Existence survives.** On a connected graph with nonzero octonionic
transports, a nonzero parallel section exists iff the transport is a pure
gauge. The section and the gauge are the same object. -/
theorem oct_exists_parallel_iff_pureGauge [Nonempty V]
    (hq : ∀ e, q e ≠ 0) (hc : Connected src dst) :
    (∃ x, IsOctParallel src dst q x ∧ x ≠ 0) ↔ IsOctPureGauge src dst q := by
  constructor
  · rintro ⟨x, hx, hne⟩
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hne
    have hall : ∀ v, x v ≠ 0 := fun v h => hv₀ ((hx.zero_iff hq hc v v₀).mp h)
    exact ⟨x, hall, fun e => by rw [hx e, octMul_mul_inv _ (hall _)]⟩
  · rintro ⟨g, hg, hqg⟩
    refine ⟨g, fun e => ?_, fun h => ?_⟩
    · rw [hqg e, octMul_inv_cancel _ (hg _)]
    · obtain ⟨v⟩ := ‹Nonempty V›
      exact hg v (congrFun h v)

/-- **What replaces rigidity.** Given one section `g`, the right multiple
`g * c` is a section iff the associator `(q, g, c)` vanishes on every edge. -/
theorem octParallel_mul_const_iff {g : V → Oct} (hg : IsOctParallel src dst q g)
    (c : Oct) :
    IsOctParallel src dst q (fun v => octMul (g v) c) ↔
      ∀ e, octMul (octMul (q e) (g (dst e))) c =
        octMul (q e) (octMul (g (dst e)) c) := by
  unfold IsOctParallel
  exact forall_congr' fun e => by rw [← hg e]

variable (src dst q)

/-- The real vector space of parallel sections. -/
noncomputable def octSections : Submodule ℝ (V → Oct) where
  carrier := {x | IsOctParallel src dst q x}
  add_mem' {x y} hx hy e := by
    show x _ + y _ = octMul _ (x _ + y _)
    rw [octMul_add, ← hx e, ← hy e]
  zero_mem' e := (octMul_zero _).symm
  smul_mem' c x hx e := by
    show c • x _ = octMul _ (c • x _)
    rw [octMul_smul, ← hx e]

/-- A section is determined by its value at one vertex, so there are at most
eight real dimensions of them. -/
theorem finrank_octSections_le [Nonempty V]
    (hq : ∀ e, q e ≠ 0) (hc : Connected src dst) :
    FiniteDimensional.finrank ℝ (octSections src dst q) ≤ 8 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let ev : octSections src dst q →ₗ[ℝ] Oct :=
    (LinearMap.proj v₀).comp (octSections src dst q).subtype
  have hinj : Function.Injective ev := by
    intro x y hxy
    have hp : IsOctParallel src dst q (x - y).1 := (x - y).2
    have h0 : (x - y).1 v₀ = 0 := sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (Subtype.ext (funext fun v => (hp.zero_iff hq hc v v₀).mpr h0))
  have h8 : FiniteDimensional.finrank ℝ Oct = 8 := by
    rw [FiniteDimensional.finrank_prod, Quaternion.finrank_eq_four]
  exact h8 ▸ LinearMap.finrank_le_finrank_of_injective hinj

/-! ### `K₄` with one imaginary unit per edge -/

/-- Edges `01, 02, 03, 12, 23, 31` of the complete graph on four vertices. -/
def k4Src : Fin 6 → Fin 4 := ![0, 0, 0, 1, 2, 3]
def k4Dst : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 1]

/-- Transports: six different imaginary units. -/
noncomputable def k4Q : Fin 6 → Oct :=
  ![(⟨0,0,0,1⟩, 0), (0, ⟨0,1,0,0⟩), (⟨0,0,1,0⟩, 0), (⟨0,1,0,0⟩, 0),
    (0, ⟨0,0,1,0⟩), (0, ⟨0,0,0,1⟩)]

/-- The one section, up to scale. -/
noncomputable def k4Section : Fin 4 → Oct :=
  ![(⟨0,0,1,-1⟩, ⟨1,1,0,0⟩), (⟨-1,1,0,0⟩, ⟨0,0,1,-1⟩),
    (⟨1,1,0,0⟩, ⟨0,0,1,1⟩), (⟨1,1,0,0⟩, ⟨0,0,-1,-1⟩)]

lemma k4Section_parallel : IsOctParallel k4Src k4Dst k4Q k4Section := by
  intro e
  fin_cases e
  · show (((⟨0,0,1,-1⟩ : ℍ[ℝ]), (⟨1,1,0,0⟩ : ℍ[ℝ])) : Oct) =
      octMul ((⟨0,0,0,1⟩ : ℍ[ℝ]), 0)
        ((⟨-1,1,0,0⟩ : ℍ[ℝ]), (⟨0,0,1,-1⟩ : ℍ[ℝ]))
    ext <;> simp [octMul]
  · show (((⟨0,0,1,-1⟩ : ℍ[ℝ]), (⟨1,1,0,0⟩ : ℍ[ℝ])) : Oct) =
      octMul (0, (⟨0,1,0,0⟩ : ℍ[ℝ]))
        ((⟨1,1,0,0⟩ : ℍ[ℝ]), (⟨0,0,1,1⟩ : ℍ[ℝ]))
    ext <;> simp [octMul]
  · show (((⟨0,0,1,-1⟩ : ℍ[ℝ]), (⟨1,1,0,0⟩ : ℍ[ℝ])) : Oct) =
      octMul ((⟨0,0,1,0⟩ : ℍ[ℝ]), 0)
        ((⟨1,1,0,0⟩ : ℍ[ℝ]), (⟨0,0,-1,-1⟩ : ℍ[ℝ]))
    ext <;> simp [octMul]
  · show (((⟨-1,1,0,0⟩ : ℍ[ℝ]), (⟨0,0,1,-1⟩ : ℍ[ℝ])) : Oct) =
      octMul ((⟨0,1,0,0⟩ : ℍ[ℝ]), 0)
        ((⟨1,1,0,0⟩ : ℍ[ℝ]), (⟨0,0,1,1⟩ : ℍ[ℝ]))
    ext <;> simp [octMul]
  · show (((⟨1,1,0,0⟩ : ℍ[ℝ]), (⟨0,0,1,1⟩ : ℍ[ℝ])) : Oct) =
      octMul (0, (⟨0,0,1,0⟩ : ℍ[ℝ]))
        ((⟨1,1,0,0⟩ : ℍ[ℝ]), (⟨0,0,-1,-1⟩ : ℍ[ℝ]))
    ext <;> simp [octMul]
  · show (((⟨1,1,0,0⟩ : ℍ[ℝ]), (⟨0,0,-1,-1⟩ : ℍ[ℝ])) : Oct) =
      octMul (0, (⟨0,0,0,1⟩ : ℍ[ℝ]))
        ((⟨-1,1,0,0⟩ : ℍ[ℝ]), (⟨0,0,1,-1⟩ : ℍ[ℝ]))
    ext <;> simp [octMul]

set_option maxHeartbeats 2000000 in
lemma k4_parallel_eq {x : Fin 4 → Oct} (hx : IsOctParallel k4Src k4Dst k4Q x) :
    x = (x 0).1.imJ • k4Section := by
  have e0 : x 0 = octMul (⟨0,0,0,1⟩, 0) (x 1) := hx 0
  have e1 : x 0 = octMul (0, ⟨0,1,0,0⟩) (x 2) := hx 1
  have e2 : x 0 = octMul (⟨0,0,1,0⟩, 0) (x 3) := hx 2
  have e3 : x 1 = octMul (⟨0,1,0,0⟩, 0) (x 2) := hx 3
  have e4 : x 2 = octMul (0, ⟨0,0,1,0⟩) (x 3) := hx 4
  have e5 : x 3 = octMul (0, ⟨0,0,0,1⟩) (x 1) := hx 5
  simp only [Prod.ext_iff, Quaternion.ext_iff, octMul, Quaternion.neg_re,
    Quaternion.neg_imI, Quaternion.neg_imJ, Quaternion.neg_imK, Quaternion.sub_re,
    Quaternion.sub_imI, Quaternion.sub_imJ, Quaternion.sub_imK, Quaternion.add_re,
    Quaternion.add_imI, Quaternion.add_imJ, Quaternion.add_imK, Quaternion.mul_re,
    Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re,
    Quaternion.star_imI, Quaternion.star_imJ, Quaternion.star_imK,
    Quaternion.zero_re, Quaternion.zero_imI, Quaternion.zero_imJ,
    Quaternion.zero_imK, zero_mul, one_mul, mul_zero, mul_one, sub_zero, zero_sub,
    add_zero, zero_add, neg_neg, mul_neg, neg_mul, sub_neg_eq_add, neg_zero] at e0 e1 e2 e3 e4 e5
  obtain ⟨⟨a1,a2,a3,a4⟩,a5,a6,a7,a8⟩ := e0
  obtain ⟨⟨b1,b2,b3,b4⟩,b5,b6,b7,b8⟩ := e1
  obtain ⟨⟨c1,c2,c3,c4⟩,c5,c6,c7,c8⟩ := e2
  obtain ⟨⟨d1,d2,d3,d4⟩,d5,d6,d7,d8⟩ := e3
  obtain ⟨⟨f1,f2,f3,f4⟩,f5,f6,f7,f8⟩ := e4
  obtain ⟨⟨g1,g2,g3,g4⟩,g5,g6,g7,g8⟩ := e5
  funext v
  fin_cases v
  · show x 0 = (x 0).1.imJ • (((⟨0,0,1,-1⟩ : ℍ[ℝ]), (⟨1,1,0,0⟩ : ℍ[ℝ])) : Oct)
    ext <;> simp <;> linarith
  · show x 1 = (x 0).1.imJ • (((⟨-1,1,0,0⟩ : ℍ[ℝ]), (⟨0,0,1,-1⟩ : ℍ[ℝ])) : Oct)
    ext <;> simp <;> linarith
  · show x 2 = (x 0).1.imJ • (((⟨1,1,0,0⟩ : ℍ[ℝ]), (⟨0,0,1,1⟩ : ℍ[ℝ])) : Oct)
    ext <;> simp <;> linarith
  · show x 3 = (x 0).1.imJ • (((⟨1,1,0,0⟩ : ℍ[ℝ]), (⟨0,0,-1,-1⟩ : ℍ[ℝ])) : Oct)
    ext <;> simp <;> linarith

/-- **A one-dimensional space of sections.** Over a division ring
the dimension would be 0 or that of the whole ring. -/
theorem finrank_octK4 :
    FiniteDimensional.finrank ℝ (octSections k4Src k4Dst k4Q) = 1 := by
  have hspan : octSections k4Src k4Dst k4Q = Submodule.span ℝ {k4Section} := by
    ext x
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hx; exact ⟨_, (k4_parallel_eq hx).symm⟩
    · rintro ⟨t, rfl⟩
      exact (octSections k4Src k4Dst k4Q).smul_mem t k4Section_parallel
  have hne : k4Section ≠ 0 := by
    intro h
    have := congrArg (fun o : Oct => o.1.imJ) (congrFun h 0)
    simp [k4Section] at this
  rw [hspan, finrank_span_singleton hne]

end HypercomplexBalance
end ConnectionLaplacian
