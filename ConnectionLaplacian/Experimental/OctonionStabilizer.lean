import ConnectionLaplacian.Experimental.OctonionSpectrum

/-!
# Octonion basis units are Pauli operators

* `octCoord_unit`: in a suitably signed basis, left multiplication by each of
  the eight basis octonions is a signed shift with a character of `(ℤ/2)³`.
  These are real three-qubit Pauli operators.
* `finrank_octSections_basis`: so if every label is `±` a basis unit, the space
  of parallel sections on any connected graph has dimension 0, 1, 2, 4 or 8.
-/

namespace ConnectionLaplacian
namespace HypercomplexBalance

open Quaternion FiniteDimensional StabilizerBalance

/-! ### Basis units are three-qubit Pauli operators -/

/-- Index group of the eight coordinates. -/
abbrev Bits := ZMod 2 × ZMod 2 × ZMod 2

/-- The eight basis octonions `1, i, j, k, l, il, jl, kl` (up to sign). -/
noncomputable def octUnit : Bits → Oct
  | (0, 0, 0) => (⟨1,0,0,0⟩, 0)
  | (1, 0, 0) => (⟨0,1,0,0⟩, 0)
  | (0, 1, 0) => (⟨0,0,1,0⟩, 0)
  | (1, 1, 0) => (⟨0,0,0,1⟩, 0)
  | (0, 0, 1) => (0, ⟨1,0,0,0⟩)
  | (1, 0, 1) => (0, ⟨0,1,0,0⟩)
  | (0, 1, 1) => (0, ⟨0,0,1,0⟩)
  | (1, 1, 1) => (0, ⟨0,0,0,1⟩)

/-- Coordinates in the basis with the last sign flipped. Without the flip the
units are not Weyl operators. -/
noncomputable def octCoord : Oct ≃ₗ[ℝ] (Bits → ℝ) where
  toFun x
    | (0, 0, 0) => x.1.re
    | (1, 0, 0) => x.1.imI
    | (0, 1, 0) => x.1.imJ
    | (1, 1, 0) => x.1.imK
    | (0, 0, 1) => x.2.re
    | (1, 0, 1) => x.2.imI
    | (0, 1, 1) => x.2.imJ
    | (1, 1, 1) => -x.2.imK
  invFun f := (⟨f (0,0,0), f (1,0,0), f (0,1,0), f (1,1,0)⟩,
    ⟨f (0,0,1), f (1,0,1), f (0,1,1), -f (1,1,1)⟩)
  map_add' x y := by
    funext ⟨a, b, c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [add_comm]
  map_smul' r x := by
    funext ⟨a, b, c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
  left_inv x := by ext <;> simp
  right_inv f := by
    funext ⟨a, b, c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

/-- The sign `(-1)^(m·a)`, over the integers so that it can be computed. -/
def bitSign (m a : Bits) : ℤ :=
  if m.1 * a.1 + m.2.1 * a.2.1 + m.2.2 * a.2.2 = 0 then 1 else -1

lemma bitSign_add : ∀ m a b : Bits, bitSign m (a + b) = bitSign m a * bitSign m b := by
  decide

lemma bitSign_zero : ∀ m : Bits, bitSign m 0 = 1 := by decide

/-- The eight real characters of `(ℤ/2)³`. -/
noncomputable def bitChar (m : Bits) : AddChar Bits ℝ where
  toFun a := bitSign m a
  map_zero_eq_one' := by
    show ((bitSign m 0 : ℤ) : ℝ) = 1
    rw [bitSign_zero, Int.cast_one]
  map_add_eq_mul' a b := by
    show ((bitSign m (a + b) : ℤ) : ℝ) = bitSign m a * bitSign m b
    rw [bitSign_add, Int.cast_mul]

/-- Scalar sign and character of each basis unit. -/
def unitData : Bits → ℤ × Bits
  | (0, 0, 0) => (1, 0, 0, 0)
  | (1, 0, 0) => (-1, 1, 0, 0)
  | (0, 1, 0) => (-1, 1, 1, 0)
  | (1, 1, 0) => (-1, 0, 1, 1)
  | (0, 0, 1) => (-1, 1, 1, 1)
  | (1, 0, 1) => (-1, 0, 0, 1)
  | (0, 1, 1) => (-1, 1, 0, 1)
  | (1, 1, 1) => (1, 0, 1, 0)

lemma unitData_ne_zero : ∀ i, (unitData i).1 ≠ 0 := by decide

private lemma bits_cases {P : Bits → Prop} (h0 : P (0,0,0)) (h1 : P (1,0,0)) (h2 : P (0,1,0))
    (h3 : P (1,1,0)) (h4 : P (0,0,1)) (h5 : P (1,0,1)) (h6 : P (0,1,1)) (h7 : P (1,1,1)) :
    ∀ i, P i := by
  rintro ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> assumption

private lemma two_bits : (1 : ZMod 2) + 1 = 0 := by decide
private lemma three_bits : (1 : ZMod 2) + 1 + 1 = 1 := by decide

set_option maxHeartbeats 2000000 in
/-- Each basis unit acts as a signed shift with a character. -/
lemma octCoord_unit (i j : Bits) (x : Oct) :
    octCoord (octMul (octUnit i) x) j =
      ((unitData i).1 * bitSign (unitData i).2 j : ℤ) * octCoord x (j + i) := by
  revert j
  revert i
  refine bits_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine bits_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [octUnit, unitData, bitSign, octCoord, octMul, two_bits, three_bits,
      -Prod.mk_one_one, -Prod.mk_zero_zero]

/-- `±` a basis unit. -/
def IsBasisLabel (p : Oct) : Prop := ∃ i, p = octUnit i ∨ p = -octUnit i

lemma octUnit_ne_zero (i : Bits) : octUnit i ≠ 0 := by
  have h : ∀ i, octNormSq (octUnit i) = 1 := by
    refine bits_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [octUnit, octNormSq, normSq_def']
  intro h0
  have h1 := h i
  simp [h0, octNormSq] at h1

lemma IsBasisLabel.ne_zero {p : Oct} (hp : IsBasisLabel p) : p ≠ 0 := by
  obtain ⟨i, rfl | rfl⟩ := hp
  · exact octUnit_ne_zero i
  · exact neg_ne_zero.mpr (octUnit_ne_zero i)

/-- Left multiplication by `p`, read in the signed coordinates. -/
noncomputable def coordLeft (p : Oct) (hp : p ≠ 0) : (Bits → ℝ) ≃ₗ[ℝ] (Bits → ℝ) :=
  octCoord.symm ≪≫ₗ octLeft p hp ≪≫ₗ octCoord

lemma isWeyl_coordLeft {p : Oct} (hp : IsBasisLabel p) :
    IsWeyl (coordLeft p hp.ne_zero) := by
  have hz : ∀ i, ((unitData i).1 : ℝ) ≠ 0 := fun i => Int.cast_ne_zero.mpr (unitData_ne_zero i)
  have key : ∀ i x j, octCoord (octMul (octUnit i) (octCoord.symm x)) j =
      (unitData i).1 * bitChar (unitData i).2 j * x (j + i) := fun i x j => by
    rw [octCoord_unit, LinearEquiv.apply_symm_apply, Int.cast_mul]; rfl
  obtain ⟨i, h | h⟩ := hp
  · refine ⟨(unitData i).1, bitChar (unitData i).2, i, hz i, fun x j => ?_⟩
    show octCoord (octMul p (octCoord.symm x)) j = _
    rw [h, key]
  · refine ⟨-(unitData i).1, bitChar (unitData i).2, i, neg_ne_zero.mpr (hz i), fun x j => ?_⟩
    show octCoord (octMul p (octCoord.symm x)) j = _
    rw [h, ← neg_one_smul ℝ (octUnit i), smul_octMul, map_smul, Pi.smul_apply, key,
      smul_eq_mul]
    ring

variable {V E : Type*} {src dst : E → V} {q : E → Oct}

/-- **Basis labels.** If every label is `±` a basis unit, the sections over any
connected graph form a space of dimension 0, 1, 2, 4 or 8. -/
theorem finrank_octSections_basis [Nonempty V]
    (hq : ∀ e, IsBasisLabel (q e)) (hc : Connected src dst) :
    finrank ℝ (octSections src dst q) ∈ ({0, 1, 2, 4, 8} : Set ℕ) := by
  let Φ : (V → Oct) ≃ₗ[ℝ] (V → Bits → ℝ) := LinearEquiv.piCongrRight fun _ => octCoord
  have hmap : (octSections src dst q).map (Φ : (V → Oct) →ₗ[ℝ] (V → Bits → ℝ)) =
      sections src dst fun e => coordLeft (q e) (hq e).ne_zero := by
    ext y
    obtain ⟨x, rfl⟩ := Φ.surjective y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    refine forall_congr' fun e => ?_
    show _ ↔ octCoord (x (src e)) =
      octCoord (octMul (q e) (octCoord.symm (octCoord (x (dst e)))))
    rw [LinearEquiv.symm_apply_apply, octCoord.injective.eq_iff]
  have h := finrank_sections_weyl (fun e => isWeyl_coordLeft (hq e)) hc
  rw [← hmap, LinearEquiv.finrank_map_eq] at h
  have hcard : Fintype.card Bits = 8 := rfl
  rw [hcard] at h
  rcases h with h | h
  · simp [h]
  · have hle := Nat.le_of_dvd (by norm_num) h
    generalize finrank ℝ (octSections src dst q) = n at h hle
    interval_cases n <;> simp_all <;> omega

end HypercomplexBalance
end ConnectionLaplacian
