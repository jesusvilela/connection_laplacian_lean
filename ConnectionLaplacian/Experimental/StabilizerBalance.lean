import ConnectionLaplacian.Experimental.HypercomplexBalance
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Counting parallel sections from the monodromy group

Transport on each edge is an invertible linear map of one fixed fibre `W`.

* `exists_monodromy`: on a connected graph the sections are the vectors of `W`
  fixed by a group `G` of closed-walk transports, and `G` stays inside any
  group `H` that contains all the edge labels.
* `finrank_fixed_mul_card`: if each element of `G` is a scalar or has trace 0,
  then either nothing is fixed or `dim (fixed G) * |G| = dim W`.
* `finrank_sections_weyl`: for Weyl labels `x ↦ c χ(j) x(j + t)` over any finite
  abelian group `A`, the section space is zero or its dimension divides `|A|`.

The second item is the dimension count of a stabilizer code. It is classical;
no novelty is claimed.
-/

namespace ConnectionLaplacian
namespace StabilizerBalance

open FiniteDimensional HypercomplexBalance

section Monodromy

variable {V E K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Fields carried to themselves by every edge. -/
def sections (src dst : E → V) (T : E → W ≃ₗ[K] W) : Submodule K (V → W) where
  carrier := {x | ∀ e, x (src e) = T e (x (dst e))}
  add_mem' {x y} hx hy e := by
    show x _ + y _ = T e (x _ + y _)
    rw [map_add, ← hx e, ← hy e]
  zero_mem' e := (map_zero (T e)).symm
  smul_mem' c x hx e := by
    show c • x _ = T e (c • x _)
    rw [map_smul, ← hx e]

/-- Vectors fixed by every element of `G`. -/
def fixed (G : Subgroup (W ≃ₗ[K] W)) : Submodule K W where
  carrier := {w | ∀ g ∈ G, g w = w}
  add_mem' {x y} hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  zero_mem' g _ := map_zero g
  smul_mem' c x hx g hg := by rw [map_smul, hx g hg]

variable {src dst : E → V} {T : E → W ≃ₗ[K] W}

/-- Transport between any two vertices, chosen inside `H`. -/
lemma exists_transport (H : Subgroup (W ≃ₗ[K] W)) (hT : ∀ e, T e ∈ H)
    (hc : Connected src dst) (u v : V) :
    ∃ h ∈ H, ∀ x ∈ sections src dst T, x u = h (x v) := by
  induction hc u v with
  | rel a b h =>
    obtain ⟨e, rfl, rfl⟩ := h
    exact ⟨T e, hT e, fun x hx => hx e⟩
  | refl a => exact ⟨1, H.one_mem, fun x _ => rfl⟩
  | symm a b _ ih =>
    obtain ⟨h, hh, hx⟩ := ih
    exact ⟨h⁻¹, H.inv_mem hh, fun x hxs => by
      rw [hx x hxs]; exact (h.symm_apply_apply _).symm⟩
  | trans a b c _ _ ih1 ih2 =>
    obtain ⟨h1, hh1, hx1⟩ := ih1
    obtain ⟨h2, hh2, hx2⟩ := ih2
    exact ⟨h1 * h2, H.mul_mem hh1 hh2, fun x hxs => by
      rw [hx1 x hxs, hx2 x hxs]; rfl⟩

/-- **Sections are monodromy invariants.** -/
theorem exists_monodromy [Nonempty V] (H : Subgroup (W ≃ₗ[K] W))
    (hT : ∀ e, T e ∈ H) (hc : Connected src dst) :
    ∃ G ≤ H, Nonempty (sections src dst T ≃ₗ[K] fixed G) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  choose h hh hx using fun v => exists_transport H hT hc v v₀
  let S : Set (W ≃ₗ[K] W) := Set.range fun e => (h (src e))⁻¹ * T e * h (dst e)
  have hfix : ∀ w, (∀ e, h (src e) w = T e (h (dst e) w)) →
      w ∈ fixed (Subgroup.closure S) := by
    intro w hw g hg
    refine Subgroup.closure_induction (p := fun g => g w = w) hg ?_ rfl ?_ ?_
    · rintro _ ⟨e, rfl⟩
      show (h (src e)).symm (T e (h (dst e) w)) = w
      rw [← hw e, LinearEquiv.symm_apply_apply]
    · intro a b ha hb
      show a (b w) = w
      rw [hb, ha]
    · intro a ha
      show a.symm w = w
      rw [LinearEquiv.symm_apply_eq, ha]
  refine ⟨Subgroup.closure S, ?_, ⟨LinearEquiv.ofBijective
    (LinearMap.codRestrict _ ((LinearMap.proj v₀).comp (sections src dst T).subtype)
      fun x => hfix _ fun e => ?_) ⟨?_, ?_⟩⟩⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨e, rfl⟩
    exact H.mul_mem (H.mul_mem (H.inv_mem (hh _)) (hT e)) (hh _)
  · show h (src e) (x.1 v₀) = T e (h (dst e) (x.1 v₀))
    rw [← hx _ x.1 x.2, ← hx _ x.1 x.2]; exact x.2 e
  · intro x y hxy
    have h0 : x.1 v₀ = y.1 v₀ := congrArg Subtype.val hxy
    exact Subtype.ext (funext fun v => by rw [hx v x.1 x.2, hx v y.1 y.2, h0])
  · rintro ⟨w, hw⟩
    have key : ∀ e, h (src e) w = T e (h (dst e) w) := fun e => by
      have := hw _ (Subgroup.subset_closure ⟨e, rfl⟩)
      have h2 : (h (src e)).symm (T e (h (dst e) w)) = w := this
      rw [LinearEquiv.symm_apply_eq] at h2
      exact h2.symm
    -- `v ↦ h v w` is a section; its value at `v₀` is `w` because `h v₀`
    -- is injective and fixes `h v₀ w`.
    have hs : (fun v => h v w) ∈ sections src dst T := key
    have h1 : h v₀ (h v₀ w) = h v₀ w := (hx v₀ _ hs).symm
    exact ⟨⟨_, hs⟩, Subtype.ext ((h v₀).injective h1)⟩

/-- **Counting.** If every element of `G` is a scalar or traceless, then either
only zero is fixed or the fixed dimension times the order of `G` is `dim W`. -/
theorem finrank_fixed_mul_card [CharZero K] [FiniteDimensional K W]
    (G : Subgroup (W ≃ₗ[K] W))
    (hG : ∀ g ∈ G, (∃ c : K, ∀ w, g w = c • w) ∨
      LinearMap.trace K W (g : W →ₗ[K] W) = 0) :
    finrank K (fixed G) = 0 ∨
      finrank K (fixed G) * Nat.card G = finrank K W := by
  by_cases hs : ∃ g ∈ G, ∃ c : K, c ≠ 1 ∧ ∀ w, g w = c • w
  · left
    obtain ⟨g, hg, c, hc, hgc⟩ := hs
    have : fixed G = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      have h1 : (c - 1) • w = 0 := by
        rw [sub_smul, one_smul, ← hgc, hw g hg, sub_self]
      exact (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hc)
    rw [this, finrank_bot]
  by_cases hW : finrank K W = 0
  · left
    exact Nat.le_zero.mp (hW ▸ Submodule.finrank_le _)
  right
  have htr : ∀ g ∈ G, g ≠ 1 → LinearMap.trace K W (g : W →ₗ[K] W) = 0 := by
    intro g hg hne
    refine (hG g hg).resolve_left ?_
    rintro ⟨c, hc⟩
    by_cases h1 : c = 1
    · exact hne (LinearEquiv.ext fun w => by rw [hc, h1, one_smul]; rfl)
    · exact hs ⟨g, hg, c, h1, hc⟩
  have hone : LinearMap.trace K W ((1 : W ≃ₗ[K] W) : W →ₗ[K] W) = finrank K W :=
    LinearMap.trace_id K W
  -- the trace form makes the elements of `G` independent, so `G` is finite
  have hli : LinearIndependent K (fun g : G => ((g : W ≃ₗ[K] W) : W →ₗ[K] W)) := by
    rw [linearIndependent_iff']
    intro s a ha g hgs
    let τ : (W →ₗ[K] W) →ₗ[K] K := (LinearMap.trace K W).comp
      (LinearMap.mulLeft K (((g : W ≃ₗ[K] W)⁻¹ : W ≃ₗ[K] W) : Module.End K W))
    have hτ : ∀ b : G, τ ((b : W ≃ₗ[K] W) : W →ₗ[K] W) =
        LinearMap.trace K W (((g : W ≃ₗ[K] W)⁻¹ * b : W ≃ₗ[K] W) : W →ₗ[K] W) :=
      fun _ => rfl
    have h2 := congrArg τ ha
    rw [map_zero, map_sum, Finset.sum_eq_single_of_mem g hgs, map_smul, hτ,
      inv_mul_cancel, hone, smul_eq_mul] at h2
    · exact (mul_eq_zero.mp h2).resolve_right (Nat.cast_ne_zero.mpr hW)
    · intro b _ hb
      rw [map_smul, hτ, htr _ (G.mul_mem (G.inv_mem g.2) b.2)
        (fun h => hb (Subtype.ext (inv_mul_eq_one.mp h).symm)), smul_zero]
  haveI : Finite G := LinearIndependent.finite_of_isNoetherian hli
  letI : Fintype G := Fintype.ofFinite G
  have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  letI : Invertible (Fintype.card G : K) := invertibleOfNonzero hcard
  let ρ : Representation K G W :=
    { toFun := fun g => ((g : W ≃ₗ[K] W) : W →ₗ[K] W)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hinv : ρ.invariants = fixed G := by
    ext w
    exact ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g g.2⟩
  have ht := ρ.isProj_averageMap.trace
  have hav : LinearMap.trace K W ρ.averageMap = ⅟(Fintype.card G : K) * finrank K W := by
    have : ρ.averageMap = ⅟(Fintype.card G : K) • ∑ g : G, ρ g := by
      simp [Representation.averageMap, GroupAlgebra.average, map_sum]
    rw [this, map_smul, map_sum, Finset.sum_eq_single_of_mem (1 : G) (Finset.mem_univ _)]
    · rw [smul_eq_mul]; congr 1
    · intro b _ hb
      exact htr b b.2 fun h => hb (Subtype.ext h)
  rw [hav, hinv] at ht
  have : (finrank K (fixed G) : K) * (Fintype.card G : K) = finrank K W := by
    rw [← ht, mul_comm, ← mul_assoc, mul_invOf_self, one_mul]
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast this

/-- The two previous results together, for labels in a group `H` of scalar or
traceless maps. -/
theorem finrank_sections_dvd [CharZero K] [FiniteDimensional K W] [Nonempty V]
    (H : Subgroup (W ≃ₗ[K] W))
    (hH : ∀ g ∈ H, (∃ c : K, ∀ w, g w = c • w) ∨
      LinearMap.trace K W (g : W →ₗ[K] W) = 0)
    (hT : ∀ e, T e ∈ H) (hc : Connected src dst) :
    finrank K (sections src dst T) = 0 ∨
      finrank K (sections src dst T) ∣ finrank K W := by
  obtain ⟨G, hGH, ⟨φ⟩⟩ := exists_monodromy H hT hc
  rw [φ.finrank_eq]
  exact (finrank_fixed_mul_card G fun g hg => hH g (hGH hg)).imp_right
    fun h => ⟨_, h.symm⟩

end Monodromy

/-! ### Weyl labels over a finite abelian group -/

section Weyl

variable {A K : Type*} [AddCommGroup A] [Field K]

/-- Shift by `t`, multiply by the character `χ`, scale by `c`. -/
def IsWeyl (T : (A → K) ≃ₗ[K] (A → K)) : Prop :=
  ∃ (c : K) (χ : AddChar A K) (t : A), c ≠ 0 ∧ ∀ x j, T x j = c * χ j * x (j + t)

lemma addChar_ne_zero (χ : AddChar A K) (a : A) : χ a ≠ 0 := by
  intro h
  have h1 : χ (a + -a) = χ a * χ (-a) := χ.map_add_eq_mul a (-a)
  rw [add_neg_cancel, χ.map_zero_eq_one, h, zero_mul] at h1
  exact one_ne_zero h1

variable (A K) in
/-- The Weyl (generalized Pauli) group, with arbitrary nonzero scalars. -/
def weylGroup : Subgroup ((A → K) ≃ₗ[K] (A → K)) where
  carrier := {T | IsWeyl T}
  one_mem' := ⟨1, 1, 0, one_ne_zero, fun x j => by
    rw [AddChar.one_apply, add_zero, one_mul, one_mul]; rfl⟩
  mul_mem' := by
    rintro S T ⟨c, χ, t, hc, hS⟩ ⟨d, ψ, s, hd, hT⟩
    refine ⟨c * d * ψ t, χ * ψ, t + s,
      mul_ne_zero (mul_ne_zero hc hd) (addChar_ne_zero ψ t), fun x j => ?_⟩
    show S (T x) j = _
    rw [hS, hT, ψ.map_add_eq_mul, AddChar.mul_apply, add_assoc]
    ring
  inv_mem' := by
    rintro T ⟨c, χ, t, hc, hT⟩
    refine ⟨c⁻¹ * χ t, χ⁻¹, -t, mul_ne_zero (inv_ne_zero hc) (addChar_ne_zero χ t),
      fun y j => ?_⟩
    obtain ⟨x, rfl⟩ := T.surjective y
    have h1 : (T⁻¹ : (A → K) ≃ₗ[K] (A → K)) (T x) = x := T.symm_apply_apply x
    have h2 : χ j = χ (j + -t) * χ t := by
      rw [← χ.map_add_eq_mul, neg_add_cancel_right]
    have h3 : χ⁻¹ j * χ j = 1 := by
      rw [← AddChar.mul_apply, inv_mul_cancel, AddChar.one_apply]
    rw [h1, hT, neg_add_cancel_right]
    calc x j = (c⁻¹ * c) * (χ⁻¹ j * χ j) * x j := by
          rw [inv_mul_cancel₀ hc, h3, one_mul, one_mul]
      _ = _ := by rw [h2]; ring

variable [Fintype A]

/-- A Weyl operator is a scalar or has trace zero. -/
lemma weyl_scalar_or_traceless {T : (A → K) ≃ₗ[K] (A → K)} (hT : IsWeyl T) :
    (∃ c : K, ∀ x, T x = c • x) ∨
      LinearMap.trace K (A → K) (T : (A → K) →ₗ[K] (A → K)) = 0 := by
  classical
  obtain ⟨c, χ, t, _, h⟩ := hT
  have htr : LinearMap.trace K (A → K) (T : (A → K) →ₗ[K] (A → K)) =
      ∑ j, c * χ j * (Pi.single j 1 : A → K) (j + t) := by
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K A), Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    exact h _ _
  by_cases ht : t = 0
  · by_cases hχ : χ = 1
    · left
      exact ⟨c, fun x => funext fun j => by
        rw [h, ht, hχ, AddChar.one_apply, add_zero, mul_one]; rfl⟩
    · right
      rw [htr]
      have h1 : ∀ j, c * χ j * (Pi.single j 1 : A → K) (j + t) = c * χ j := fun j => by
        rw [ht, add_zero, Pi.single_eq_same, mul_one]
      rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, AddChar.sum_eq_zero_of_ne_one hχ, mul_zero]
  · right
    rw [htr]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.single_eq_of_ne (fun h => ht (add_right_eq_self.mp h)), mul_zero]

/-- **Weyl transport on any connected graph.** The section space is zero or its
dimension divides the order of `A`. For `A = (ℤ/2)ⁿ` it is `0` or a power of 2. -/
theorem finrank_sections_weyl [CharZero K] {V E : Type*} [Nonempty V]
    {src dst : E → V} {T : E → (A → K) ≃ₗ[K] (A → K)}
    (hT : ∀ e, IsWeyl (T e)) (hc : Connected src dst) :
    finrank K (sections src dst T) = 0 ∨
      finrank K (sections src dst T) ∣ Fintype.card A := by
  have := finrank_sections_dvd (weylGroup A K)
    (fun g hg => weyl_scalar_or_traceless hg) hT hc
  rwa [finrank_fintype_fun_eq_card] at this

end Weyl

end StabilizerBalance
end ConnectionLaplacian
