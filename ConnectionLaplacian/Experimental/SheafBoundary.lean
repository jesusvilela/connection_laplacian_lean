import ConnectionLaplacian.Experimental.SchurTower
import ConnectionLaplacian.Experimental.ArbitraryFiberIncidence
import ConnectionLaplacian.Experimental.OrientedGraphBridge
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Real.StarOrdered
import Mathlib.Logic.Relation

/-!
# Boundary reduction for a cellular sheaf with arbitrary stalks

The base is any finite directed multigraph (loops and parallel edges allowed).
Every vertex `v` has its own real stalk of any finite dimension, every edge its
own stalk, and every edge two restriction maps. Nothing is assumed to commute,
and stalks at different vertices may have different dimensions.

* `ker_laplacian_iff`: the kernel of the sheaf Laplacian is exactly the space
  of global sections;
* `sheafSchur_kernel_dim`: reducing to a boundary keeps its dimension, as soon
  as the restriction maps are injective and the boundary meets every component;
* `section_eq_extend`: each global section is rebuilt exactly, and uniquely,
  from its boundary values;
* `sheafSchur_reframe`: an independent invertible frame at every vertex changes
  the reduced operator by the boundary frames only. Interior frames cancel;
* `halfOrientedGram_eq_laplacian`: half the oriented incidence Gram matrix is
  the original ℤ/2 connection Laplacian. This closes the target
  `ConnGraph.halfOrientedGramEqualsLaplacian` left open in
  `OrientedGraphBridge.lean`;
* `half_toSheaf_laplacian`: hence that Laplacian is half the Laplacian of one
  of these sheaves.

Cellular sheaf Laplacians are due to Hansen and Ghrist; no novelty is claimed.
The base is a graph: nothing here is about smooth manifolds.
-/

namespace ConnectionLaplacian

open Matrix BigOperators FiniteDimensional

/-- A cellular sheaf of finite-dimensional real spaces over a finite directed
multigraph, in coordinates. -/
structure FiberSheaf (V E : Type*) where
  F : V → Type*
  H : E → Type*
  [fintypeF : ∀ v, Fintype (F v)]
  [deceqF : ∀ v, DecidableEq (F v)]
  [fintypeH : ∀ e, Fintype (H e)]
  [deceqH : ∀ e, DecidableEq (H e)]
  src : E → V
  dst : E → V
  resSrc : ∀ e, Matrix (H e) (F (src e)) ℝ
  resDst : ∀ e, Matrix (H e) (F (dst e)) ℝ

attribute [instance] FiberSheaf.fintypeF FiberSheaf.deceqF
  FiberSheaf.fintypeH FiberSheaf.deceqH

namespace FiberSheaf

open SchurTower

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (S : FiberSheaf V E)

/-- The total space: a vertex together with a fibre coordinate. -/
abbrev Total := Σ v, S.F v

/-- The value of a field over one vertex. -/
def at' (x : S.Total → ℝ) (v : V) : S.F v → ℝ := fun i => x ⟨v, i⟩

/-- A global section agrees along every edge after restriction. -/
def IsSection (x : S.Total → ℝ) : Prop :=
  ∀ e, S.resSrc e *ᵥ S.at' x (S.src e) = S.resDst e *ᵥ S.at' x (S.dst e)

/-- The coboundary: the failure to be a section, edge by edge. -/
noncomputable def coboundaryLin : (S.Total → ℝ) →ₗ[ℝ] ((Σ e, S.H e) → ℝ) where
  toFun x := fun eh => (S.resSrc eh.1 *ᵥ S.at' x (S.src eh.1)) eh.2 -
    (S.resDst eh.1 *ᵥ S.at' x (S.dst eh.1)) eh.2
  map_add' x y := by
    funext eh
    have h (v) : S.at' (x + y) v = S.at' x v + S.at' y v := rfl
    simp only [h, mulVec_add, Pi.add_apply]; ring
  map_smul' c x := by
    funext eh
    have h (v) : S.at' (c • x) v = c • S.at' x v := rfl
    simp only [h, mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The coboundary as a matrix. -/
noncomputable def coboundary : Matrix (Σ e, S.H e) S.Total ℝ :=
  LinearMap.toMatrix' S.coboundaryLin

lemma coboundary_mulVec (x : S.Total → ℝ) :
    S.coboundary *ᵥ x = S.coboundaryLin x := by
  rw [coboundary, ← toLin'_apply, toLin'_toMatrix']

/-- The sheaf Laplacian. -/
noncomputable def laplacian : Matrix S.Total S.Total ℝ :=
  S.coboundaryᵀ * S.coboundary

theorem laplacian_posSemidef : S.laplacian.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self S.coboundary
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- **Kernel = global sections.** -/
theorem ker_laplacian_iff (x : S.Total → ℝ) :
    S.laplacian *ᵥ x = 0 ↔ S.IsSection x := by
  have h := conjTranspose_mul_self_mulVec_eq_zero S.coboundary x
  rw [conjTranspose_eq_transpose_of_trivial] at h
  rw [laplacian, h, coboundary_mulVec]
  constructor
  · intro hx e
    funext i
    exact sub_eq_zero.mp (congrFun hx ⟨e, i⟩)
  · intro hx
    funext ⟨e, i⟩
    exact sub_eq_zero.mpr (congrFun (hx e) i)

/-- The space of global sections. -/
noncomputable def sections : Submodule ℝ (S.Total → ℝ) :=
  LinearMap.ker S.coboundaryLin

lemma mem_sections_iff (x : S.Total → ℝ) : x ∈ S.sections ↔ S.IsSection x := by
  rw [← S.ker_laplacian_iff, sections, LinearMap.mem_ker, ← coboundary_mulVec]
  have h := conjTranspose_mul_self_mulVec_eq_zero S.coboundary x
  rw [conjTranspose_eq_transpose_of_trivial] at h
  rw [laplacian, h]

/-! ### Reduction to a boundary -/

/-- Every restriction map is injective. In a vector bundle with connection
this is automatic, since transports are invertible. -/
def InjectiveRestrictions : Prop :=
  ∀ e, Function.Injective (S.resSrc e).mulVec ∧
    Function.Injective (S.resDst e).mulVec

/-- The boundary meets every connected component of the base. -/
def BoundaryMeets (p : V → Prop) : Prop :=
  ∀ v, ∃ b, p b ∧ EqvGen (fun u w => ∃ e, S.src e = u ∧ S.dst e = w) v b

variable {S}

lemma IsSection.zero_iff {x : S.Total → ℝ} (hx : S.IsSection x)
    (hS : S.InjectiveRestrictions) {u v : V}
    (h : EqvGen (fun u w => ∃ e, S.src e = u ∧ S.dst e = w) u v) :
    S.at' x u = 0 ↔ S.at' x v = 0 := by
  induction h with
  | rel a b h =>
    obtain ⟨e, rfl, rfl⟩ := h
    constructor
    · intro h0
      apply (hS e).2
      rw [← hx e, h0, mulVec_zero, mulVec_zero]
    · intro h0
      apply (hS e).1
      rw [hx e, h0, mulVec_zero, mulVec_zero]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- A section is determined by its values on the boundary. -/
theorem section_determined (hS : S.InjectiveRestrictions) {p : V → Prop}
    (hp : S.BoundaryMeets p) (x : S.Total → ℝ) (hx : S.laplacian *ᵥ x = 0)
    (hb : ∀ a : S.Total, p a.1 → x a = 0) : x = 0 := by
  rw [S.ker_laplacian_iff] at hx
  funext ⟨v, i⟩
  obtain ⟨b, hpb, h⟩ := hp v
  exact congrFun ((hx.zero_iff hS h).mpr (funext fun j => hb ⟨b, j⟩ hpb)) i

variable (S) (p : V → Prop) [DecidablePred p]

/-- The reduced operator, acting on the fibres over the boundary. -/
noncomputable def sheafSchur :=
  boundarySchur S.laplacian (fun a : S.Total => p a.1)

variable {S p}

theorem isUnit_interior (hS : S.InjectiveRestrictions) (hp : S.BoundaryMeets p) :
    IsUnit (interior S.laplacian (fun a : S.Total => p a.1)).det :=
  isUnit_det_interior_of_determined S.laplacian_posSemidef
    (section_determined hS hp)

/-- **Main theorem.** The reduced operator has as many zero modes as the sheaf
has independent global sections. -/
theorem sheafSchur_kernel_dim (hS : S.InjectiveRestrictions)
    (hp : S.BoundaryMeets p) :
    finrank ℝ (LinearMap.ker (toLin' (S.sheafSchur p))) =
      finrank ℝ S.sections := by
  rw [sheafSchur, finrank_ker_boundarySchur S.laplacian_posSemidef
    (section_determined hS hp)]
  congr 2
  all_goals
    first
    | rfl
    | (ext x
       rw [LinearMap.mem_ker, toLin'_apply, S.ker_laplacian_iff, S.mem_sections_iff])

/-- **Reconstruction.** A global section equals the field rebuilt from its
boundary values alone. -/
theorem section_eq_extend (hS : S.InjectiveRestrictions) (hp : S.BoundaryMeets p)
    {x : S.Total → ℝ} (hx : S.IsSection x) :
    x = extend S.laplacian (fun a : S.Total => p a.1) (fun a => x a) :=
  eq_extend_of_interior (isUnit_interior hS hp)
    (fun a _ => by rw [(S.ker_laplacian_iff x).mpr hx]; rfl)

/-- Boundary data extends to a global section iff the reduced operator kills
it, and the extension is then the reconstruction. -/
theorem isSection_extend_iff (hS : S.InjectiveRestrictions)
    (hp : S.BoundaryMeets p) (y : {a : S.Total // p a.1} → ℝ) :
    S.IsSection (extend S.laplacian (fun a : S.Total => p a.1) y) ↔
      S.sheafSchur p *ᵥ y = 0 := by
  rw [← S.ker_laplacian_iff, mulVec_extend_bulk (isUnit_interior hS hp)]
  constructor
  · intro h; funext a
    simpa [sheafSchur] using congrFun h a.1
  · intro h
    rw [sheafSchur] at h
    funext a; by_cases ha : p a.1 <;> simp [glue, ha, h]

/-! ### Independent frames at every vertex -/

variable (S)

/-- Change the frame in each stalk by `g v`: a field `x` becomes `g v *ᵥ x v`,
so restriction maps are composed with `(g v)⁻¹`. -/
noncomputable def reframe (g : ∀ v, Matrix (S.F v) (S.F v) ℝ) : FiberSheaf V E where
  F := S.F
  H := S.H
  src := S.src
  dst := S.dst
  resSrc e := S.resSrc e * (g (S.src e))⁻¹
  resDst e := S.resDst e * (g (S.dst e))⁻¹

private lemma blockDiagonal'_mulVec_at (g : ∀ v, Matrix (S.F v) (S.F v) ℝ)
    (x : S.Total → ℝ) (v : V) :
    S.at' (blockDiagonal' g *ᵥ x) v = g v *ᵥ S.at' x v := by
  funext i
  show ∑ a : S.Total, blockDiagonal' g ⟨v, i⟩ a * x a = ∑ j, g v i j * x ⟨v, j⟩
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    exact Finset.sum_eq_zero fun j _ => by
      rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hw), zero_mul]
  · intro h; exact absurd (Finset.mem_univ v) h

/-- The Laplacian in the new frames is congruent to the old one. -/
theorem laplacian_reframe (g : ∀ v, Matrix (S.F v) (S.F v) ℝ) :
    (S.reframe g).laplacian =
      (blockDiagonal' fun v => (g v)⁻¹)ᵀ * S.laplacian *
        (blockDiagonal' fun v => (g v)⁻¹) := by
  have h : (S.reframe g).coboundary =
      S.coboundary * blockDiagonal' fun v => (g v)⁻¹ := by
    apply toLin'.injective
    apply LinearMap.ext
    intro x
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec]
    erw [(S.reframe g).coboundary_mulVec x]
    rw [S.coboundary_mulVec]
    funext ⟨e, i⟩
    show ((S.resSrc e * (g (S.src e))⁻¹) *ᵥ S.at' x (S.src e)) i -
        ((S.resDst e * (g (S.dst e))⁻¹) *ᵥ S.at' x (S.dst e)) i =
      (S.resSrc e *ᵥ S.at' (_ *ᵥ x) (S.src e)) i -
        (S.resDst e *ᵥ S.at' (_ *ᵥ x) (S.dst e)) i
    rw [S.blockDiagonal'_mulVec_at, S.blockDiagonal'_mulVec_at, mulVec_mulVec,
      mulVec_mulVec]
  unfold laplacian
  erw [h]
  rw [transpose_mul]
  simp only [Matrix.mul_assoc]

/-- The frames over the boundary only. -/
noncomputable def boundaryFrame (g : ∀ v, Matrix (S.F v) (S.F v) ℝ)
    (p : V → Prop) :
    Matrix {a : S.Total // p a.1} {a : S.Total // p a.1} ℝ :=
  (blockDiagonal' fun v => (g v)⁻¹)ᵀ.toBlock (fun a : S.Total => p a.1)
    (fun a : S.Total => p a.1)

/-- **Frame covariance of the reduced operator.** With an arbitrary invertible
frame at every vertex, the reduced operator changes by the boundary frames
only; every interior frame cancels. -/
theorem sheafSchur_reframe (g : ∀ v, Matrix (S.F v) (S.F v) ℝ)
    (hg : ∀ v, IsUnit (g v).det) :
    (S.reframe g).sheafSchur p =
      S.boundaryFrame g p * S.sheafSchur p * (S.boundaryFrame g p)ᵀ := by
  set Q : Matrix S.Total S.Total ℝ := blockDiagonal' fun v => (g v)⁻¹ with hQ
  have split : RespectsSplit (fun a : S.Total => p a.1) Qᵀ := by
    rintro ⟨u, i⟩ ⟨v, j⟩ h
    rw [transpose_apply, hQ, blockDiagonal'_apply_ne]
    rintro rfl; exact h Iff.rfl
  have hunit : IsUnit (interior Qᵀ (fun a : S.Total => p a.1)).det := by
    rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit, ← coe_mulVecLin,
      ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    rw [mulVecLin_apply] at hw
    let x : S.Total → ℝ := glue (fun a : S.Total => p a.1) 0 w
    have hx : Qᵀ *ᵥ x = 0 := by
      funext a
      rw [mulVec_glue]
      by_cases ha : p a.1
      · rw [Finset.sum_eq_zero (fun _ _ => by simp), zero_add]
        exact Finset.sum_eq_zero fun u _ => by
          rw [split a u (fun h => u.2 (h.mp ha)), zero_mul]
      · have := congrFun hw ⟨a, ha⟩
        simpa using this
    have hinv : (blockDiagonal' g)ᵀ * Qᵀ = 1 := by
      rw [← transpose_mul, hQ, ← blockDiagonal'_mul]
      have : (fun v => (g v)⁻¹ * g v) = fun v => (1 : Matrix (S.F v) (S.F v) ℝ) :=
        funext fun v => nonsing_inv_mul _ (hg v)
      rw [this]
      exact (congrArg transpose blockDiagonal'_one).trans transpose_one
    have hx0 : x = 0 := by
      have h : (blockDiagonal' g)ᵀ *ᵥ (Qᵀ *ᵥ x) = 0 := by rw [hx, mulVec_zero]
      rwa [mulVec_mulVec, hinv, one_mulVec] at h
    funext a
    have := congrFun hx0 a.1
    simpa [x] using this
  have h := boundarySchur_congr_frame (M := S.laplacian) Qᵀ split hunit
  rw [transpose_transpose, ← S.laplacian_reframe g] at h
  exact h

end FiberSheaf

/-! ### The original ℤ/2 connection Laplacian is one of these -/

namespace ConnGraph

variable (G : ConnGraph)

/-- The ℤ/2 connection of a `ConnGraph`, as a sheaf over its directed
adjacencies: identity at the source, sheet transport at the target. -/
noncomputable def toSheaf (mobius : Bool) : FiberSheaf G.V G.OrientedAdjacency where
  F _ := Fin 2
  H _ := Fin 2
  src := G.orientedSource
  dst := G.orientedTarget
  resSrc _ := 1
  resDst e := G.orientedTransport mobius e

private lemma sum_oriented (f : G.V → G.V → ℝ) :
    ∑ e : G.OrientedAdjacency, f (G.orientedSource e) (G.orientedTarget e) =
      ∑ a : G.V, ∑ b : G.V, if G.graph.Adj a b then f a b else 0 := by
  classical
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun uv h => ⟨uv, (Finset.mem_filter.mp h).2⟩)
    (fun e _ => e.1) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl

private lemma orientedTransport_eq (mobius : Bool) (e : G.OrientedAdjacency) :
    G.orientedTransport mobius e =
      G.adjacencyMatrix mobius (G.orientedSource e) (G.orientedTarget e) := by
  show _ = dite _ _ _
  rw [dif_pos (show G.graph.Adj (G.orientedSource e) (G.orientedTarget e) from e.2)]
  rfl

private lemma adjacency_orth {mobius : Bool} {a b : G.V} (h : G.graph.Adj a b)
    (i j : Fin 2) :
    ∑ k, G.adjacencyMatrix mobius a b k i * G.adjacencyMatrix mobius a b k j =
      if i = j then 1 else 0 := by
  unfold adjacencyMatrix edgeMatrix
  rw [dif_pos h]
  split_ifs <;> fin_cases i <;> fin_cases j <;>
    simp_all [σx, I₂, Fin.sum_univ_two]

private lemma adjacency_transpose (mobius : Bool) (a b : G.V) (i j : Fin 2) :
    G.adjacencyMatrix mobius a b i j = G.adjacencyMatrix mobius b a j i := by
  by_cases hab : a = b
  · subst hab
    have hna : ¬ G.graph.Adj a a := SimpleGraph.irrefl _
    unfold adjacencyMatrix; rw [dif_neg hna]; rfl
  · have h := (G.laplacian_symmetric mobius).apply (a, i) (b, j)
    simp only [laplacian, laplacianBlock, degreeBlockMatrix, Matrix.sub_apply,
      if_neg hab, if_neg (Ne.symm hab), Matrix.zero_apply, zero_sub, neg_inj] at h
    exact h.symm

private lemma sum_adj (u : G.V) :
    (∑ b : G.V, if G.graph.Adj u b then (1 : ℝ) else 0) = G.degree u := by
  rw [Finset.sum_boole]
  unfold degree
  congr 2
  ext b; simp

/-- **Closed target.** With both orientations of every edge counted, half the
incidence Gram matrix is the paper's connection Laplacian, in both modes. -/
theorem halfOrientedGram_eq_laplacian (mobius : Bool) :
    G.halfOrientedGramEqualsLaplacian mobius := by
  classical
  unfold halfOrientedGramEqualsLaplacian
  ext ⟨u, i⟩ ⟨v, j⟩
  let A := G.adjacencyMatrix mobius
  -- `δ w a` is the indicator of `w = a`.
  let δ : G.V → G.V → ℝ := fun w a => if w = a then 1 else 0
  let ε : Fin 2 → Fin 2 → ℝ := fun k l => if k = l then 1 else 0
  let row : G.V → G.V → Fin 2 → G.V → Fin 2 → ℝ := fun a b k w l =>
    δ w a * ε k l - δ w b * A a b k l
  have h1 : ((G.orientedIncidence mobius)ᵀ * G.orientedIncidence mobius) (u, i) (v, j) =
      ∑ a : G.V, ∑ b : G.V, if G.graph.Adj a b then
        ∑ k, row a b k u i * row a b k v j else 0 := by
    rw [← G.sum_oriented (fun a b => ∑ k, row a b k u i * row a b k v j),
      mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
    have hr : ∀ (w : G.V) (l : Fin 2), G.orientedIncidence mobius (e, k) (w, l) =
        row (G.orientedSource e) (G.orientedTarget e) k w l := by
      intro w l
      show (if w = G.orientedSource e then (if k = l then (1 : ℝ) else 0) else 0) -
        (if w = G.orientedTarget e then G.orientedTransport mobius e k l else 0) = _
      rw [G.orientedTransport_eq]
      simp only [row, δ, ε, A]
      split_ifs <;> ring
    rw [transpose_apply, hr, hr]
  have hA0 : ∀ a b, ¬ G.graph.Adj a b → ∀ k l, A a b k l = 0 := by
    intro a b h k l
    show G.adjacencyMatrix mobius a b k l = 0
    unfold adjacencyMatrix; rw [dif_neg h]; rfl
  have h2 : ∀ a b, (if G.graph.Adj a b then
        ∑ k, row a b k u i * row a b k v j else 0) =
      δ u a * (δ v a * (ε i j * if G.graph.Adj a b then 1 else 0))
        - δ u a * (δ v b * A a b i j) - δ v a * (δ u b * A a b j i)
        + δ u b * (δ v b * (ε i j * if G.graph.Adj a b then 1 else 0)) := by
    intro a b
    by_cases h : G.graph.Adj a b
    · have ho : ∑ k, A a b k i * A a b k j = ε i j :=
        G.adjacency_orth (mobius := mobius) h i j
      have he : ∀ f : Fin 2 → ℝ, ∀ l, ∑ k, ε k l * f k = f l := by
        intro f l; simp [ε]
      have hee : ∑ k, ε k i * ε k j = ε i j := he (fun k => ε k j) i
      have hi := he (fun k => A a b k j) i
      have hj := he (fun k => A a b k i) j
      rw [if_pos h, if_pos h]
      rw [Fin.sum_univ_two] at ho hee hi hj ⊢
      simp only [row]
      linear_combination (δ u b * δ v b) * ho + (δ u a * δ v a) * hee
        - (δ u a * δ v b) * hi - (δ v a * δ u b) * hj
    · rw [if_neg h, if_neg h, hA0 a b h, hA0 a b h]; ring
  have pick : ∀ (w : G.V) (f : G.V → ℝ), ∑ a, δ w a * f a = f w := by
    intro w f; simp [δ]
  have hsum : (∑ a : G.V, ∑ b : G.V, if G.graph.Adj a b then
        ∑ k, row a b k u i * row a b k v j else 0) =
      2 * (δ v u * (ε i j * (G.degree u : ℝ)) - A u v i j) := by
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have t1 : ∑ a : G.V, ∑ b : G.V,
        δ u a * (δ v a * (ε i j * if G.graph.Adj a b then (1 : ℝ) else 0)) =
        δ v u * (ε i j * (G.degree u : ℝ)) := by
      simp only [← Finset.mul_sum]
      rw [pick u (fun a => δ v a * (ε i j *
        ∑ b, if G.graph.Adj a b then (1 : ℝ) else 0)), G.sum_adj]
    have t2 : ∑ a : G.V, ∑ b : G.V, δ u a * (δ v b * A a b i j) = A u v i j := by
      simp only [← Finset.mul_sum]
      rw [pick u (fun a => ∑ b, δ v b * A a b i j), pick v (fun b => A u b i j)]
    have t3 : ∑ a : G.V, ∑ b : G.V, δ v a * (δ u b * A a b j i) = A u v i j := by
      simp only [← Finset.mul_sum]
      rw [pick v (fun a => ∑ b, δ u b * A a b j i), pick u (fun b => A v b j i)]
      exact (G.adjacency_transpose mobius u v i j).symm
    have t4 : ∑ a : G.V, ∑ b : G.V,
        δ u b * (δ v b * (ε i j * if G.graph.Adj a b then (1 : ℝ) else 0)) =
        δ v u * (ε i j * (G.degree u : ℝ)) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      rw [pick u (fun b => δ v b * (ε i j *
        ∑ a, if G.graph.Adj a b then (1 : ℝ) else 0))]
      simp only [G.graph.adj_comm _ u]
      rw [G.sum_adj]
    rw [t1, t2, t3, t4]; ring
  rw [smul_apply, smul_eq_mul, h1, hsum]
  show _ = (G.degreeBlockMatrix - G.adjacencyMatrix mobius) u v i j
  rw [Matrix.sub_apply, Matrix.sub_apply]
  have hd : G.degreeBlockMatrix u v i j = δ v u * (ε i j * (G.degree u : ℝ)) := by
    unfold degreeBlockMatrix
    by_cases huv : u = v
    · subst huv
      simp only [if_true, δ, ε, one_mul, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp [I₂]
    · rw [if_neg huv]; simp [δ, Ne.symm huv]
  rw [hd]; ring

/-- Entries of the sheaf coboundary of `toSheaf` are those of the oriented
incidence matrix. -/
lemma toSheaf_coboundary_apply (mobius : Bool) (e : G.OrientedAdjacency)
    (k : Fin 2) (v : G.V) (l : Fin 2) :
    (G.toSheaf mobius).coboundary ⟨e, k⟩ ⟨v, l⟩ =
      G.orientedIncidence mobius (e, k) (v, l) := by
  have hs : (G.toSheaf mobius).at' (Pi.single ⟨v, l⟩ 1) (G.orientedSource e) =
      fun i => if v = G.orientedSource e then (if i = l then 1 else 0) else 0 := by
    funext i
    show (Pi.single (⟨v, l⟩ : (G.toSheaf mobius).Total) (1 : ℝ) :
      (G.toSheaf mobius).Total → ℝ) ⟨G.orientedSource e, i⟩ = _
    rw [Pi.single_apply]
    by_cases h : v = G.orientedSource e
    · subst h; simp
    · rw [if_neg h, if_neg]; intro h'; exact h (congrArg Sigma.fst h').symm
  have ht : (G.toSheaf mobius).at' (Pi.single ⟨v, l⟩ 1) (G.orientedTarget e) =
      fun i => if v = G.orientedTarget e then (if i = l then 1 else 0) else 0 := by
    funext i
    show (Pi.single (⟨v, l⟩ : (G.toSheaf mobius).Total) (1 : ℝ) :
      (G.toSheaf mobius).Total → ℝ) ⟨G.orientedTarget e, i⟩ = _
    rw [Pi.single_apply]
    by_cases h : v = G.orientedTarget e
    · subst h; simp
    · rw [if_neg h, if_neg]; intro h'; exact h (congrArg Sigma.fst h').symm
  have hc : (G.toSheaf mobius).coboundary ⟨e, k⟩ ⟨v, l⟩ =
      (G.toSheaf mobius).coboundaryLin (Pi.single ⟨v, l⟩ 1) ⟨e, k⟩ := by
    unfold FiberSheaf.coboundary
    rw [LinearMap.toMatrix'_apply]
    refine congrArg (fun z => (G.toSheaf mobius).coboundaryLin z ⟨e, k⟩) ?_
    funext a
    rw [Pi.single_apply]
  rw [hc]
  show ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      (G.toSheaf mobius).at' (Pi.single ⟨v, l⟩ 1) (G.orientedSource e)) k -
    (G.orientedTransport mobius e *ᵥ
      (G.toSheaf mobius).at' (Pi.single ⟨v, l⟩ 1) (G.orientedTarget e)) k =
    (if v = G.orientedSource e then (if k = l then (1 : ℝ) else 0) else 0) -
      (if v = G.orientedTarget e then G.orientedTransport mobius e k l else 0)
  rw [hs, ht, one_mulVec]
  congr 1
  by_cases h : v = G.orientedTarget e <;> simp [h, mulVec, dotProduct]

/-- **The finished ℤ/2 theory sits inside the sheaf theory.** The connection
Laplacian is half the Laplacian of `toSheaf`, in both modes. -/
theorem half_toSheaf_laplacian (mobius : Bool) (u v : G.V) (i j : Fin 2) :
    (1 / 2 : ℝ) * (G.toSheaf mobius).laplacian ⟨u, i⟩ ⟨v, j⟩ =
      G.laplacian mobius (u, i) (v, j) := by
  have h := congrFun (congrFun (G.halfOrientedGram_eq_laplacian mobius) (u, i)) (v, j)
  rw [← h, smul_apply, smul_eq_mul]
  congr 1
  show ((G.toSheaf mobius).coboundaryᵀ * (G.toSheaf mobius).coboundary) ⟨u, i⟩ ⟨v, j⟩ = _
  rw [mul_apply, mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
  rw [transpose_apply, transpose_apply, toSheaf_coboundary_apply,
    toSheaf_coboundary_apply]

end ConnGraph
end ConnectionLaplacian
