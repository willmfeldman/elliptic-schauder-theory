/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Harmonic.Graph.Geometry
public import BasicElliptic.Holder.Algebra
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Flattening the region above a graph

Let `e` be a unit vector and `γ : E → ℝ`. The flattening map and its inverse are
`flatten e γ x = x - γ (proj e x) • e` (`Ψ`) and `unflatten e γ y = y + γ (proj e y) • e` (`Φ`).
They are vertical shears, so `proj e` is unchanged and `⟪flatten e γ x, e⟫ = height e γ x`.

* `BasicElliptic.Graph.flatten_unflatten`, `BasicElliptic.Graph.unflatten_flatten`,
  `BasicElliptic.Graph.flattenEquiv`, `BasicElliptic.Graph.flattenHomeomorph`: inverse
  bijections, homeomorphisms when `γ` is continuous.
* `BasicElliptic.Graph.lipschitzWith_flatten`, `BasicElliptic.Graph.lipschitzWith_unflatten`:
  both are `(1 + L)`-Lipschitz when `‖fderiv ℝ γ‖ ≤ L`.
* `BasicElliptic.Graph.image_flatten_supergraph`, `image_flatten_closure_supergraph`,
  `image_flatten_graph` (and the `unflatten` and preimage forms): the supergraph, its closure
  and the graph go to `openHalfSpace e`, `halfSpace e`, `flatPart e`.
* `BasicElliptic.Graph.hasFDerivAt_flatten`, `hasFDerivAt_unflatten`: the derivatives
  `flattenDeriv e γ x = 1 - (Dγ(Px) ∘ P).smulRight e` and
  `unflattenDeriv e γ y = 1 + (Dγ(Py) ∘ P).smulRight e`; they are mutually inverse when the
  base points have the same projection (`flattenDeriv_comp_unflattenDeriv`, …), have norm
  `≤ 1 + L`, determinant `1` (`det_flattenDeriv`, `det_unflattenDeriv`) and are `α`-Hölder
  with constant `Mγ` (`holderWith_flattenDeriv`, `holderWith_unflattenDeriv`).
* `BasicElliptic.Graph.measurePreserving_flatten`, `measurePreserving_unflatten`,
  `setIntegral_image_unflatten`, `setIntegral_image_flatten`: change of variables with
  Jacobian `1`, for any additive Haar measure.
* Ball containments for localization: `image_unflatten_closedBall_subset`,
  `ball_subset_image_flatten_ball`, and variants.

## Proof

Everything is a direct computation. The derivative `flattenDeriv e γ x` is the transvection
`v ↦ v + f v • e` with `f = -(Dγ(Px) ∘ P)` and `f e = 0`, so its determinant is `1`
(`LinearMap.transvection.det`). Measure preservation follows from the change-of-variables
formula `lintegral_abs_det_fderiv_eq_addHaar_image`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §6.2.
-/

open Metric Set MeasureTheory
open scoped RealInnerProductSpace NNReal

@[expose] public noncomputable section

namespace BasicElliptic.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The maps -/

/-- The flattening map `Ψ x = x - γ (proj e x) • e`. -/
def flatten (e : E) (γ : E → ℝ) (x : E) : E := x - γ (proj e x) • e

/-- The unflattening map `Φ y = y + γ (proj e y) • e`. -/
def unflatten (e : E) (γ : E → ℝ) (y : E) : E := y + γ (proj e y) • e

variable {e : E} {γ : E → ℝ}

/-- `flatten` is a vertical translate. -/
theorem flatten_eq_add_smul (x : E) : flatten e γ x = x + (-γ (proj e x)) • e := by
  rw [flatten, neg_smul, sub_eq_add_neg]

/-- `flatten` preserves the projection onto `e^⊥`. -/
@[simp]
theorem proj_flatten (he : ‖e‖ = 1) (x : E) : proj e (flatten e γ x) = proj e x := by
  rw [flatten_eq_add_smul, proj_add_smul he]

/-- `unflatten` preserves the projection onto `e^⊥`. -/
@[simp]
theorem proj_unflatten (he : ‖e‖ = 1) (y : E) : proj e (unflatten e γ y) = proj e y := by
  rw [unflatten, proj_add_smul he]

/-- `unflatten` is a left inverse of `flatten`. -/
@[simp]
theorem unflatten_flatten (he : ‖e‖ = 1) (x : E) : unflatten e γ (flatten e γ x) = x := by
  rw [unflatten, proj_flatten he, flatten, sub_add_cancel]

/-- `flatten` is a left inverse of `unflatten`. -/
@[simp]
theorem flatten_unflatten (he : ‖e‖ = 1) (y : E) : flatten e γ (unflatten e γ y) = y := by
  rw [flatten, proj_unflatten he, unflatten, add_sub_cancel_right]

/-- `flatten` and `unflatten` as mutually inverse bijections. -/
def flattenEquiv (he : ‖e‖ = 1) (γ : E → ℝ) : E ≃ E where
  toFun := flatten e γ
  invFun := unflatten e γ
  left_inv := unflatten_flatten he
  right_inv := flatten_unflatten he

/-- The forward map of `flattenEquiv` is `flatten`. -/
@[simp]
theorem coe_flattenEquiv (he : ‖e‖ = 1) : ⇑(flattenEquiv he γ) = flatten e γ := rfl

/-- The inverse map of `flattenEquiv` is `unflatten`. -/
@[simp]
theorem coe_flattenEquiv_symm (he : ‖e‖ = 1) :
    ⇑(flattenEquiv he γ).symm = unflatten e γ := rfl

/-- `flatten` is bijective. -/
theorem bijective_flatten (he : ‖e‖ = 1) : Function.Bijective (flatten e γ) :=
  (flattenEquiv he γ).bijective

/-- `unflatten` is bijective. -/
theorem bijective_unflatten (he : ‖e‖ = 1) : Function.Bijective (unflatten e γ) :=
  (flattenEquiv he γ).symm.bijective

/-- The image under `flatten` is the preimage under `unflatten`. -/
theorem image_flatten_eq_preimage (he : ‖e‖ = 1) (s : Set E) :
    flatten e γ '' s = unflatten e γ ⁻¹' s :=
  (flattenEquiv he γ).image_eq_preimage_symm s

/-- The image under `unflatten` is the preimage under `flatten`. -/
theorem image_unflatten_eq_preimage (he : ‖e‖ = 1) (s : Set E) :
    unflatten e γ '' s = flatten e γ ⁻¹' s :=
  (flattenEquiv he γ).symm.image_eq_preimage_symm s

/-- `flatten` is continuous when `γ` is. -/
theorem continuous_flatten (hγ : Continuous γ) : Continuous (flatten e γ) :=
  continuous_id.sub ((hγ.comp (continuous_proj e)).smul continuous_const)

/-- `unflatten` is continuous when `γ` is. -/
theorem continuous_unflatten (hγ : Continuous γ) : Continuous (unflatten e γ) :=
  continuous_id.add ((hγ.comp (continuous_proj e)).smul continuous_const)

/-- `flatten` as a homeomorphism, for continuous `γ`. -/
def flattenHomeomorph (he : ‖e‖ = 1) (hγ : Continuous γ) : E ≃ₜ E where
  toEquiv := flattenEquiv he γ
  continuous_toFun := continuous_flatten hγ
  continuous_invFun := continuous_unflatten hγ

/-- The forward map of `flattenHomeomorph` is `flatten`. -/
@[simp]
theorem coe_flattenHomeomorph (he : ‖e‖ = 1) (hγ : Continuous γ) :
    ⇑(flattenHomeomorph he hγ) = flatten e γ := rfl

/-- The inverse map of `flattenHomeomorph` is `unflatten`. -/
@[simp]
theorem coe_flattenHomeomorph_symm (he : ‖e‖ = 1) (hγ : Continuous γ) :
    ⇑(flattenHomeomorph he hγ).symm = unflatten e γ := rfl

/-- `flatten` is `C^n` when `γ` is. -/
theorem contDiff_flatten {n : WithTop ℕ∞} (hγ : ContDiff ℝ n γ) : ContDiff ℝ n (flatten e γ) := by
  have hP : ContDiff ℝ n (proj e) := funext (projL_apply e) ▸ (projL e).contDiff
  exact contDiff_id.sub ((hγ.comp hP).smul contDiff_const)

/-- `unflatten` is `C^n` when `γ` is. -/
theorem contDiff_unflatten {n : WithTop ℕ∞} (hγ : ContDiff ℝ n γ) :
    ContDiff ℝ n (unflatten e γ) := by
  have hP : ContDiff ℝ n (proj e) := funext (projL_apply e) ▸ (projL e).contDiff
  exact contDiff_id.add ((hγ.comp hP).smul contDiff_const)

/-! ### Height and the image sets -/

/-- The vertical coordinate of `flatten e γ x` is the height of `x`. -/
theorem inner_flatten (he : ‖e‖ = 1) (x : E) : ⟪flatten e γ x, e⟫ = height e γ x := by
  simp only [flatten, height, inner_sub_left, real_inner_smul_left,
    real_inner_self_of_norm_eq_one he, mul_one]

/-- The height of `unflatten e γ y` is the vertical coordinate of `y`. -/
theorem height_unflatten (he : ‖e‖ = 1) (y : E) : height e γ (unflatten e γ y) = ⟪y, e⟫ := by
  rw [← inner_flatten he, flatten_unflatten he]

/-- `flatten⁻¹ (openHalfSpace e) = supergraph`. -/
theorem preimage_flatten_openHalfSpace (he : ‖e‖ = 1) :
    flatten e γ ⁻¹' openHalfSpace e = supergraph e γ := by
  ext x; simp [openHalfSpace, supergraph, inner_flatten he]

/-- `flatten⁻¹ (halfSpace e) = {0 ≤ height}`. -/
theorem preimage_flatten_halfSpace (he : ‖e‖ = 1) :
    flatten e γ ⁻¹' halfSpace e = {x | 0 ≤ height e γ x} := by
  ext x; simp [halfSpace, inner_flatten he]

/-- `flatten⁻¹ (flatPart e) = graph`. -/
theorem preimage_flatten_flatPart (he : ‖e‖ = 1) :
    flatten e γ ⁻¹' flatPart e = graph e γ := by
  ext x; simp [flatPart, graph, inner_flatten he]

/-- `unflatten⁻¹ (supergraph) = openHalfSpace e`. -/
theorem preimage_unflatten_supergraph (he : ‖e‖ = 1) :
    unflatten e γ ⁻¹' supergraph e γ = openHalfSpace e := by
  ext y; simp [openHalfSpace, supergraph, height_unflatten he]

/-- `unflatten⁻¹ (graph) = flatPart e`. -/
theorem preimage_unflatten_graph (he : ‖e‖ = 1) :
    unflatten e γ ⁻¹' graph e γ = flatPart e := by
  ext y; simp [flatPart, graph, height_unflatten he]

/-- `unflatten⁻¹ (closure supergraph) = halfSpace e`. -/
theorem preimage_unflatten_closure_supergraph (he : ‖e‖ = 1) (hγ : Continuous γ) :
    unflatten e γ ⁻¹' closure (supergraph e γ) = halfSpace e := by
  ext y; simp [closure_supergraph he hγ, halfSpace, height_unflatten he]

/-- `flatten⁻¹ (halfSpace e) = closure supergraph`. -/
theorem preimage_flatten_halfSpace_eq_closure (he : ‖e‖ = 1) (hγ : Continuous γ) :
    flatten e γ ⁻¹' halfSpace e = closure (supergraph e γ) := by
  rw [preimage_flatten_halfSpace he, closure_supergraph he hγ]

/-- `flatten (supergraph) = openHalfSpace e`. -/
theorem image_flatten_supergraph (he : ‖e‖ = 1) :
    flatten e γ '' supergraph e γ = openHalfSpace e := by
  rw [image_flatten_eq_preimage he, preimage_unflatten_supergraph he]

/-- `flatten (closure supergraph) = halfSpace e`. -/
theorem image_flatten_closure_supergraph (he : ‖e‖ = 1) (hγ : Continuous γ) :
    flatten e γ '' closure (supergraph e γ) = halfSpace e := by
  rw [image_flatten_eq_preimage he, preimage_unflatten_closure_supergraph he hγ]

/-- `flatten (graph) = flatPart e`. -/
theorem image_flatten_graph (he : ‖e‖ = 1) : flatten e γ '' graph e γ = flatPart e := by
  rw [image_flatten_eq_preimage he, preimage_unflatten_graph he]

/-- `unflatten (openHalfSpace e) = supergraph`. -/
theorem image_unflatten_openHalfSpace (he : ‖e‖ = 1) :
    unflatten e γ '' openHalfSpace e = supergraph e γ := by
  rw [image_unflatten_eq_preimage he, preimage_flatten_openHalfSpace he]

/-- `unflatten (halfSpace e) = closure supergraph`. -/
theorem image_unflatten_halfSpace (he : ‖e‖ = 1) (hγ : Continuous γ) :
    unflatten e γ '' halfSpace e = closure (supergraph e γ) := by
  rw [image_unflatten_eq_preimage he, preimage_flatten_halfSpace_eq_closure he hγ]

/-- `unflatten (flatPart e) = graph`. -/
theorem image_unflatten_flatPart (he : ‖e‖ = 1) :
    unflatten e γ '' flatPart e = graph e γ := by
  rw [image_unflatten_eq_preimage he, preimage_flatten_flatPart he]

/-! ### Lipschitz bounds and ball containments -/

variable {L : ℝ}

/-- `‖flatten x - flatten x'‖ ≤ (1 + L) ‖x - x'‖`. -/
theorem norm_flatten_sub_le (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ)
    (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L) (x x' : E) :
    ‖flatten e γ x - flatten e γ x'‖ ≤ (1 + L) * ‖x - x'‖ := by
  have h1 := abs_sub_le_of_fderiv_le hγ hL (proj e x) (proj e x')
  rw [← proj_sub] at h1
  have h2 : L * ‖proj e (x - x')‖ ≤ L * ‖x - x'‖ :=
    mul_le_mul_of_nonneg_left (norm_proj_le he _) ((norm_nonneg _).trans (hL 0))
  have h3 : flatten e γ x - flatten e γ x' = (x - x') - (γ (proj e x) - γ (proj e x')) • e := by
    simp only [flatten, sub_smul]; abel
  rw [h3]
  calc _ ≤ ‖x - x'‖ + ‖(γ (proj e x) - γ (proj e x')) • e‖ := norm_sub_le _ _
    _ = ‖x - x'‖ + |γ (proj e x) - γ (proj e x')| := by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    _ ≤ _ := by linarith

/-- `‖unflatten y - unflatten y'‖ ≤ (1 + L) ‖y - y'‖`. -/
theorem norm_unflatten_sub_le (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ)
    (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L) (y y' : E) :
    ‖unflatten e γ y - unflatten e γ y'‖ ≤ (1 + L) * ‖y - y'‖ := by
  have hneg : unflatten e γ = flatten e (fun z ↦ -γ z) := by
    ext z; simp [unflatten, flatten, sub_eq_add_neg]
  have hL' : ∀ y, ‖fderiv ℝ (fun z ↦ -γ z) y‖ ≤ L := fun y ↦ by
    rw [fderiv_fun_neg, norm_neg]; exact hL y
  rw [hneg]
  exact norm_flatten_sub_le he hγ.neg hL' y y'

private theorem one_add_nonneg_of_fderiv_le (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L) : 0 ≤ 1 + L := by
  linarith [(norm_nonneg _).trans (hL 0)]

/-- `flatten` is `(1 + L)`-Lipschitz. -/
theorem lipschitzWith_flatten (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ)
    (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L) : LipschitzWith (1 + L).toNNReal (flatten e γ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (one_add_nonneg_of_fderiv_le hL)]
    exact norm_flatten_sub_le he hγ hL x y

/-- `unflatten` is `(1 + L)`-Lipschitz. -/
theorem lipschitzWith_unflatten (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ)
    (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L) : LipschitzWith (1 + L).toNNReal (unflatten e γ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (one_add_nonneg_of_fderiv_le hL)]
    exact norm_unflatten_sub_le he hγ hL x y

/-- `unflatten (closedBall y s) ⊆ closedBall (unflatten y) ((1 + L) s)`. -/
theorem image_unflatten_closedBall_subset (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ)
    (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L) (y : E) (s : ℝ) :
    unflatten e γ '' closedBall y s ⊆ closedBall (unflatten e γ y) ((1 + L) * s) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_closedBall, dist_eq_norm] at hz ⊢
  exact (norm_unflatten_sub_le he hγ hL z y).trans
    (mul_le_mul_of_nonneg_left hz (one_add_nonneg_of_fderiv_le hL))

/-- `unflatten (ball y s) ⊆ ball (unflatten y) ((1 + L) s)`. -/
theorem image_unflatten_ball_subset (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ)
    (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L) (y : E) (s : ℝ) :
    unflatten e γ '' ball y s ⊆ ball (unflatten e γ y) ((1 + L) * s) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_ball, dist_eq_norm] at hz ⊢
  exact (norm_unflatten_sub_le he hγ hL z y).trans_lt
    (mul_lt_mul_of_pos_left hz (by linarith [(norm_nonneg _).trans (hL 0)]))

/-- `flatten (closedBall x t) ⊆ closedBall (flatten x) ((1 + L) t)`. -/
theorem image_flatten_closedBall_subset (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ)
    (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L) (x : E) (t : ℝ) :
    flatten e γ '' closedBall x t ⊆ closedBall (flatten e γ x) ((1 + L) * t) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_closedBall, dist_eq_norm] at hz ⊢
  exact (norm_flatten_sub_le he hγ hL z x).trans
    (mul_le_mul_of_nonneg_left hz (one_add_nonneg_of_fderiv_le hL))

/-- `flatten (ball x t) ⊆ ball (flatten x) ((1 + L) t)`. -/
theorem image_flatten_ball_subset (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ)
    (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L) (x : E) (t : ℝ) :
    flatten e γ '' ball x t ⊆ ball (flatten e γ x) ((1 + L) * t) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_ball, dist_eq_norm] at hz ⊢
  exact (norm_flatten_sub_le he hγ hL z x).trans_lt
    (mul_lt_mul_of_pos_left hz (by linarith [(norm_nonneg _).trans (hL 0)]))

/-- `ball (flatten p) (t / (1 + L)) ⊆ flatten (ball p t)`. -/
theorem ball_subset_image_flatten_ball (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ)
    (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L) (p : E) (t : ℝ) :
    ball (flatten e γ p) (t / (1 + L)) ⊆ flatten e γ '' ball p t := by
  have hpos : 0 < 1 + L := by linarith [(norm_nonneg _).trans (hL 0)]
  intro z hz
  refine ⟨unflatten e γ z, ?_, flatten_unflatten he z⟩
  rw [mem_ball, dist_eq_norm] at hz ⊢
  have h := norm_unflatten_sub_le he hγ hL z (flatten e γ p)
  rw [unflatten_flatten he] at h
  calc _ ≤ _ := h
    _ < (1 + L) * (t / (1 + L)) := mul_lt_mul_of_pos_left hz hpos
    _ = t := by field_simp

/-- `closedBall (flatten p) (t / (1 + L)) ⊆ flatten (closedBall p t)`. -/
theorem closedBall_subset_image_flatten_closedBall (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ)
    (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L) (p : E) (t : ℝ) :
    closedBall (flatten e γ p) (t / (1 + L)) ⊆ flatten e γ '' closedBall p t := by
  have hpos : 0 < 1 + L := by linarith [(norm_nonneg _).trans (hL 0)]
  intro z hz
  refine ⟨unflatten e γ z, ?_, flatten_unflatten he z⟩
  rw [mem_closedBall, dist_eq_norm] at hz ⊢
  have h := norm_unflatten_sub_le he hγ hL z (flatten e γ p)
  rw [unflatten_flatten he] at h
  calc _ ≤ _ := h
    _ ≤ (1 + L) * (t / (1 + L)) := mul_le_mul_of_nonneg_left hz hpos.le
    _ = t := by field_simp

/-! ### Derivatives -/

/-- The derivative of `flatten e γ` at `x`: `1 - (Dγ(proj e x) ∘ proj e).smulRight e`. -/
def flattenDeriv (e : E) (γ : E → ℝ) (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - ((fderiv ℝ γ (proj e x)).comp (projL e)).smulRight e

/-- The derivative of `unflatten e γ` at `y`: `1 + (Dγ(proj e y) ∘ proj e).smulRight e`. -/
def unflattenDeriv (e : E) (γ : E → ℝ) (y : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + ((fderiv ℝ γ (proj e y)).comp (projL e)).smulRight e

/-- `flattenDeriv` applied to a vector. -/
theorem flattenDeriv_apply (x v : E) :
    flattenDeriv e γ x v = v - fderiv ℝ γ (proj e x) (proj e v) • e := by
  simp [flattenDeriv]

/-- `unflattenDeriv` applied to a vector. -/
theorem unflattenDeriv_apply (y v : E) :
    unflattenDeriv e γ y v = v + fderiv ℝ γ (proj e y) (proj e v) • e := by
  simp [unflattenDeriv]

private theorem hasFDerivAt_proj (e x : E) : HasFDerivAt (proj e) (projL e) x := by
  have h : ⇑(projL e) = proj e := funext (projL_apply e)
  exact h ▸ (projL e).hasFDerivAt

/-- `flatten e γ` has derivative `flattenDeriv e γ x` at `x`. -/
theorem hasFDerivAt_flatten (hγ : Differentiable ℝ γ) (x : E) :
    HasFDerivAt (flatten e γ) (flattenDeriv e γ x) x :=
  (hasFDerivAt_id x).sub
    (((hγ (proj e x)).hasFDerivAt.comp x (hasFDerivAt_proj e x)).smul_const e)

/-- `unflatten e γ` has derivative `unflattenDeriv e γ y` at `y`. -/
theorem hasFDerivAt_unflatten (hγ : Differentiable ℝ γ) (y : E) :
    HasFDerivAt (unflatten e γ) (unflattenDeriv e γ y) y :=
  (hasFDerivAt_id y).add
    (((hγ (proj e y)).hasFDerivAt.comp y (hasFDerivAt_proj e y)).smul_const e)

/-- `fderiv ℝ (flatten e γ) = flattenDeriv e γ`. -/
theorem fderiv_flatten (hγ : Differentiable ℝ γ) : fderiv ℝ (flatten e γ) = flattenDeriv e γ :=
  funext fun x ↦ (hasFDerivAt_flatten hγ x).fderiv

/-- `fderiv ℝ (unflatten e γ) = unflattenDeriv e γ`. -/
theorem fderiv_unflatten (hγ : Differentiable ℝ γ) :
    fderiv ℝ (unflatten e γ) = unflattenDeriv e γ :=
  funext fun y ↦ (hasFDerivAt_unflatten hγ y).fderiv

/-- `flatten e γ` is differentiable. -/
theorem differentiable_flatten (hγ : Differentiable ℝ γ) : Differentiable ℝ (flatten e γ) :=
  fun x ↦ (hasFDerivAt_flatten hγ x).differentiableAt

/-- `unflatten e γ` is differentiable. -/
theorem differentiable_unflatten (hγ : Differentiable ℝ γ) : Differentiable ℝ (unflatten e γ) :=
  fun y ↦ (hasFDerivAt_unflatten hγ y).differentiableAt

/-- `flattenDeriv` only depends on the projection of the base point. -/
theorem flattenDeriv_unflatten (he : ‖e‖ = 1) (y : E) :
    flattenDeriv e γ (unflatten e γ y) = flattenDeriv e γ y := by
  rw [flattenDeriv, flattenDeriv, proj_unflatten he]

/-- `unflattenDeriv` only depends on the projection of the base point. -/
theorem unflattenDeriv_flatten (he : ‖e‖ = 1) (x : E) :
    unflattenDeriv e γ (flatten e γ x) = unflattenDeriv e γ x := by
  rw [unflattenDeriv, unflattenDeriv, proj_flatten he]

/-- `flattenDeriv x ∘ unflattenDeriv y = 1` when `proj e x = proj e y`. -/
theorem flattenDeriv_comp_unflattenDeriv (he : ‖e‖ = 1) {x y : E} (h : proj e x = proj e y) :
    (flattenDeriv e γ x).comp (unflattenDeriv e γ y) = ContinuousLinearMap.id ℝ E := by
  ext v
  simp [flattenDeriv_apply, unflattenDeriv_apply, h, proj_add_smul he]

/-- `unflattenDeriv y ∘ flattenDeriv x = 1` when `proj e x = proj e y`. -/
theorem unflattenDeriv_comp_flattenDeriv (he : ‖e‖ = 1) {x y : E} (h : proj e x = proj e y) :
    (unflattenDeriv e γ y).comp (flattenDeriv e γ x) = ContinuousLinearMap.id ℝ E := by
  ext v
  simp [flattenDeriv_apply, unflattenDeriv_apply, h, proj_sub, proj_smul_self he]

/-- `flattenDeriv (unflatten y) ∘ unflattenDeriv y = 1`. -/
theorem flattenDeriv_unflatten_comp_unflattenDeriv (he : ‖e‖ = 1) (y : E) :
    (flattenDeriv e γ (unflatten e γ y)).comp (unflattenDeriv e γ y) =
      ContinuousLinearMap.id ℝ E :=
  flattenDeriv_comp_unflattenDeriv he (proj_unflatten he y)

/-- `unflattenDeriv y ∘ flattenDeriv (unflatten y) = 1`. -/
theorem unflattenDeriv_comp_flattenDeriv_unflatten (he : ‖e‖ = 1) (y : E) :
    (unflattenDeriv e γ y).comp (flattenDeriv e γ (unflatten e γ y)) =
      ContinuousLinearMap.id ℝ E :=
  unflattenDeriv_comp_flattenDeriv he (proj_unflatten he y)

private theorem norm_projL_le (he : ‖e‖ = 1) : ‖projL e‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [projL_apply, one_mul]; exact norm_proj_le he v

private theorem norm_comp_projL_smulRight_le (he : ‖e‖ = 1) (ℓ : E →L[ℝ] ℝ) :
    ‖(ℓ.comp (projL e)).smulRight e‖ ≤ ‖ℓ‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply, he, mul_one]
  calc _ ≤ ‖ℓ‖ * ‖projL e‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖ℓ‖ * 1 := mul_le_mul_of_nonneg_left (norm_projL_le he) (norm_nonneg _)
    _ = ‖ℓ‖ := mul_one _

/-- `‖flattenDeriv e γ x‖ ≤ 1 + L`. -/
theorem norm_flattenDeriv_le (he : ‖e‖ = 1) (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L) (x : E) :
    ‖flattenDeriv e γ x‖ ≤ 1 + L :=
  (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.norm_id_le)
    ((norm_comp_projL_smulRight_le he _).trans (hL _)))

/-- `‖unflattenDeriv e γ y‖ ≤ 1 + L`. -/
theorem norm_unflattenDeriv_le (he : ‖e‖ = 1) (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L) (y : E) :
    ‖unflattenDeriv e γ y‖ ≤ 1 + L :=
  (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.norm_id_le)
    ((norm_comp_projL_smulRight_le he _).trans (hL _)))

variable {Mγ α : ℝ≥0}

/-- `flattenDeriv` is `α`-Hölder with constant `Mγ`. -/
theorem norm_flattenDeriv_sub_le (he : ‖e‖ = 1) (hH : HolderWith Mγ α (fderiv ℝ γ)) (x x' : E) :
    ‖flattenDeriv e γ x - flattenDeriv e γ x'‖ ≤ Mγ * ‖x - x'‖ ^ (α : ℝ) := by
  have h : flattenDeriv e γ x - flattenDeriv e γ x' =
      ((fderiv ℝ γ (proj e x') - fderiv ℝ γ (proj e x)).comp (projL e)).smulRight e := by
    ext v; simp [flattenDeriv_apply, sub_smul]
  rw [h]
  refine (norm_comp_projL_smulRight_le he _).trans ?_
  rw [← dist_eq_norm, dist_comm]
  refine (hH.dist_le _ _).trans (mul_le_mul_of_nonneg_left ?_ Mγ.coe_nonneg)
  rw [dist_eq_norm, ← proj_sub]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_proj_le he _) α.coe_nonneg

/-- `unflattenDeriv` is `α`-Hölder with constant `Mγ`. -/
theorem norm_unflattenDeriv_sub_le (he : ‖e‖ = 1) (hH : HolderWith Mγ α (fderiv ℝ γ))
    (y y' : E) :
    ‖unflattenDeriv e γ y - unflattenDeriv e γ y'‖ ≤ Mγ * ‖y - y'‖ ^ (α : ℝ) := by
  have h : unflattenDeriv e γ y - unflattenDeriv e γ y' =
      flattenDeriv e γ y' - flattenDeriv e γ y := by
    ext v; simp [flattenDeriv_apply, unflattenDeriv_apply]
  rw [h, norm_sub_rev]
  exact norm_flattenDeriv_sub_le he hH y y'

/-- `flattenDeriv e γ` is `α`-Hölder with constant `Mγ`. -/
theorem holderWith_flattenDeriv (he : ‖e‖ = 1) (hH : HolderWith Mγ α (fderiv ℝ γ)) :
    HolderWith Mγ α (flattenDeriv e γ) :=
  holderOnWith_univ.1 <| holderOnWith_iff_dist_le.2 fun x _ x' _ ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_flattenDeriv_sub_le he hH x x'

/-- `unflattenDeriv e γ` is `α`-Hölder with constant `Mγ`. -/
theorem holderWith_unflattenDeriv (he : ‖e‖ = 1) (hH : HolderWith Mγ α (fderiv ℝ γ)) :
    HolderWith Mγ α (unflattenDeriv e γ) :=
  holderOnWith_univ.1 <| holderOnWith_iff_dist_le.2 fun y _ y' _ ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_unflattenDeriv_sub_le he hH y y'

/-- `J(z) = flattenDeriv e γ (unflatten e γ z)` is `α`-Hölder in `z` with constant `Mγ`. -/
theorem holderWith_flattenDeriv_unflatten (he : ‖e‖ = 1) (hH : HolderWith Mγ α (fderiv ℝ γ)) :
    HolderWith Mγ α fun z ↦ flattenDeriv e γ (unflatten e γ z) := by
  simpa only [flattenDeriv_unflatten he] using holderWith_flattenDeriv he hH

/-! ### Determinant and change of variables -/

section Det

variable [FiniteDimensional ℝ E]

private theorem det_one_add_smulRight (he : ‖e‖ = 1) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    (ContinuousLinearMap.id ℝ E + (c • (ℓ.comp (projL e))).smulRight e).det = 1 := by
  have h : ((ContinuousLinearMap.id ℝ E + (c • (ℓ.comp (projL e))).smulRight e :
      E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.transvection ((c • (ℓ.comp (projL e)) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) e := by
    ext v; simp [LinearMap.transvection.apply]
  rw [ContinuousLinearMap.det, h, LinearMap.transvection.det]
  have hP : proj e e = 0 := by simpa using proj_smul_self he (1 : ℝ)
  simp [hP]

/-- `det (flattenDeriv e γ x) = 1`. -/
theorem det_flattenDeriv (he : ‖e‖ = 1) (x : E) : (flattenDeriv e γ x).det = 1 := by
  have h : flattenDeriv e γ x = ContinuousLinearMap.id ℝ E +
      ((-1 : ℝ) • ((fderiv ℝ γ (proj e x)).comp (projL e))).smulRight e := by
    ext v; simp [flattenDeriv_apply, sub_eq_add_neg]
  rw [h, det_one_add_smulRight he]

/-- `det (unflattenDeriv e γ y) = 1`. -/
theorem det_unflattenDeriv (he : ‖e‖ = 1) (y : E) : (unflattenDeriv e γ y).det = 1 := by
  have h : unflattenDeriv e γ y = ContinuousLinearMap.id ℝ E +
      ((1 : ℝ) • ((fderiv ℝ γ (proj e y)).comp (projL e))).smulRight e := by
    rw [one_smul]; rfl
  rw [h, det_one_add_smulRight he]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- `flatten` preserves the measure of measurable sets. -/
theorem measure_image_flatten (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) {s : Set E}
    (hs : MeasurableSet s) : μ (flatten e γ '' s) = μ s := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image μ hs
    (fun x _ ↦ (hasFDerivAt_flatten hγ x).hasFDerivWithinAt)
    (bijective_flatten he).injective.injOn]
  simp [det_flattenDeriv he]

/-- `unflatten` preserves the measure of measurable sets. -/
theorem measure_image_unflatten (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) {s : Set E}
    (hs : MeasurableSet s) : μ (unflatten e γ '' s) = μ s := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image μ hs
    (fun x _ ↦ (hasFDerivAt_unflatten hγ x).hasFDerivWithinAt)
    (bijective_unflatten he).injective.injOn]
  simp [det_unflattenDeriv he]

/-- `flatten` is measure preserving. -/
theorem measurePreserving_flatten (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) :
    MeasurePreserving (flatten e γ) μ μ := by
  refine ⟨(continuous_flatten hγ.continuous).measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (continuous_flatten hγ.continuous).measurable hs,
    ← image_unflatten_eq_preimage he, measure_image_unflatten μ he hγ hs]

/-- `unflatten` is measure preserving. -/
theorem measurePreserving_unflatten (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) :
    MeasurePreserving (unflatten e γ) μ μ := by
  refine ⟨(continuous_unflatten hγ.continuous).measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (continuous_unflatten hγ.continuous).measurable hs,
    ← image_flatten_eq_preimage he, measure_image_flatten μ he hγ hs]

omit [FiniteDimensional ℝ E] in
/-- `flatten` is a measurable embedding. -/
theorem measurableEmbedding_flatten (he : ‖e‖ = 1) (hγ : Continuous γ) :
    MeasurableEmbedding (flatten e γ) :=
  (flattenHomeomorph he hγ).measurableEmbedding

omit [FiniteDimensional ℝ E] in
/-- `unflatten` is a measurable embedding. -/
theorem measurableEmbedding_unflatten (he : ‖e‖ = 1) (hγ : Continuous γ) :
    MeasurableEmbedding (unflatten e γ) :=
  (flattenHomeomorph he hγ).symm.measurableEmbedding

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Change of variables: `∫_{Φ(s)} F = ∫_s F ∘ Φ`. -/
theorem setIntegral_image_unflatten (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) (g : E → F)
    (s : Set E) : ∫ x in unflatten e γ '' s, g x ∂μ = ∫ y in s, g (unflatten e γ y) ∂μ :=
  (measurePreserving_unflatten μ he hγ).setIntegral_image_emb
    (measurableEmbedding_unflatten he hγ.continuous) g s

/-- Change of variables: `∫_{Ψ(s)} F = ∫_s F ∘ Ψ`. -/
theorem setIntegral_image_flatten (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) (g : E → F)
    (s : Set E) : ∫ y in flatten e γ '' s, g y ∂μ = ∫ x in s, g (flatten e γ x) ∂μ :=
  (measurePreserving_flatten μ he hγ).setIntegral_image_emb
    (measurableEmbedding_flatten he hγ.continuous) g s

/-- Change of variables over a preimage: `∫_s F = ∫_{Φ⁻¹(s)} F ∘ Φ`. -/
theorem setIntegral_preimage_unflatten (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) (g : E → F)
    (s : Set E) : ∫ y in unflatten e γ ⁻¹' s, g (unflatten e γ y) ∂μ = ∫ x in s, g x ∂μ :=
  (measurePreserving_unflatten μ he hγ).setIntegral_preimage_emb
    (measurableEmbedding_unflatten he hγ.continuous) g s

/-- Change of variables on the whole space: `∫ F ∘ Φ = ∫ F`. -/
theorem integral_comp_unflatten (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) (g : E → F) :
    ∫ y, g (unflatten e γ y) ∂μ = ∫ x, g x ∂μ :=
  (measurePreserving_unflatten μ he hγ).integral_comp
    (measurableEmbedding_unflatten he hγ.continuous) g

end Det

end BasicElliptic.Graph
