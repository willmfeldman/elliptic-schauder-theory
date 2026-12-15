/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Mollification of Lipschitz functions

For a normed bump `ρ : ContDiffBump (0 : E)` on a finite-dimensional real normed space with an
additive Haar measure `μ`, and a real function `φ`, write `ρ ⋆ φ` for
`ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ`, i.e. `x ↦ ∫ ρ(t) φ(x - t) dμ(t)`.

* `BasicElliptic.contDiff_normed_convolution`: `ρ ⋆ φ` is smooth for `φ` locally integrable.
* `BasicElliptic.support_normed_convolution_subset`,
  `BasicElliptic.tsupport_normed_convolution_subset`,
  `BasicElliptic.hasCompactSupport_normed_convolution`: the support grows by at most `ρ.rOut`.
* `BasicElliptic.dist_normed_convolution_le_of_lipschitzWith`: `|ρ ⋆ φ - φ| ≤ K ρ.rOut` for
  `φ` `K`-Lipschitz (uniform approximation).
* `BasicElliptic.lipschitzWith_normed_convolution`: `ρ ⋆ φ` is `K`-Lipschitz, so
  `‖D(ρ ⋆ φ)‖ ≤ K` everywhere.
* `BasicElliptic.hasFDerivAt_normed_convolution_of_lipschitzWith`: for `φ` Lipschitz,
  `D(ρ ⋆ φ) = ρ ⋆ Dφ` (with `Dφ = fderiv ℝ φ`, defined a.e. by Rademacher's theorem). The
  derivative is moved onto `φ` by differentiating under the integral sign; no integration by
  parts is needed.
* `BasicElliptic.ae_tendsto_fderiv_normed_convolution`: for a family of bumps with
  `rOut → 0` and `rOut ≤ C rIn`, `D(ρᵢ ⋆ φ) → Dφ` almost everywhere (Lebesgue differentiation,
  via Mathlib's `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`).

## Provenance

The statements follow the mollification part of GMT-foundations (the author's own code):
* Upstream: gmt-foundations (W. M. Feldman,
  <https://github.com/willmfeldman/gmt-foundations>), paths `GMTFoundations/Sobolev/Mollify.lean`
  (`fderiv_convolution_indicator_eq`) and `GMTFoundations/Sobolev/Lipschitz.lean`
  (`integral_fderiv_mul_eq_neg`), tag `v0.4.0` (commit `d23e1de`).
* Changes: generalized from `EuclideanSpace ℝ (Fin d)` to any finite-dimensional real normed space
  with an additive Haar measure; specialized to Lipschitz functions, for which the derivative is
  moved onto `φ` by differentiation under the integral sign
  (`hasFDerivAt_integral_of_dominated_loc_of_lip`) instead of the weak-gradient identity. The
  proofs are new.
-/

open MeasureTheory Metric Set Filter Function ContinuousLinearMap
open scoped Convolution ContDiff Topology NNReal Pointwise

public section

namespace BasicElliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

variable (ρ : ContDiffBump (0 : E)) {φ : E → ℝ}

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The mollification of a real function, unfolded. -/
theorem normed_convolution_apply (φ : E → ℝ) (x : E) :
    (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ) x = ∫ t, ρ.normed μ t * φ (x - t) ∂μ := by
  simp [convolution_def, lsmul_apply, smul_eq_mul]

/-- The mollification of a locally integrable function is smooth. -/
theorem contDiff_normed_convolution (hφ : LocallyIntegrable φ μ) :
    ContDiff ℝ ∞ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed hφ

/-- The support of a mollification lies in the `ρ.rOut`-thickening of the support. -/
theorem support_normed_convolution_subset (φ : E → ℝ) :
    support (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ) ⊆ thickening ρ.rOut (support φ) := by
  refine (support_convolution_subset _).trans ?_
  rw [ρ.support_normed_eq, ball_add_zero]

/-- The topological support of a mollification lies in the closed `ρ.rOut`-thickening of the
topological support. -/
theorem tsupport_normed_convolution_subset (φ : E → ℝ) :
    tsupport (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ) ⊆ cthickening ρ.rOut (tsupport φ) := by
  refine closure_minimal ?_ isClosed_cthickening
  refine (support_normed_convolution_subset ρ φ).trans ?_
  exact (thickening_subset_cthickening _ _).trans
    (cthickening_subset_of_subset _ (subset_tsupport φ))

/-- The mollification of a compactly supported function is compactly supported. -/
theorem hasCompactSupport_normed_convolution (hφ : HasCompactSupport φ) :
    HasCompactSupport (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ) :=
  ρ.hasCompactSupport_normed.convolution _ hφ

/-- Uniform approximation: for `φ` `K`-Lipschitz, `|ρ ⋆ φ - φ| ≤ K ρ.rOut`. -/
theorem dist_normed_convolution_le_of_lipschitzWith {K : ℝ≥0} (hφ : LipschitzWith K φ) (x : E) :
    dist ((ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ) x) (φ x) ≤ K * ρ.rOut := by
  refine ρ.dist_normed_convolution_le hφ.continuous.aestronglyMeasurable fun y hy ↦ ?_
  refine (hφ.dist_le_mul y x).trans ?_
  exact mul_le_mul_of_nonneg_left (mem_ball.1 hy).le K.2

private theorem integrable_normed_mul_comp {ψ : E → ℝ} (hψ : Continuous ψ) (x : E) :
    Integrable (fun t ↦ ρ.normed μ t * ψ (x - t)) μ :=
  Continuous.integrable_of_hasCompactSupport
    (ρ.continuous_normed.mul (hψ.comp (continuous_const.sub continuous_id)))
    ρ.hasCompactSupport_normed.mul_right

/-- The mollification of a `K`-Lipschitz function is `K`-Lipschitz. -/
theorem lipschitzWith_normed_convolution {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    LipschitzWith K (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [normed_convolution_apply ρ, normed_convolution_apply ρ, dist_eq_norm,
    ← integral_sub (integrable_normed_mul_comp ρ hφ.continuous x)
      (integrable_normed_mul_comp ρ hφ.continuous y)]
  calc ‖∫ t, ρ.normed μ t * φ (x - t) - ρ.normed μ t * φ (y - t) ∂μ‖
      ≤ ∫ t, ρ.normed μ t * (K * dist x y) ∂μ := by
        refine norm_integral_le_of_norm_le ((ρ.integrable_normed).mul_const _)
          (Eventually.of_forall fun t ↦ ?_)
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed (μ := μ) t)]
        refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg_normed (μ := μ) t)
        have := hφ.dist_le_mul (x - t) (y - t)
        rwa [dist_sub_right, dist_eq_norm] at this
    _ = K * dist x y := by rw [integral_mul_const, ρ.integral_normed, one_mul]

/-- **Derivative of the mollification of a Lipschitz function.** For `φ` Lipschitz,
`D(ρ ⋆ φ)(x) = (ρ ⋆ Dφ)(x)`, where `Dφ = fderiv ℝ φ` exists almost everywhere by Rademacher's
theorem. -/
theorem hasFDerivAt_normed_convolution_of_lipschitzWith {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (x₀ : E) :
    HasFDerivAt (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ)
      ((ρ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ φ) x₀) x₀ := by
  have hfun : (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ) = fun x ↦ ∫ t, ρ.normed μ t * φ (x - t) ∂μ :=
    funext (normed_convolution_apply ρ φ)
  have hval : (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ φ) x₀ =
      ∫ t, ρ.normed μ t • fderiv ℝ φ (x₀ - t) ∂μ := by
    simp [convolution_def, lsmul_apply]
  rw [hfun, hval]
  -- `φ` is differentiable at `x₀ - t` for a.e. `t`
  have hdiff : ∀ᵐ t ∂μ, DifferentiableAt ℝ φ (x₀ - t) :=
    (μ.measurePreserving_sub_left x₀).quasiMeasurePreserving.ae hφ.ae_differentiableAt
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip (s := univ)
    (bound := fun t ↦ K * ρ.normed μ t) Filter.univ_mem
    (Eventually.of_forall fun x ↦ ?_) ?_ ?_ ?_ ?_ ?_).2
  · exact (ρ.continuous_normed.mul
      (hφ.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact integrable_normed_mul_comp ρ hφ.continuous x₀
  · exact ρ.continuous_normed.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ φ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ?_
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg K.coe_nonneg (ρ.nonneg_normed (μ := μ) t)),
      dist_eq_norm, ← mul_sub, norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed (μ := μ) t)]
    have := hφ.dist_le_mul (x - t) (y - t)
    rw [dist_sub_right, dist_eq_norm] at this
    calc ρ.normed μ t * ‖φ (x - t) - φ (y - t)‖ ≤ ρ.normed μ t * (K * dist x y) :=
          mul_le_mul_of_nonneg_left this (ρ.nonneg_normed (μ := μ) t)
      _ = K * ρ.normed μ t * dist x y := by ring
  · exact ρ.integrable_normed.const_mul _
  · filter_upwards [hdiff] with t ht
    have h1 : HasFDerivAt (fun x ↦ φ (x - t)) (fderiv ℝ φ (x₀ - t)) x₀ := by
      have := ht.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const t)
      rw [Function.comp_def] at this
      simpa using this
    exact h1.const_mul (ρ.normed μ t)

/-- `D(ρ ⋆ φ) = ρ ⋆ Dφ` for `φ` Lipschitz. -/
theorem fderiv_normed_convolution_of_lipschitzWith {K : ℝ≥0} (hφ : LipschitzWith K φ) (x : E) :
    fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ) x = (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ φ) x :=
  (hasFDerivAt_normed_convolution_of_lipschitzWith ρ hφ x).fderiv

/-- **Almost-everywhere convergence of the derivatives of mollifications.** For `φ` Lipschitz and
a family of bumps with `rOut → 0` and `rOut ≤ C rIn`, `D(ρᵢ ⋆ φ) → Dφ` almost everywhere. -/
theorem ae_tendsto_fderiv_normed_convolution {ι : Type*} {ρ : ι → ContDiffBump (0 : E)}
    {l : Filter ι} {C : ℝ} (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0))
    (h'ρ : ∀ᶠ i in l, (ρ i).rOut ≤ C * (ρ i).rIn) {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    ∀ᵐ x ∂μ, Tendsto (fun i ↦ fderiv ℝ ((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] φ) x) l
      (𝓝 (fderiv ℝ φ x)) := by
  have hint : LocallyIntegrable (fderiv ℝ φ) μ :=
    (memLp_top_of_bound (measurable_fderiv ℝ φ).aestronglyMeasurable K
      (Eventually.of_forall fun x ↦ norm_fderiv_le_of_lipschitz ℝ hφ)).locallyIntegrable le_top
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hρ h'ρ hint]
    with x hx
  simpa only [fun i ↦ fderiv_normed_convolution_of_lipschitzWith (ρ i) (μ := μ) hφ x] using hx

end BasicElliptic
