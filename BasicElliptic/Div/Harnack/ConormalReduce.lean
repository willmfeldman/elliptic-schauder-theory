/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Statements.Harnack
import BasicElliptic.Div.Reflection
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Harnack's inequality for the conormal problem from the interior one

`BasicElliptic.Div.conormalHarnackStatement_of_harnack` derives `Div.ConormalHarnackStatement E`
from `Div.HarnackStatement E`. Let `w` be a nonnegative conormal solution of `-div (a ∇w) = 0` on
`halfBall ν z (8R)`, `⟪z, ν⟫ = 0`.

* The even reflection `evenExt ν w` is a weak solution on `ball z (8R)` for the reflected
  coefficients `reflectCoeff ν a`, with gradient field the reflected within-gradient
  (`Div.IsConormalSolOn.evenReflect`).
* The reflected coefficients are uniformly elliptic with the same constants, since the reflection
  is a self-adjoint isometric involution (`Div.isUniformlyElliptic_reflectCoeff`).
* `w ∈ C¹` on the compact convex half ball is Lipschitz there with bounded gradient, and the fold
  is `1`-Lipschitz, so `evenExt ν w` is Lipschitz on the ball.
* The interior Harnack inequality with `b = c = 0` at centre `z` and radius `2R` then applies, and
  `halfBall ν z R ⊆ ball z (2R)`, where `evenExt ν w = w`.
-/

public section

open MeasureTheory Metric Set RealInnerProductSpace
open scoped Gradient

namespace BasicElliptic.Div

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The even reflection of uniformly elliptic coefficients on a half ball centred on the flat part
is uniformly elliptic on the full ball, with the same constants. -/
theorem isUniformlyElliptic_reflectCoeff {lam Λ : ℝ} (hΛ : 0 ≤ Λ) {ν x : E} {r : ℝ}
    (hν : ‖ν‖ = 1) (hx : ⟪x, ν⟫ = 0) {a : E → E →L[ℝ] E}
    (ha : IsUniformlyElliptic lam Λ a (halfBall ν x r)) :
    IsUniformlyElliptic lam Λ (reflectCoeff ν a) (ball x r) := by
  intro y hy
  by_cases h : 0 ≤ ⟪y, ν⟫
  · simp only [reflectCoeff, h, ite_true]
    exact ha y ⟨ball_subset_closedBall hy, h⟩
  · simp only [reflectCoeff, h, ite_false]
    have hRy : reflect ν y ∈ halfBall ν x r :=
      ⟨ball_subset_closedBall ((reflect_mem_ball hν hx).2 hy), by
        rw [mem_halfSpace, inner_reflect hν]; linarith [not_le.1 h]⟩
    obtain ⟨h1, h2⟩ := ha _ hRy
    refine ⟨fun ξ ↦ ?_, ?_⟩
    · change lam * ‖ξ‖ ^ 2 ≤ ⟪reflect ν (a (reflect ν y) (reflect ν ξ)), ξ⟫
      rw [inner_reflect_left, ← LinearIsometryEquiv.norm_map (reflect ν) ξ]
      exact h1 _
    · refine ContinuousLinearMap.opNorm_le_bound _ hΛ fun ξ ↦ ?_
      change ‖reflect ν (a (reflect ν y) (reflect ν ξ))‖ ≤ Λ * ‖ξ‖
      rw [LinearIsometryEquiv.norm_map, ← LinearIsometryEquiv.norm_map (reflect ν) ξ]
      exact ((a (reflect ν y)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- **Harnack's inequality for the conormal problem from the interior one.** The interior Harnack
inequality (`Div.HarnackStatement`) implies the conormal one on half balls
(`Div.ConormalHarnackStatement`), with the same constant (taken at `ν = 0`). -/
theorem conormalHarnackStatement_of_harnack (h : HarnackStatement E) :
    ConormalHarnackStatement E := by
  intro hd lam Λ hlam hle
  obtain ⟨C, hC1, hC⟩ := h hd hlam hle le_rfl
  refine ⟨C, hC1, ?_⟩
  intro ν z R a w hν hz hR ha hell hw0 hsol x hx x' hx'
  have h8 : (0 : ℝ) < 8 * R := by linarith
  have hball : ball z (4 * (2 * R)) = ball z (8 * R) := by ring_nf
  have hΛ : 0 ≤ Λ := hlam.le.trans hle
  set s := halfBall ν z (8 * R) with hs
  -- the even reflection
  have hrefl := IsConormalSolOn.evenReflect E ν z (8 * R) Λ 0 0 a 0 0 w hν h8 hz ha
    (fun y hy ↦ (hell y hy).2) aestronglyMeasurable_const (fun _ _ ↦ by simp)
    aestronglyMeasurable_const (fun _ _ ↦ by simp) hsol
  have hG : reflectField ν (0 : E → E) = fun y ↦ -(evenExt ν w y • (0 : E → E) y) := by
    funext y; by_cases hy : 0 ≤ ⟪y, ν⟫ <;> simp [reflectField, hy]
  have hf : evenExt ν (0 : E → ℝ) =
      fun y ↦ ⟪(0 : E → E) y, reflectField ν (gradientWithin w s) y⟫ := by
    funext y; simp [evenExt]
  rw [hG, hf] at hrefl
  -- the gradient of `w` is bounded on the compact half ball, so `w` is Lipschitz there
  have hcont : ContinuousOn (gradientWithin w s) s :=
    continuousOn_gradientWithin_halfBall hν h8 (by rw [hz]; linarith) hsol.1
  obtain ⟨M, hM⟩ := (isCompact_halfBall ν z (8 * R)).exists_bound_of_continuousOn hcont
  have hzs : z ∈ s := ⟨mem_closedBall_self h8.le, by simp [hz]⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hzs)
  have hLip : LipschitzOnWith M.toNNReal w s := by
    refine (convex_halfBall ν z _).lipschitzOnWith_of_nnNorm_fderivWithin_le
      (hsol.1.differentiableOn one_ne_zero) fun y hy ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM0]
    have := hM y hy
    rwa [gradientWithin, LinearIsometryEquiv.norm_map] at this
  have hfold : LipschitzWith 1 (fold ν) :=
    LipschitzWith.of_dist_le_mul fun y y' ↦ by simpa using dist_fold_le hν y y'
  have hmaps : ∀ y ∈ ball z (8 * R), fold ν y ∈ s := fun y hy ↦
    fold_mem_halfBall hν hz (ball_subset_closedBall hy)
  -- the interior Harnack inequality on `ball z (4 (2R))`
  have key := hC z (2 * R) (reflectCoeff ν a) 0 0 (reflectField ν (gradientWithin w s))
    (evenExt ν w) (by linarith)
    (by rw [hball]; exact aestronglyMeasurable_reflectCoeff hν hz ha)
    (by rw [hball]; exact isUniformlyElliptic_reflectCoeff hΛ hν hz hell)
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ ↦ by simp)
    (by rw [hball]; exact ⟨_, hLip.comp hfold.lipschitzOnWith hmaps⟩)
    (by rw [hball]; exact fun y hy ↦ hw0 _ (hmaps y hy))
    (by
      rw [hball]
      exact aestronglyMeasurable_reflectField hν hz
        (hcont.aestronglyMeasurable (measurableSet_halfBall ν z _)))
    (by rw [hball]; exact ⟨M, norm_reflectField_le hν hz hM⟩)
    (by rw [hball]; exact hrefl)
  have hsub : halfBall ν z R ⊆ ball z (2 * R) :=
    (halfBall_subset_closedBall ν z R).trans (closedBall_subset_ball (by linarith))
  have := key x (hsub hx) x' (hsub hx')
  simpa only [evenExt, fold_of_mem hx.2, fold_of_mem hx'.2] using this

end BasicElliptic.Div
