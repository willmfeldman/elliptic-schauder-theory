/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Statements.Harnack
import BasicElliptic.Normalize.ChangeOfVariables
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Reduction of Moser's Harnack inequality to unit scale

`BasicElliptic.Div.HarnackUnitStatement E` is `Div.HarnackStatement E` with centre `0` and radius
`1`: the equation holds on `ball 0 4`, `|b|, |c| ≤ ν`, and the conclusion is on `ball 0 1`.

`BasicElliptic.Div.harnackStatement_of_unit` proves `Div.HarnackStatement E` from it by the
rescaling `T y = z + R y`: with `w_R = w ∘ T`, `a_R = a ∘ T`, `b_R = R (b ∘ T)`, `c_R = R (c ∘ T)`,
`F_R = R (F ∘ T)`, the problem on `ball z (4R)` becomes the problem on `ball 0 4`
(`Div.IsWeakEqOn.comp_affine`, then multiplication of the identity by `R²`).
-/

public section

open MeasureTheory Metric Set RealInnerProductSpace ContinuousLinearMap
open scoped Gradient

namespace BasicElliptic.Div

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Helpers

variable [FiniteDimensional ℝ E]

/-- The dilation `y ↦ R y` as a continuous linear equivalence. -/
private noncomputable def scaleEquiv (R : ℝ) (hR : R ≠ 0) : E ≃L[ℝ] E :=
  (LinearEquiv.smulOfNeZero ℝ E R hR).toContinuousLinearEquiv

private theorem scaleEquiv_apply {R : ℝ} (hR : R ≠ 0) (y : E) : scaleEquiv R hR y = R • y := rfl

private theorem scaleEquiv_symm_apply {R : ℝ} (hR : R ≠ 0) (y : E) :
    (scaleEquiv R hR).symm y = R⁻¹ • y := by
  rw [ContinuousLinearEquiv.symm_apply_eq, scaleEquiv_apply, smul_smul, mul_inv_cancel₀ hR,
    one_smul]

private theorem adjoint_scaleEquiv {R : ℝ} (hR : R ≠ 0) (v : E) :
    adjoint (scaleEquiv (E := E) R hR : E →L[ℝ] E) v = R • v := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [adjoint_inner_left, ContinuousLinearEquiv.coe_coe, scaleEquiv_apply, inner_smul_right,
    real_inner_smul_left]

private theorem adjoint_scaleEquiv_symm {R : ℝ} (hR : R ≠ 0) (v : E) :
    adjoint ((scaleEquiv (E := E) R hR).symm : E →L[ℝ] E) v = R⁻¹ • v := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [adjoint_inner_left, ContinuousLinearEquiv.coe_coe, scaleEquiv_symm_apply, inner_smul_right,
    real_inner_smul_left]

omit [FiniteDimensional ℝ E] in
/-- `T y ∈ ball z (rR) ↔ y ∈ ball 0 r` for `T y = z + R y`, `R > 0`. -/
private theorem mem_ball_affine_iff {z y : E} {R r : ℝ} (hR : 0 < R) :
    z + R • y ∈ ball z (r * R) ↔ y ∈ ball (0 : E) r := by
  rw [mem_ball, mem_ball, dist_eq_norm, add_sub_cancel_left, dist_zero_right, norm_smul,
    Real.norm_of_nonneg hR.le, mul_comm r]
  exact mul_lt_mul_iff_right₀ hR

omit [FiniteDimensional ℝ E] in
private theorem preimage_ball_affine {z : E} {R r : ℝ} (hR : 0 < R) :
    (fun y ↦ z + R • y) ⁻¹' ball z (r * R) = ball (0 : E) r := by
  ext y; exact mem_ball_affine_iff hR

end Helpers

variable (E) [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Moser's Harnack inequality at unit scale**: `Div.HarnackStatement E` with centre `0` and
radius `1`. -/
@[expose] def HarnackUnitStatement : Prop :=
  2 ≤ Module.finrank ℝ E → ∀ {lam Λ ν : ℝ}, 0 < lam → lam ≤ Λ → 0 ≤ ν →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a : E → E →L[ℝ] E) (b c F : E → E) (w : E → ℝ),
      AEStronglyMeasurable a (volume.restrict (ball (0 : E) 4)) →
      IsUniformlyElliptic lam Λ a (ball (0 : E) 4) →
      AEStronglyMeasurable b (volume.restrict (ball (0 : E) 4)) →
      AEStronglyMeasurable c (volume.restrict (ball (0 : E) 4)) →
      (∀ y ∈ ball (0 : E) 4, ‖b y‖ ≤ ν ∧ ‖c y‖ ≤ ν) →
      (∃ K, LipschitzOnWith K w (ball (0 : E) 4)) →
      (∀ y ∈ ball (0 : E) 4, 0 ≤ w y) →
      AEStronglyMeasurable F (volume.restrict (ball (0 : E) 4)) →
      (∃ MF : ℝ, ∀ y ∈ ball (0 : E) 4, ‖F y‖ ≤ MF) →
      IsWeakSolOnField a (fun y ↦ -(w y • b y)) (fun y ↦ ⟪c y, F y⟫) (ball (0 : E) 4) w F →
      ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1, w x ≤ C * w x'

variable {E}

/-- The affine map `y ↦ z + R y` is quasi-measure-preserving between the restrictions of Lebesgue
measure to `T⁻¹ s` and `s`. -/
private theorem quasiMeasurePreserving_affine_restrict {z : E} {R : ℝ} (hR : R ≠ 0) {s : Set E}
    (hs : MeasurableSet s) :
    QuasiMeasurePreserving (fun y ↦ z + R • y)
      (volume.restrict ((fun y ↦ z + R • y) ⁻¹' s)) (volume.restrict s) := by
  have hT : QuasiMeasurePreserving (fun y : E ↦ z + R • y) volume volume :=
    (measurePreserving_add_left volume z).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hR)
  have hmeas : Measurable fun y : E ↦ z + R • y :=
    (measurable_const_add z).comp (measurable_const_smul R)
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [← Measure.restrict_map hmeas hs]
  exact hT.absolutelyContinuous.restrict s

omit [MeasurableSpace E] [BorelSpace E] in
/-- Chain rule for the rescaling: `∇(w ∘ T)(y) = R ∇w(T y)`. -/
private theorem hasGradientAt_comp_affine {w : E → ℝ} {z y g : E} {R : ℝ}
    (h : HasGradientAt w g (z + R • y)) :
    HasGradientAt (fun y ↦ w (z + R • y)) (R • g) y := by
  have hT : HasFDerivAt (fun y : E ↦ z + R • y) (R • ContinuousLinearMap.id ℝ E) y :=
    ((hasFDerivAt_id y).const_smul R).const_add z
  have := h.hasFDerivAt.comp y hT
  refine HasFDerivAt.congr_fderiv this ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-- **Reduction to unit scale.** The unit-scale Harnack inequality implies the Harnack inequality
on every ball, with the same constant. -/
theorem harnackStatement_of_unit (h : HarnackUnitStatement E) : HarnackStatement E := by
  intro hd lam Λ ν hlam hle hν
  obtain ⟨C, hC1, hC⟩ := h hd hlam hle hν
  refine ⟨C, hC1, ?_⟩
  intro z R a b c F w hR ha hell hb hc hbc hLip hw0 hF hMF hsol x hx x' hx'
  have hR0 : R ≠ 0 := hR.ne'
  set T : E → E := fun y ↦ z + R • y with hTdef
  have hpre : T ⁻¹' ball z (4 * R) = ball (0 : E) 4 := preimage_ball_affine hR
  have hmem : ∀ y ∈ ball (0 : E) 4, T y ∈ ball z (4 * R) := fun y hy ↦
    (mem_ball_affine_iff hR).2 hy
  have hqmp : QuasiMeasurePreserving T (volume.restrict (ball (0 : E) 4))
      (volume.restrict (ball z (4 * R))) := by
    have := quasiMeasurePreserving_affine_restrict (z := z) hR0 (s := ball z (4 * R))
      measurableSet_ball
    rwa [hpre] at this
  -- the unit-scale data
  have key := hC (fun y ↦ a (T y)) (fun y ↦ R • b (T y)) (fun y ↦ R • c (T y))
    (fun y ↦ R • F (T y)) (fun y ↦ w (T y))
    (ha.comp_quasiMeasurePreserving hqmp)
    (fun y hy ↦ hell _ (hmem y hy))
    ((hb.comp_quasiMeasurePreserving hqmp).const_smul R)
    ((hc.comp_quasiMeasurePreserving hqmp).const_smul R)
    (fun y hy ↦ by
      obtain ⟨h1, h2⟩ := hbc _ (hmem y hy)
      have e : R * (ν / R) = ν := by field_simp
      refine ⟨?_, ?_⟩ <;>
        rw [norm_smul, Real.norm_of_nonneg hR.le, ← e] <;>
        exact mul_le_mul_of_nonneg_left (by assumption) hR.le)
    (by
      obtain ⟨K, hK⟩ := hLip
      exact ⟨_, hK.comp ((IsometryEquiv.addLeft z).isometry.lipschitzWith.comp
        (lipschitzWith_smul (β := E) R)).lipschitzOnWith (fun y hy ↦ hmem y hy)⟩)
    (fun y hy ↦ hw0 _ (hmem y hy))
    ((hF.comp_quasiMeasurePreserving hqmp).const_smul R)
    (by
      obtain ⟨MF, hMF⟩ := hMF
      refine ⟨R * MF, fun y hy ↦ ?_⟩
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_le_mul_of_nonneg_left (hMF _ (hmem y hy)) hR.le)
    ⟨hqmp.ae hsol.1 |>.mono fun y hy ↦ hasGradientAt_comp_affine hy, ?_⟩
  · -- pull the conclusion back
    have hback : ∀ p ∈ ball z R, R⁻¹ • (p - z) ∈ ball (0 : E) 1 ∧ T (R⁻¹ • (p - z)) = p := by
      intro p hp
      have hTp : T (R⁻¹ • (p - z)) = p := by
        simp only [hTdef, smul_smul, mul_inv_cancel₀ hR0, one_smul, add_sub_cancel]
      refine ⟨?_, hTp⟩
      rw [← mem_ball_affine_iff (z := z) hR, one_mul]
      change T _ ∈ _
      rwa [hTp]
    obtain ⟨hx1, hx2⟩ := hback x hx
    obtain ⟨hx1', hx2'⟩ := hback x' hx'
    have := key _ hx1 _ hx1'
    simp only [hx2, hx2'] at this
    exact this
  · -- the rescaled weak identity
    intro φ hφ
    have hT := hsol.2.comp_affine (scaleEquiv R hR0) z
    simp only [scaleEquiv_apply] at hT
    rw [hpre] at hT
    have h1 := hT φ hφ
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      adjoint_scaleEquiv, adjoint_scaleEquiv_symm, scaleEquiv_symm_apply] at h1
    have e1 : ∀ y, ⟪a (T y) (R • F (T y)), ∇ φ y⟫ =
        R ^ 2 * ⟪R⁻¹ • a (z + R • y) (R⁻¹ • R • F (z + R • y)), ∇ φ y⟫ := fun y ↦ by
      simp only [hTdef, map_smul, inner_smul_left, smul_smul, inv_mul_cancel₀ hR0, one_smul,
        RCLike.conj_to_real]
      field_simp
    have e2 : ∀ y, ⟪-(w (T y) • R • b (T y)), ∇ φ y⟫ =
        R ^ 2 * ⟪R⁻¹ • -(w (z + R • y) • b (z + R • y)), ∇ φ y⟫ := fun y ↦ by
      simp only [hTdef, inner_smul_left, inner_neg_left, smul_comm (w _) R, RCLike.conj_to_real]
      field_simp
    have e3 : ∀ y, ⟪R • c (T y), R • F (T y)⟫ * φ y =
        R ^ 2 * (⟪c (z + R • y), F (z + R • y)⟫ * φ y) := fun y ↦ by
      simp only [hTdef, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    simp only [e1, e2, e3, integral_const_mul]
    rw [h1, mul_add]

end BasicElliptic.Div
