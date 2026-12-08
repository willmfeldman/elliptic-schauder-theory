/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Div.Reflection
public import BasicElliptic.Div.Interior.PointDecay

/-!
# Odd reflection of Dirichlet weak solutions

Let `ν` be a unit vector, `x` a point of the flat part, `R = reflect ν` and
`B⁺ = halfBall ν x r`.

* `BasicElliptic.Div.oddReflectField ν G`: `G` on the half space, `-R (G (R y))` off it. Off the
  flat part, `∇ (oddExt ν w) = oddReflectField ν (∇w)` (`hasGradientAt_oddExt`).
* `BasicElliptic.Div.lipschitzOnWith_oddExt`: if `w` is `K`-Lipschitz on `B⁺` and vanishes on the
  flat part, then `oddExt ν w` is `K`-Lipschitz on `closedBall x r`; hence
  `isWeakCurlFree_oddReflectField`: the odd reflection of `∇w` is weakly curl-free on `ball x r`
  for `w ∈ C¹(B⁺)` vanishing on the flat part.
* `BasicElliptic.Div.IsDirichletSolOn.oddReflect`: if `w` is a Dirichlet weak solution on `B⁺`
  with zero boundary datum and bounded measurable `a`, `G`, `f` (no continuity, no symmetry), then
  `oddExt ν w` is a weak solution on `ball x r` with gradient field
  `oddReflectField ν (gradientWithin w B⁺)`, for the data `reflectCoeff ν a`,
  `oddReflectField ν G`, `oddExt ν f`.
* Pointwise bounds (`norm_oddReflectField_le`, `norm_oddReflectField_sub_le`,
  `norm_oddReflectField_le_mul`, `abs_oddExt_le`, `norm_reflectCoeff_le`) and measurability
  (`aestronglyMeasurable_oddReflectField`, `aestronglyMeasurable_oddExt`) of the reflected data.
* `BasicElliptic.Div.setIntegral_inner_reflectCoeff_skew_eq_zero`: for a skew `K`, the
  piecewise-constant skew field `K_s = reflectCoeff ν (fun _ ↦ K)` (`K` above, `R K R` below)
  satisfies `∫_{ball x r} ⟪K_s F̌, ∇φ⟫ = 0` for `F̌ = oddReflectField ν (gradientWithin w B⁺)` and
  `φ ∈ C_c^∞(ball x r)`. This is the hypothesis of `campanato_decay_at_point_skewField`.

## Proof

* **Weak identity.** Split `ball x r` into `ball ∩ {⟪·, ν⟫ ≥ 0}` and the reflected open upper
  half (`setIntegral_ball_eq_halfBall_add_reflect`). On the lower half,
  `R a(z) R (-R ∇w(z)) = -R a(z) ∇w(z)`, `-R G(z)` and `-f(z)` appear, and
  `⟪R u, ∇φ(R z)⟫ = ⟪u, ∇(φ ∘ R)(z)⟫`. So the reflected identity for `φ` is the half-ball identity
  for `φ - φ ∘ R ∈ C¹_c(ball x r)`, which vanishes on the flat part, as the Dirichlet notion
  requires.
* **Lipschitz bound.** With `p = y - ⟪y, ν⟫ ν ∈ B⁺ ∩ flatPart ν`, `|w(y)| = |w(y) - w(p)| ≤
  K ⟪y, ν⟫`; for `y` above and `z` below the flat part,
  `|w(y) + w(R z)| ≤ K (⟪y, ν⟫ - ⟪z, ν⟫) ≤ K |y - z|`. Curl-freeness then follows from
  `Div.isWeakCurlFree_of_lipschitzOnWith`.
* **Skew part.** Write `K₁ = (K + R K R) / 2`, `K₂ = (K - R K R) / 2`, both skew. With the even
  reflection `F^e = reflectField ν ∇w` (equal to `F̌` above and to `-F̌` below),
  `K_s F̌ = K₁ F̌ + K₂ F^e` pointwise. Both `F̌` and `F^e` are weakly curl-free and bounded, so
  `setIntegral_inner_skew_eq_zero` kills both terms.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, Pisa, 2012.

## Provenance

New (W. M. Feldman).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter RealInnerProductSpace
open scoped Gradient Topology

namespace BasicElliptic.Div

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The odd reflection of a vector field -/

/-- Odd reflection of a vector field: `G` on the half space, `-R (G (R y))` off it
(`R = reflect ν`). Off the flat part, `∇ (oddExt ν w) = oddReflectField ν (∇w)`. -/
def oddReflectField (ν : E) (G : E → E) (y : E) : E :=
  if 0 ≤ ⟪y, ν⟫ then G y else -reflect ν (G (reflect ν y))

/-- On the half space the odd reflection is the field itself. -/
theorem oddReflectField_of_nonneg {ν y : E} (G : E → E) (h : 0 ≤ ⟪y, ν⟫) :
    oddReflectField ν G y = G y := by
  simp only [oddReflectField, h, ite_true]

/-- Below the flat part the odd reflection is `-R (G (R y))`. -/
theorem oddReflectField_of_neg {ν y : E} (G : E → E) (h : ⟪y, ν⟫ < 0) :
    oddReflectField ν G y = -reflect ν (G (reflect ν y)) := by
  simp only [oddReflectField, not_le.2 h, ite_false]

/-- Below the flat part the odd reflection is minus the even reflection. -/
theorem oddReflectField_eq_neg_reflectField {ν y : E} (G : E → E) (h : ⟪y, ν⟫ < 0) :
    oddReflectField ν G y = -reflectField ν G y := by
  rw [oddReflectField_of_neg G h]
  simp only [reflectField, not_le.2 h, ite_false]

/-- The odd reflection of the zero field is zero. -/
@[simp] theorem oddReflectField_zero (ν : E) : oddReflectField ν (0 : E → E) = 0 := by
  funext y
  by_cases h : 0 ≤ ⟪y, ν⟫ <;> simp [oddReflectField, h]

/-- The odd reflection is additive: it commutes with subtraction. -/
theorem oddReflectField_sub (ν : E) (G H : E → E) :
    oddReflectField ν (G - H) = oddReflectField ν G - oddReflectField ν H := by
  funext y
  by_cases h : 0 ≤ ⟪y, ν⟫
  · simp [oddReflectField, h]
  · simp only [oddReflectField, h, ite_false, Pi.sub_apply, map_sub]
    abel

/-- On the half space the odd extension is the function itself. -/
theorem oddExt_of_nonneg {ν y : E} (h : E → ℝ) (hy : 0 ≤ ⟪y, ν⟫) : oddExt ν h y = h y := by
  simp only [oddExt, hy, ite_true]

/-- Below the flat part the odd extension is `-h (R y)`. -/
theorem oddExt_of_neg {ν y : E} (h : E → ℝ) (hy : ⟪y, ν⟫ < 0) :
    oddExt ν h y = -h (reflect ν y) := by
  simp only [oddExt, not_le.2 hy, ite_false]

/-! ### Pointwise bounds -/

/-- Sup bounds pass to the odd reflection of a field. -/
theorem norm_oddReflectField_le {ν x : E} {r M : ℝ} {G : E → E} (hν : ‖ν‖ = 1)
    (hx : ⟪x, ν⟫ = 0) (hG : ∀ y ∈ halfBall ν x r, ‖G y‖ ≤ M) :
    ∀ y ∈ ball x r, ‖oddReflectField ν G y‖ ≤ M := by
  intro y hy
  by_cases h : 0 ≤ ⟪y, ν⟫
  · rw [oddReflectField_of_nonneg G h]
    exact hG y ⟨ball_subset_closedBall hy, h⟩
  · rw [oddReflectField_of_neg G (not_le.1 h), norm_neg, LinearIsometryEquiv.norm_map]
    exact hG _ ⟨ball_subset_closedBall ((reflect_mem_ball hν hx).2 hy), by
      rw [mem_halfSpace, inner_reflect hν]; linarith [not_le.1 h]⟩

/-- The odd reflection keeps a pointwise Hölder bound at a centre on the flat part, relative to
the odd reflection of a constant `g₀`. -/
theorem norm_oddReflectField_sub_le {ν x g₀ : E} {r K α : ℝ} {G : E → E} (hν : ‖ν‖ = 1)
    (hx : ⟪x, ν⟫ = 0) (hG : ∀ y ∈ halfBall ν x r, ‖G y - g₀‖ ≤ K * dist y x ^ α) :
    ∀ y ∈ ball x r,
      ‖oddReflectField ν G y - oddReflectField ν (fun _ ↦ g₀) y‖ ≤ K * dist y x ^ α := by
  intro y hy
  by_cases h : 0 ≤ ⟪y, ν⟫
  · rw [oddReflectField_of_nonneg G h, oddReflectField_of_nonneg _ h]
    exact hG y ⟨ball_subset_closedBall hy, h⟩
  · have hRy : reflect ν y ∈ halfBall ν x r :=
      ⟨ball_subset_closedBall ((reflect_mem_ball hν hx).2 hy), by
        rw [mem_halfSpace, inner_reflect hν]; linarith [not_le.1 h]⟩
    rw [oddReflectField_of_neg G (not_le.1 h), oddReflectField_of_neg _ (not_le.1 h),
      neg_sub_neg, ← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev,
      ← dist_reflect_eq hν hx y]
    exact hG _ hRy

/-- A field vanishing at the centre to order `α` keeps this bound after odd reflection. -/
theorem norm_oddReflectField_le_mul {ν x : E} {r K α : ℝ} {G : E → E} (hν : ‖ν‖ = 1)
    (hx : ⟪x, ν⟫ = 0) (hG : ∀ y ∈ halfBall ν x r, ‖G y‖ ≤ K * dist y x ^ α) :
    ∀ y ∈ ball x r, ‖oddReflectField ν G y‖ ≤ K * dist y x ^ α := by
  intro y hy
  have h := norm_oddReflectField_sub_le (g₀ := 0) hν hx (fun z hz ↦ by
    rw [sub_zero]; exact hG z hz) y hy
  have h0 : oddReflectField ν (fun _ ↦ (0 : E)) y = 0 := by
    by_cases h : 0 ≤ ⟪y, ν⟫ <;> simp [oddReflectField, h]
  rwa [h0, sub_zero] at h

/-- Sup bounds pass to the odd extension of a function. -/
theorem abs_oddExt_le {ν x : E} {r M : ℝ} {f : E → ℝ} (hν : ‖ν‖ = 1) (hx : ⟪x, ν⟫ = 0)
    (hf : ∀ y ∈ halfBall ν x r, |f y| ≤ M) : ∀ y ∈ ball x r, |oddExt ν f y| ≤ M := by
  intro y hy
  by_cases h : 0 ≤ ⟪y, ν⟫
  · rw [oddExt_of_nonneg f h]
    exact hf y ⟨ball_subset_closedBall hy, h⟩
  · rw [oddExt_of_neg f (not_le.1 h), abs_neg]
    exact hf _ ⟨ball_subset_closedBall ((reflect_mem_ball hν hx).2 hy), by
      rw [mem_halfSpace, inner_reflect hν]; linarith [not_le.1 h]⟩

/-- Sup bounds pass to the reflected coefficient. -/
theorem norm_reflectCoeff_le {ν x : E} {r Λ : ℝ} {a : E → E →L[ℝ] E} (hν : ‖ν‖ = 1)
    (hx : ⟪x, ν⟫ = 0) (ha : ∀ y ∈ halfBall ν x r, ‖a y‖ ≤ Λ) :
    ∀ y ∈ ball x r, ‖reflectCoeff ν a y‖ ≤ Λ := by
  intro y hy
  by_cases h : 0 ≤ ⟪y, ν⟫
  · simp only [reflectCoeff, h, ite_true]
    exact ha y ⟨ball_subset_closedBall hy, h⟩
  · simp only [reflectCoeff, h, ite_false]
    have hRy : reflect ν y ∈ halfBall ν x r :=
      ⟨ball_subset_closedBall ((reflect_mem_ball hν hx).2 hy), by
        rw [mem_halfSpace, inner_reflect hν]; linarith [not_le.1 h]⟩
    set Rc : E →L[ℝ] E := (reflect ν : E →L[ℝ] E)
    have hRn : ‖Rc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]; exact (LinearIsometryEquiv.norm_map _ v).le
    calc ‖Rc ∘L a (reflect ν y) ∘L Rc‖ ≤ ‖Rc‖ * (‖a (reflect ν y)‖ * ‖Rc‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖a (reflect ν y)‖ * 1) := by gcongr
      _ ≤ Λ := by rw [one_mul, mul_one]; exact ha _ hRy

/-! ### The gradient of the odd extension and its Lipschitz bound -/

variable [FiniteDimensional ℝ E]

/-- Off the flat part, the odd reflection of the within-gradient is the gradient of the odd
extension. -/
theorem hasGradientAt_oddExt {ν x y : E} {r : ℝ} {w : E → ℝ} (hν : ‖ν‖ = 1) (hx : ⟪x, ν⟫ = 0)
    (hw : ContDiffOn ℝ 1 w (halfBall ν x r)) (hyB : y ∈ ball x r) (hyF : y ∉ flatPart ν) :
    HasGradientAt (oddExt ν w) (oddReflectField ν (gradientWithin w (halfBall ν x r)) y) y := by
  set R := reflect ν with hR
  set gW := gradientWithin w (halfBall ν x r)
  rcases lt_or_gt_of_ne (show ⟪y, ν⟫ ≠ 0 from hyF) with hneg | hpos
  · have hRy : R y ∈ ball x r ∩ openHalfSpace ν :=
      ⟨(reflect_mem_ball hν hx).2 hyB, by
        rw [mem_openHalfSpace, hR, inner_reflect hν]; linarith⟩
    have h1 := hasGradientAt_comp_reflect ν (hasGradientAt_of_mem_ball_inter hw hRy)
    have h2 : HasGradientAt (fun z ↦ -w (R z)) (-R (gW (R y))) y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hasGradientAt_iff_hasFDerivAt.1 h1).neg
    have hev : oddExt ν w =ᶠ[𝓝 y] fun z ↦ -w (R z) := by
      filter_upwards [(isOpen_lt (continuous_id.inner continuous_const)
        continuous_const).mem_nhds hneg] with z hz
      exact oddExt_of_neg w hz
    rw [oddReflectField_of_neg gW hneg]
    exact HasFDerivAt.congr_of_eventuallyEq h2 hev
  · have h1 := hasGradientAt_of_mem_ball_inter hw ⟨hyB, hpos⟩
    have hev : oddExt ν w =ᶠ[𝓝 y] w := by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_id.inner continuous_const)).mem_nhds hpos] with z hz
      exact oddExt_of_nonneg w hz.le
    rw [oddReflectField_of_nonneg gW hpos.le]
    exact HasFDerivAt.congr_of_eventuallyEq h1 hev

omit [FiniteDimensional ℝ E] in
/-- A Lipschitz function on the half ball vanishing on the flat part grows at most linearly in
the distance `⟪y, ν⟫` to the flat part. -/
theorem abs_le_mul_inner_of_lipschitzOnWith {ν x y : E} {r : ℝ} {w : E → ℝ} {K : NNReal}
    (hν : ‖ν‖ = 1) (hx : ⟪x, ν⟫ = 0) (hK : LipschitzOnWith K w (halfBall ν x r))
    (hw0 : ∀ y ∈ halfBall ν x r ∩ flatPart ν, w y = 0) (hy : y ∈ halfBall ν x r) :
    |w y| ≤ K * ⟪y, ν⟫ := by
  set p := y - ⟪y, ν⟫ • ν with hp
  have hpflat : ⟪p, ν⟫ = 0 := by
    rw [hp, inner_sub_left, real_inner_smul_left, real_inner_self_of_norm_eq_one hν, mul_one,
      sub_self]
  have hRy : reflect ν y ∈ closedBall x r := by
    rw [mem_closedBall, dist_reflect_eq hν hx]; exact hy.1
  have hpmid : p = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • reflect ν y := by
    rw [hp, reflect_apply hν]; module
  have hpB : p ∈ halfBall ν x r :=
    ⟨hpmid ▸ (convex_closedBall x r) hy.1 hRy (by norm_num) (by norm_num) (by norm_num),
      mem_halfSpace.2 hpflat.ge⟩
  have hy0 : 0 ≤ ⟪y, ν⟫ := hy.2
  have hdist : dist y p = ⟪y, ν⟫ := by
    rw [dist_eq_norm, hp, sub_sub_cancel, norm_smul, hν, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hy0]
  have h := hK.dist_le_mul y hy p hpB
  rwa [hw0 p ⟨hpB, hpflat⟩, Real.dist_eq, sub_zero, hdist] at h

omit [FiniteDimensional ℝ E] in
/-- **The odd extension is Lipschitz.** If `w` is `K`-Lipschitz on `halfBall ν x r` (`x` on the
flat part) and vanishes on the flat part, then `oddExt ν w` is `K`-Lipschitz on
`closedBall x r`. -/
theorem lipschitzOnWith_oddExt {ν x : E} {r : ℝ} {w : E → ℝ} {K : NNReal} (hν : ‖ν‖ = 1)
    (hx : ⟪x, ν⟫ = 0) (hK : LipschitzOnWith K w (halfBall ν x r))
    (hw0 : ∀ y ∈ halfBall ν x r ∩ flatPart ν, w y = 0) :
    LipschitzOnWith K (oddExt ν w) (closedBall x r) := by
  have hlow : ∀ z ∈ closedBall x r, ⟪z, ν⟫ < 0 → reflect ν z ∈ halfBall ν x r := fun z hz h ↦
    ⟨by rw [mem_closedBall, dist_reflect_eq hν hx]; exact hz, by
      rw [mem_halfSpace, inner_reflect hν]; linarith⟩
  have mixed : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, 0 ≤ ⟪y, ν⟫ → ⟪z, ν⟫ < 0 →
      dist (oddExt ν w y) (oddExt ν w z) ≤ K * dist y z := by
    intro y hy z hz hy0 hz0
    rw [oddExt_of_nonneg w hy0, oddExt_of_neg w hz0, Real.dist_eq, sub_neg_eq_add]
    have h1 := abs_le_mul_inner_of_lipschitzOnWith hν hx hK hw0 ⟨hy, hy0⟩
    have h2 := abs_le_mul_inner_of_lipschitzOnWith hν hx hK hw0 (hlow z hz hz0)
    rw [inner_reflect hν] at h2
    have h3 : ⟪y, ν⟫ - ⟪z, ν⟫ ≤ dist y z := by
      rw [← inner_sub_left, dist_eq_norm]
      exact (real_inner_le_norm _ _).trans (by rw [hν, mul_one])
    calc |w y + w (reflect ν z)| ≤ |w y| + |w (reflect ν z)| := abs_add_le _ _
      _ ≤ K * ⟪y, ν⟫ + K * -⟪z, ν⟫ := add_le_add h1 h2
      _ = K * (⟪y, ν⟫ - ⟪z, ν⟫) := by ring
      _ ≤ K * dist y z := mul_le_mul_of_nonneg_left h3 K.coe_nonneg
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  by_cases hy0 : 0 ≤ ⟪y, ν⟫ <;> by_cases hz0 : 0 ≤ ⟪z, ν⟫
  · rw [oddExt_of_nonneg w hy0, oddExt_of_nonneg w hz0]
    exact hK.dist_le_mul y ⟨hy, hy0⟩ z ⟨hz, hz0⟩
  · exact mixed y hy z hz hy0 (not_le.1 hz0)
  · rw [dist_comm, dist_comm y]
    exact mixed z hz y hy hz0 (not_le.1 hy0)
  · rw [oddExt_of_neg w (not_le.1 hy0), oddExt_of_neg w (not_le.1 hz0), dist_neg_neg,
      ← (reflect ν).dist_map y z]
    exact hK.dist_le_mul _ (hlow y hy (not_le.1 hy0)) _ (hlow z hz (not_le.1 hz0))

variable [MeasurableSpace E] [BorelSpace E]

/-- **Curl-freeness of the odd reflection of the gradient**. If `w ∈ C¹(halfBall ν x r)`
vanishes on the flat part (`x` on the flat part), then
`oddReflectField ν (gradientWithin w _)` is weakly curl-free on `ball x r`: it is the a.e.
gradient of the Lipschitz function `oddExt ν w`. -/
theorem isWeakCurlFree_oddReflectField {ν x : E} {r : ℝ} {w : E → ℝ} (hν : ‖ν‖ = 1)
    (hx : ⟪x, ν⟫ = 0) (hw : ContDiffOn ℝ 1 w (halfBall ν x r))
    (hw0 : ∀ y ∈ halfBall ν x r ∩ flatPart ν, w y = 0) :
    IsWeakCurlFree (oddReflectField ν (gradientWithin w (halfBall ν x r))) (ball x r) := by
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hν
  obtain ⟨K, hK⟩ := hw.exists_lipschitzOnWith one_ne_zero (convex_halfBall ν x r)
    (isCompact_halfBall ν x r)
  refine isWeakCurlFree_of_lipschitzOnWith (lipschitzOnWith_oddExt hν hx hK hw0) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (volume_flatPart hν0))] with y hyB hyF
  exact hasGradientAt_oddExt hν hx hw hyB hyF

/-! ### Measurability of the reflected data -/

/-- The odd reflection of an a.e.-strongly measurable field is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_oddReflectField {ν x : E} {r : ℝ} (hν : ‖ν‖ = 1)
    (hx : ⟪x, ν⟫ = 0) {G : E → E}
    (hG : AEStronglyMeasurable G (volume.restrict (halfBall ν x r))) :
    AEStronglyMeasurable (oddReflectField ν G) (volume.restrict (ball x r)) :=
  aestronglyMeasurable_reflect hν hx (T := fun v ↦ -reflect ν v) (reflect ν).continuous.neg hG

/-- The odd extension of an a.e.-strongly measurable function is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_oddExt {ν x : E} {r : ℝ} (hν : ‖ν‖ = 1) (hx : ⟪x, ν⟫ = 0)
    {f : E → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (halfBall ν x r))) :
    AEStronglyMeasurable (oddExt ν f) (volume.restrict (ball x r)) :=
  aestronglyMeasurable_reflect hν hx (T := fun t : ℝ ↦ -t) continuous_neg hf

/-! ### Odd reflection of a Dirichlet solution -/

/-- **Odd reflection with measurable coefficients.** If `x` lies on the flat part and `w` is a
Dirichlet weak solution on `halfBall ν x r` with zero boundary datum and bounded measurable
`a`, `G`, `f` (no continuity, no symmetry), then `oddExt ν w` is a weak solution on `ball x r`
with gradient field `oddReflectField ν (gradientWithin w _)`, for the reflected data
`reflectCoeff ν a`, `oddReflectField ν G`, `oddExt ν f`. -/
theorem IsDirichletSolOn.oddReflect {ν x : E} {r Λ MG Mf : ℝ} {a : E → E →L[ℝ] E}
    {G : E → E} {f w : E → ℝ} (hν : ‖ν‖ = 1) (hr : 0 < r) (hx : ⟪x, ν⟫ = 0)
    (ha : AEStronglyMeasurable a (volume.restrict (halfBall ν x r)))
    (haΛ : ∀ y ∈ halfBall ν x r, ‖a y‖ ≤ Λ)
    (hG : AEStronglyMeasurable G (volume.restrict (halfBall ν x r)))
    (hGM : ∀ y ∈ halfBall ν x r, ‖G y‖ ≤ MG)
    (hf : AEStronglyMeasurable f (volume.restrict (halfBall ν x r)))
    (hfM : ∀ y ∈ halfBall ν x r, |f y| ≤ Mf)
    (hsol : IsDirichletSolOn ν a G f 0 x r w) :
    IsWeakSolOnField (reflectCoeff ν a) (oddReflectField ν G) (oddExt ν f) (ball x r)
      (oddExt ν w) (oddReflectField ν (gradientWithin w (halfBall ν x r))) := by
  set R := reflect ν with hR
  set B := halfBall ν x r with hB
  set gW := gradientWithin w B with hgW
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hν
  have hxr : -r < ⟪x, ν⟫ := by rw [hx]; linarith
  have hBm : MeasurableSet B := measurableSet_halfBall ν x r
  have hgc : ContinuousOn gW B := continuousOn_gradientWithin_halfBall hν hr hxr hsol.1
  obtain ⟨Mw, hMw⟩ := (isCompact_halfBall ν x r).exists_bound_of_continuousOn hgc
  -- lower half: `R y` lies in the open upper half
  have hlow : ∀ z ∈ ball x r ∩ openHalfSpace ν, ¬ 0 ≤ ⟪R z, ν⟫ := fun z hz ↦ by
    rw [hR, inner_reflect hν, not_le, neg_neg_iff_pos]; exact hz.2
  have hupB : ball x r ∩ openHalfSpace ν ⊆ B := fun z hz ↦
    ⟨ball_subset_closedBall hz.1, mem_halfSpace.2 (mem_openHalfSpace.1 hz.2).le⟩
  have hupB' : ball x r ∩ halfSpace ν ⊆ B := fun z hz ↦ ⟨ball_subset_closedBall hz.1, hz.2⟩
  refine ⟨?_, ?_⟩
  · -- the odd reflected field is the gradient of the odd extension off the flat part
    have hnull : ∀ᵐ y ∂(volume : Measure E), y ∉ flatPart ν :=
      measure_eq_zero_iff_ae_notMem.1 (volume_flatPart hν0)
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hnull] with y hyB hyF
    exact hasGradientAt_oddExt hν hx hsol.1 hyB hyF
  · intro φ hφ
    -- integrability of the three integrands against a test function on the half ball
    have hint : ∀ χ : E → ℝ, IsTestFn (ball x r) χ →
        IntegrableOn (fun y ↦ ⟪a y (gW y), ∇ χ y⟫) B ∧
        IntegrableOn (fun y ↦ ⟪G y, ∇ χ y⟫) B ∧ IntegrableOn (fun y ↦ f y * χ y) B := by
      intro χ hχ
      have hχc : Continuous (∇ χ) :=
        (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ.1.continuous_fderiv one_ne_zero)
      obtain ⟨Mχ, hMχ⟩ := (isCompact_halfBall ν x r).exists_bound_of_continuousOn
        hχc.continuousOn
      obtain ⟨Mχ', hMχ'⟩ := (isCompact_halfBall ν x r).exists_bound_of_continuousOn
        hχ.1.continuous.continuousOn
      have hgm : AEStronglyMeasurable gW (volume.restrict B) := hgc.aestronglyMeasurable hBm
      have hχm : AEStronglyMeasurable (∇ χ) (volume.restrict B) := hχc.aestronglyMeasurable
      refine ⟨?_, ?_, ?_⟩
      · refine integrableOn_halfBall_of_bound (M := Λ * Mw * Mχ) ?_ fun y hy ↦ ?_
        · have h : AEStronglyMeasurable (fun y ↦ a y (gW y)) (volume.restrict B) :=
            (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ ha hgm
          exact h.inner hχm
        · calc ‖⟪a y (gW y), ∇ χ y⟫‖ ≤ ‖a y (gW y)‖ * ‖∇ χ y‖ := by
                rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
            _ ≤ (‖a y‖ * ‖gW y‖) * ‖∇ χ y‖ :=
                mul_le_mul_of_nonneg_right ((a y).le_opNorm _) (norm_nonneg _)
            _ ≤ (Λ * Mw) * Mχ := by
                have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (haΛ y hy)
                have hMw0 : 0 ≤ Mw := (norm_nonneg _).trans (hMw y hy)
                exact mul_le_mul (mul_le_mul (haΛ y hy) (hMw y hy) (norm_nonneg _) hΛ)
                  (hMχ y hy) (norm_nonneg _) (mul_nonneg hΛ hMw0)
      · refine integrableOn_halfBall_of_bound (M := MG * Mχ) (hG.inner hχm) fun y hy ↦ ?_
        calc ‖⟪G y, ∇ χ y⟫‖ ≤ ‖G y‖ * ‖∇ χ y‖ := by
              rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
          _ ≤ MG * Mχ := mul_le_mul (hGM y hy) (hMχ y hy) (norm_nonneg _)
              ((norm_nonneg _).trans (hGM y hy))
      · refine integrableOn_halfBall_of_bound (M := Mf * Mχ')
          (hf.mul hχ.1.continuous.aestronglyMeasurable) fun y hy ↦ ?_
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hfM y hy) (hMχ' y hy) (norm_nonneg _) ((abs_nonneg _).trans (hfM y hy))
    -- the reflected test function and the Dirichlet test `ψ = φ - φ ∘ R`
    set φR : E → ℝ := fun z ↦ φ (R z) with hφRdef
    have hφR : IsTestFn (ball x r) φR := IsTestFn.comp_reflect hν hx hφ
    have hgradR : ∀ z, ∇ φR z = R (∇ φ (R z)) := fun z ↦
      (hasGradientAt_comp_reflect ν
        ((hφ.1.differentiable one_ne_zero (R z)).hasGradientAt)).gradient
    set ψ : E → ℝ := fun z ↦ φ z - φR z with hψdef
    have hψ : IsTestFn (ball x r) ψ := by
      refine ⟨hφ.1.sub hφR.1, hφ.2.1.sub hφR.2.1, ?_⟩
      exact (tsupport_sub φ φR).trans (union_subset hφ.2.2 hφR.2.2)
    have hψ0 : ∀ y ∈ flatPart ν, ψ y = 0 := fun y hy ↦ by
      simp only [hψdef, hφRdef, hR, reflect_eq_self_of_mem_flatPart hν hy, sub_self]
    have hgradψ : ∀ z, ∇ ψ z = ∇ φ z - ∇ φR z := fun z ↦ by
      simp only [gradient, hψdef]
      rw [fderiv_fun_sub (hφ.1.differentiable one_ne_zero z) (hφR.1.differentiable one_ne_zero z),
        map_sub]
    obtain ⟨hA1, hG1, hF1⟩ := hint φ hφ
    obtain ⟨hA2, hG2, hF2⟩ := hint φR hφR
    have hdir := hsol.2.2 ψ hψ hψ0
    -- pointwise identities on the two halves
    have hup : ∀ y ∈ ball x r ∩ halfSpace ν, reflectCoeff ν a y = a y ∧
        oddReflectField ν gW y = gW y ∧ oddReflectField ν G y = G y ∧ oddExt ν f y = f y :=
      fun y hy ↦ by
        have h0 : 0 ≤ ⟪y, ν⟫ := hy.2
        simp [reflectCoeff, oddReflectField, oddExt, h0]
    have hdown : ∀ z ∈ ball x r ∩ openHalfSpace ν,
        ⟪reflectCoeff ν a (R z) (oddReflectField ν gW (R z)), ∇ φ (R z)⟫ =
          -⟪a z (gW z), ∇ φR z⟫ ∧
        ⟪oddReflectField ν G (R z), ∇ φ (R z)⟫ = -⟪G z, ∇ φR z⟫ ∧
        oddExt ν f (R z) * φ (R z) = -(f z * φR z) := fun z hz ↦ by
      have h0 : ¬ 0 ≤ ⟪reflect ν z, ν⟫ := hlow z hz
      simp only [reflectCoeff, oddReflectField, oddExt, h0, ite_false, hR,
        reflect_reflect, ContinuousLinearMap.comp_apply, hgradR, ContinuousLinearEquiv.coe_coe]
      refine ⟨?_, by rw [inner_neg_left, inner_reflect_left], by rw [neg_mul]⟩
      change ⟪reflect ν (a z (reflect ν (-reflect ν (gW z)))), ∇ φ (reflect ν z)⟫ = _
      rw [map_neg, reflect_reflect, map_neg, map_neg, inner_neg_left, inner_reflect_left]
    -- split each integral over the ball
    have hmo : MeasurableSet (ball x r ∩ openHalfSpace ν) :=
      measurableSet_ball.inter (measurableSet_openHalfSpace ν)
    have hmh : MeasurableSet (ball x r ∩ halfSpace ν) :=
      measurableSet_ball.inter (measurableSet_halfSpace ν)
    have hsplitA := setIntegral_ball_eq_halfBall_add_reflect hν hx
      (g := fun y ↦ ⟪reflectCoeff ν a y (oddReflectField ν gW y), ∇ φ y⟫)
      ((hA1.mono_set hupB').congr_fun (fun y hy ↦ by
        simp only [(hup y hy).1, (hup y hy).2.1]) hmh)
      ((hA2.mono_set hupB).neg.congr_fun (fun z hz ↦ (hdown z hz).1.symm) hmo)
    have hsplitG := setIntegral_ball_eq_halfBall_add_reflect hν hx
      (g := fun y ↦ ⟪oddReflectField ν G y, ∇ φ y⟫)
      ((hG1.mono_set hupB').congr_fun (fun y hy ↦ by
        simp only [(hup y hy).2.2.1]) hmh)
      ((hG2.mono_set hupB).neg.congr_fun (fun z hz ↦ (hdown z hz).2.1.symm) hmo)
    have hsplitF := setIntegral_ball_eq_halfBall_add_reflect hν hx
      (g := fun y ↦ oddExt ν f y * φ y)
      ((hF1.mono_set hupB').congr_fun (fun y hy ↦ by
        simp only [(hup y hy).2.2.2]) hmh)
      ((hF2.mono_set hupB).neg.congr_fun (fun z hz ↦ (hdown z hz).2.2.symm) hmo)
    -- reassemble
    have hset := (halfBall_ae_eq hν0 x r).symm
    have hB0 : ∀ y ∈ B, 0 ≤ ⟪y, ν⟫ := fun y hy ↦ hy.2
    have eA : ∫ y in ball x r, ⟪reflectCoeff ν a y (oddReflectField ν gW y), ∇ φ y⟫ =
        (∫ y in B, ⟪a y (gW y), ∇ φ y⟫) - ∫ y in B, ⟪a y (gW y), ∇ φR y⟫ := by
      rw [hsplitA.2, setIntegral_congr_fun hmo (fun z hz ↦ (hdown z hz).1), integral_neg,
        setIntegral_congr_set hset, ← sub_eq_add_neg]
      congr 1
      refine setIntegral_congr_fun hBm fun y hy ↦ ?_
      simp [reflectCoeff, oddReflectField, hB0 y hy]
    have eG : ∫ y in ball x r, ⟪oddReflectField ν G y, ∇ φ y⟫ =
        (∫ y in B, ⟪G y, ∇ φ y⟫) - ∫ y in B, ⟪G y, ∇ φR y⟫ := by
      rw [hsplitG.2, setIntegral_congr_fun hmo (fun z hz ↦ (hdown z hz).2.1), integral_neg,
        setIntegral_congr_set hset, ← sub_eq_add_neg]
      congr 1
      refine setIntegral_congr_fun hBm fun y hy ↦ ?_
      simp [oddReflectField, hB0 y hy]
    have eF : ∫ y in ball x r, oddExt ν f y * φ y =
        (∫ y in B, f y * φ y) - ∫ y in B, f y * φR y := by
      rw [hsplitF.2, setIntegral_congr_fun hmo (fun z hz ↦ (hdown z hz).2.2), integral_neg,
        setIntegral_congr_set hset, ← sub_eq_add_neg]
      congr 1
      refine setIntegral_congr_fun hBm fun y hy ↦ ?_
      simp [oddExt, hB0 y hy]
    have eA2 : ∫ y in B, ⟪a y (gW y), ∇ ψ y⟫ =
        (∫ y in B, ⟪a y (gW y), ∇ φ y⟫) - ∫ y in B, ⟪a y (gW y), ∇ φR y⟫ := by
      rw [← integral_sub hA1 hA2]
      congr 1; ext y; rw [hgradψ, inner_sub_right]
    have eG2 : ∫ y in B, ⟪G y, ∇ ψ y⟫ =
        (∫ y in B, ⟪G y, ∇ φ y⟫) - ∫ y in B, ⟪G y, ∇ φR y⟫ := by
      rw [← integral_sub hG1 hG2]
      congr 1; ext y; rw [hgradψ, inner_sub_right]
    have eF2 : ∫ y in B, f y * ψ y = (∫ y in B, f y * φ y) - ∫ y in B, f y * φR y := by
      rw [← integral_sub hF1 hF2]
      congr 1; ext y; rw [hψdef, mul_sub]
    rw [eA, eG, eF]
    linarith [hdir, eA2, eG2, eF2]

/-! ### The piecewise-constant skew part drops out -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The reflection is self-adjoint. -/
theorem adjoint_reflect (ν : E) :
    ContinuousLinearMap.adjoint (reflect ν : E →L[ℝ] E) = (reflect ν : E →L[ℝ] E) :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v ↦ inner_reflect_left ν u v).symm

/-- **The reflected constant skew part drops out.** Let `x` lie on the flat part,
`w ∈ C¹(halfBall ν x r)` vanish on the flat part, and `K† = -K`. With `K_s = reflectCoeff ν
(fun _ ↦ K)` (`K` above the flat part, `R K R` below) and `F̌ = oddReflectField ν ∇w`,
`∫_{ball x r} ⟪K_s F̌, ∇φ⟫ = 0` for every `φ ∈ C_c^∞(ball x r)`.

Proof: `K_s F̌ = K₁ F̌ + K₂ F^e` with the skew `K₁ = (K + R K R)/2`, `K₂ = (K - R K R)/2` and the
even reflection `F^e = reflectField ν ∇w`; both fields are bounded and weakly curl-free, so
`setIntegral_inner_skew_eq_zero` applies to each term. -/
theorem setIntegral_inner_reflectCoeff_skew_eq_zero {ν x : E} {r : ℝ} {w : E → ℝ}
    {K : E →L[ℝ] E} (hν : ‖ν‖ = 1) (hr : 0 < r) (hx : ⟪x, ν⟫ = 0)
    (hw : ContDiffOn ℝ 1 w (halfBall ν x r)) (hw0 : ∀ y ∈ halfBall ν x r ∩ flatPart ν, w y = 0)
    (hK : ContinuousLinearMap.adjoint K = -K) {φ : E → ℝ} (hφ : IsSmoothTestFn (ball x r) φ) :
    ∫ y in ball x r, ⟪reflectCoeff ν (fun _ ↦ K) y
      (oddReflectField ν (gradientWithin w (halfBall ν x r)) y), ∇ φ y⟫ = 0 := by
  set gW := gradientWithin w (halfBall ν x r) with hgW
  set Fo := oddReflectField ν gW with hFo
  set Fe := reflectField ν gW with hFe
  set Rc : E →L[ℝ] E := (reflect ν : E →L[ℝ] E) with hRc
  set K₁ : E →L[ℝ] E := (2⁻¹ : ℝ) • (K + Rc ∘L K ∘L Rc) with hK₁
  set K₂ : E →L[ℝ] E := (2⁻¹ : ℝ) • (K - Rc ∘L K ∘L Rc) with hK₂
  have hconj : ContinuousLinearMap.adjoint (Rc ∘L K ∘L Rc) = -(Rc ∘L K ∘L Rc) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hRc, adjoint_reflect,
      hK]
    ext v
    simp
  have hK₁s : ContinuousLinearMap.adjoint K₁ = -K₁ := by
    rw [hK₁, map_smulₛₗ, map_add, hK, hconj]
    simp only [starRingEnd_apply, star_trivial]
    module
  have hK₂s : ContinuousLinearMap.adjoint K₂ = -K₂ := by
    rw [hK₂, map_smulₛₗ, map_sub, hK, hconj]
    simp only [starRingEnd_apply, star_trivial]
    module
  -- the pointwise splitting
  have hpt : ∀ y, reflectCoeff ν (fun _ ↦ K) y (Fo y) = K₁ (Fo y) + K₂ (Fe y) := by
    intro y
    by_cases h : 0 ≤ ⟪y, ν⟫
    · simp only [hFo, hFe, oddReflectField, reflectField, reflectCoeff, h, ite_true, hK₁, hK₂,
        smul_apply, add_apply, sub_apply]
      module
    · simp only [hFo, hFe, oddReflectField, reflectField, reflectCoeff, h, ite_false, hK₁, hK₂,
        smul_apply, add_apply, sub_apply, map_neg]
      module
  -- both fields are bounded, measurable and curl-free
  have hxr : -r < ⟪x, ν⟫ := by rw [hx]; linarith
  have hgc : ContinuousOn gW (halfBall ν x r) := continuousOn_gradientWithin_halfBall hν hr hxr hw
  obtain ⟨Mw, hMw⟩ := (isCompact_halfBall ν x r).exists_bound_of_continuousOn hgc
  have hgm : AEStronglyMeasurable gW (volume.restrict (halfBall ν x r)) :=
    hgc.aestronglyMeasurable (measurableSet_halfBall ν x r)
  have : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hFoL : MemLp Fo 2 (volume.restrict (ball x r)) :=
    MemLp.of_bound (aestronglyMeasurable_oddReflectField hν hx hgm) Mw
      ((ae_restrict_iff' measurableSet_ball).2
        (Eventually.of_forall (norm_oddReflectField_le hν hx hMw)))
  have hFeL : MemLp Fe 2 (volume.restrict (ball x r)) :=
    MemLp.of_bound (aestronglyMeasurable_reflectField hν hx hgm) Mw
      ((ae_restrict_iff' measurableSet_ball).2
        (Eventually.of_forall (norm_reflectField_le hν hx hMw)))
  have hint : ∀ {H : E → E}, MemLp H 2 (volume.restrict (ball x r)) →
      Integrable (fun y ↦ ⟪H y, ∇ φ y⟫) (volume.restrict (ball x r)) :=
    fun {H} hH ↦ (L2.integrable_inner (hH.toLp H) (hφ.memLp_gradient.toLp _)).congr
      (by filter_upwards [hH.coeFn_toLp, hφ.memLp_gradient.coeFn_toLp] with y h1 h2
          rw [h1, h2])
  have h1L : MemLp (fun y ↦ K₁ (Fo y)) 2 (volume.restrict (ball x r)) :=
    K₁.lipschitzWith.comp_memLp (by simp) hFoL
  have h2L : MemLp (fun y ↦ K₂ (Fe y)) 2 (volume.restrict (ball x r)) :=
    K₂.lipschitzWith.comp_memLp (by simp) hFeL
  calc ∫ y in ball x r, ⟪reflectCoeff ν (fun _ ↦ K) y (Fo y), ∇ φ y⟫ =
        ∫ y in ball x r, (⟪K₁ (Fo y), ∇ φ y⟫ + ⟪K₂ (Fe y), ∇ φ y⟫) := by
        congr 1; ext y; rw [hpt y, inner_add_left]
    _ = 0 := by
        rw [integral_add (hint h1L) (hint h2L),
          setIntegral_inner_skew_eq_zero hFoL (isWeakCurlFree_oddReflectField hν hx hw hw0)
            hK₁s hφ,
          setIntegral_inner_skew_eq_zero hFeL (isWeakCurlFree_reflectField hν hx hw) hK₂s hφ,
          add_zero]

end BasicElliptic.Div
