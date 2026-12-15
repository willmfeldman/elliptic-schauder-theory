/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.EMetricSpace.Lipschitz
import BasicElliptic.Common.Mollify
import BasicElliptic.Div.Harnack.LipschitzTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The `L¹` Poincaré inequality on balls

Let `E` be a finite-dimensional real inner product space with Lebesgue measure, `d = finrank ℝ E`,
and `B = B_r(x)`.

* `BasicElliptic.lintegral_enorm_sub_setAverage_le`: for `u ∈ C¹(E)`,
  `∫_B |u - u_B| ≤ 2^{d+1} r ∫_B ‖Du‖` (in `ℝ≥0∞`).
* `BasicElliptic.integral_abs_sub_average_le_of_lipschitzOnWith`: the same inequality for `u`
  Lipschitz on `B` with an a.e. gradient `G` on `B`:
  `∫_B |u - u_B| ≤ 2^{d+1} r ∫_B ‖G‖`.
* `BasicElliptic.integral_abs_sub_average_le_mul_sqrt_of_lipschitzOnWith`: its `L²` form,
  `∫_B |u - u_B| ≤ 2^{d+1} r |B|^{1/2} (∫_B ‖G‖²)^{1/2}` (Cauchy–Schwarz).

## Proofs

For `u ∈ C¹`: segment formula and a linear change of variables. For `y, z ∈ B`,
`|u(y) - u(z)| ≤ 2r ∫₀¹ G(z + t(y - z)) dt` with `G = 1_B ‖Du‖`; for fixed `t`, one of the maps
`y ↦ z + t(y - z)`, `z ↦ z + t(y - z)` has Jacobian `≥ 2^{-d}`, so
`∫_B ∫_B G(z + t(y - z)) ≤ 2^d |B| ∫ G`. Hence `∫_B ∫_B |u(y) - u(z)| ≤ 2^{d+1} r |B| ∫_B ‖Du‖`,
and `|u(y) - u_B| ≤ ⨍_B |u(y) - u(z)| dz`.

For `u` Lipschitz on `B`: extend `u` to a globally Lipschitz `v` (McShane), apply the `C¹` case to
the mollifications `vₙ`, which converge to `v` uniformly (so the left sides converge up to an
error `2 K rOutₙ |B|`) and whose derivatives converge to `Dv` a.e. with the bound `K` (dominated
convergence on the right). On the open ball, `Dv = G` a.e.

## Provenance

The `C¹` part is adapted from gmt-foundations (W. M. Feldman,
<https://github.com/willmfeldman/gmt-foundations>), path `GMTFoundations/Perimeter/Poincare.lean`
(`lintegral_comp_smul_add_le`, `lintegral_lintegral_comp_segment_le`,
`enorm_sub_le_lintegral_segment`, `lintegral_lintegral_enorm_sub_le`, `enorm_sub_setAverage_le`,
`lintegral_enorm_sub_setAverage_le`), tag `v0.4.0` (commit `d23e1de`). Changes: generalized from
`EuclideanSpace ℝ (Fin n)` to any finite-dimensional real inner product space. The extension to
Lipschitz functions is new.
-/

open MeasureTheory Metric Set Filter Function ContinuousLinearMap Module
open scoped NNReal ENNReal Topology Convolution Gradient

public section

namespace BasicElliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Change of variables -/

/-- `∫ G(s y + c) dy ≤ 2^d ∫ G` for `s ≥ 1/2` (Jacobian `s^d ≥ 2^{-d}`). -/
private theorem lintegral_comp_smul_add_le {G : E → ℝ≥0∞} (hG : Measurable G) {s : ℝ}
    (hs : 1 / 2 ≤ s) (c : E) : ∫⁻ y, G (s • y + c) ≤ 2 ^ finrank ℝ E * ∫⁻ z, G z := by
  have hs0 : 0 < s := by linarith
  have hmap := Measure.map_addHaar_smul (volume : Measure E) hs0.ne'
  have hinv : (s ^ finrank ℝ E)⁻¹ ≤ 2 ^ finrank ℝ E := by
    rw [← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_le_comm₀ hs0 (by norm_num)]
    linarith
  calc ∫⁻ y, G (s • y + c) = ENNReal.ofReal |(s ^ finrank ℝ E)⁻¹| * ∫⁻ z, G (z + c) := by
        rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap,
          lintegral_map (f := fun a ↦ G (a + c)) (hG.comp (measurable_add_const c))
            (measurable_const_smul s)]
    _ = ENNReal.ofReal |(s ^ finrank ℝ E)⁻¹| * ∫⁻ z, G z := by
        rw [lintegral_add_right_eq_self (μ := volume) G c]
    _ ≤ 2 ^ finrank ℝ E * ∫⁻ z, G z := by
        gcongr
        rw [abs_of_nonneg (by positivity)]
        calc ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ ≤ ENNReal.ofReal (2 ^ finrank ℝ E) :=
              ENNReal.ofReal_le_ofReal hinv
          _ = 2 ^ finrank ℝ E := by rw [ENNReal.ofReal_pow (by norm_num)]; simp

/-- For fixed `t ∈ ℝ`: `∫_B ∫_B G(z + t(y - z)) dz dy ≤ 2^d |B| ∫ G` (one of `t`, `1 - t` is
`≥ 1/2`). -/
private theorem lintegral_lintegral_comp_segment_le {G : E → ℝ≥0∞} (hG : Measurable G)
    (B : Set E) (t : ℝ) :
    ∫⁻ y in B, ∫⁻ z in B, G (z + t • (y - z)) ≤ 2 ^ finrank ℝ E * volume B * ∫⁻ w, G w := by
  have hmeas : Measurable fun p : E × E ↦ G (p.2 + t • (p.1 - p.2)) :=
    hG.comp (by fun_prop)
  have hrw : ∀ y z : E, z + t • (y - z) = t • y + (1 - t) • z := fun y z ↦ by
    rw [smul_sub, sub_smul, one_smul]; abel
  rcases le_or_gt (1 / 2) t with ht2 | ht2
  · -- integrate in `y` first
    rw [lintegral_lintegral_swap (μ := volume.restrict B) (ν := volume.restrict B)
      (f := fun y z ↦ G (z + t • (y - z))) hmeas.aemeasurable]
    calc ∫⁻ z in B, ∫⁻ y in B, G (z + t • (y - z))
        ≤ ∫⁻ _ in B, 2 ^ finrank ℝ E * ∫⁻ w, G w := by
          refine lintegral_mono fun z ↦ ?_
          calc ∫⁻ y in B, G (z + t • (y - z)) ≤ ∫⁻ y, G (z + t • (y - z)) :=
                setLIntegral_le_lintegral _ _
            _ = ∫⁻ y, G (t • y + (1 - t) • z) := by simp_rw [hrw]
            _ ≤ _ := lintegral_comp_smul_add_le hG ht2 _
      _ = 2 ^ finrank ℝ E * volume B * ∫⁻ w, G w := by
          rw [setLIntegral_const]
          ring
  · -- integrate in `z` first
    calc ∫⁻ y in B, ∫⁻ z in B, G (z + t • (y - z))
        ≤ ∫⁻ _ in B, 2 ^ finrank ℝ E * ∫⁻ w, G w := by
          refine lintegral_mono fun y ↦ ?_
          calc ∫⁻ z in B, G (z + t • (y - z)) ≤ ∫⁻ z, G (z + t • (y - z)) :=
                setLIntegral_le_lintegral _ _
            _ = ∫⁻ z, G ((1 - t) • z + t • y) := by simp_rw [hrw, add_comm]
            _ ≤ _ := lintegral_comp_smul_add_le hG (by linarith) _
      _ = 2 ^ finrank ℝ E * volume B * ∫⁻ w, G w := by
          rw [setLIntegral_const]
          ring

/-! ### The segment estimate -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Segment formula.** For `u ∈ C¹`:
`|u(y) - u(z)| ≤ |y - z| ∫_{(0,1]} ‖Du(z + t(y - z))‖ dt`. -/
private theorem enorm_sub_le_lintegral_segment {u : E → ℝ} (hu : ContDiff ℝ 1 u) (y z : E) :
    ‖u y - u z‖ₑ ≤ ‖y - z‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (z + t • (y - z))‖ₑ := by
  set γ : ℝ → E := fun t ↦ z + t • (y - z) with hγ
  have hγc : Continuous γ := by fun_prop
  set f' : ℝ → ℝ := fun t ↦ fderiv ℝ u (γ t) (y - z) with hf'
  have hf'c : Continuous f' :=
    ((hu.continuous_fderiv one_ne_zero).comp hγc).clm_apply continuous_const
  have hderiv : ∀ t, HasDerivAt (fun t ↦ u (γ t)) (f' t) t := fun t ↦ by
    have h1 : HasDerivAt γ (y - z) t := by
      convert ((hasDerivAt_id t).smul_const (y - z)).const_add z using 1
      all_goals simp [hγ]
    exact (hu.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t h1
  have hFTC : ∫ t in (0 : ℝ)..1, f' t = u y - u z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hf'c.intervalIntegrable _ _)]
    simp [hγ]
  have hint : IntegrableOn (fun t ↦ ‖f' t‖) (Ioc (0 : ℝ) 1) :=
    (hf'c.norm.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  calc ‖u y - u z‖ₑ = ENNReal.ofReal ‖∫ t in (0 : ℝ)..1, f' t‖ := by rw [hFTC, ofReal_norm]
    _ ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖f' t‖) :=
        ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ‖f' t‖ₑ := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _)]
        simp_rw [ofReal_norm]
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (γ t)‖ₑ * ‖y - z‖ₑ := by
        refine lintegral_mono fun t ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((fderiv ℝ u (γ t)).le_opNorm (y - z))
    _ = ‖y - z‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (γ t)‖ₑ := by
        rw [lintegral_mul_const' _ _ eNorm_ne_top, mul_comm]

/-! ### Poincaré inequality for `C¹` functions -/

/-- **Double-integral Poincaré inequality.** For `u ∈ C¹(E)` and `B = B_r(x)`:
`∫_B ∫_B |u(y) - u(z)| ≤ 2^d (2r) |B| ∫_B ‖Du‖`. -/
private theorem lintegral_lintegral_enorm_sub_le {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x : E)
    (r : ℝ) :
    ∫⁻ y in ball x r, ∫⁻ z in ball x r, ‖u y - u z‖ₑ ≤
      2 ^ finrank ℝ E * ENNReal.ofReal (2 * r) * volume (ball x r) *
        ∫⁻ w in ball x r, ‖fderiv ℝ u w‖ₑ := by
  set B := ball x r with hB_def
  have hBm : MeasurableSet B := measurableSet_ball
  set g : E → ℝ≥0∞ := fun w ↦ ‖fderiv ℝ u w‖ₑ with hg_def
  have hg : Measurable g := (hu.continuous_fderiv one_ne_zero).eNorm.measurable
  set G := B.indicator g with hG_def
  have hG : Measurable G := hg.indicator hBm
  set F : E → E → ℝ → ℝ≥0∞ := fun y z t ↦ G (z + t • (y - z)) with hF_def
  have hFm : Measurable fun p : (E × ℝ) × E ↦ F p.1.1 p.2 p.1.2 := hG.comp (by fun_prop)
  -- pointwise segment bound
  have hpt : ∀ y ∈ B, ∀ z ∈ B,
      ‖u y - u z‖ₑ ≤ ENNReal.ofReal (2 * r) * ∫⁻ t in Ioc (0 : ℝ) 1, F y z t := by
    intro y hy z hz
    refine (enorm_sub_le_lintegral_segment hu y z).trans ?_
    gcongr ?_ * ?_
    · rw [← ofReal_norm, ← dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ((dist_triangle_right y z x).trans ?_)
      linarith [mem_ball.1 hy, mem_ball.1 hz]
    · refine (setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_).le
      change _ = B.indicator g _
      rw [indicator_of_mem ((convex_ball x r).add_smul_sub_mem hz hy (Ioc_subset_Icc_self ht))]
  calc ∫⁻ y in B, ∫⁻ z in B, ‖u y - u z‖ₑ
      ≤ ∫⁻ y in B, ∫⁻ z in B, ENNReal.ofReal (2 * r) * ∫⁻ t in Ioc (0 : ℝ) 1, F y z t :=
        setLIntegral_mono' hBm fun y hy ↦ setLIntegral_mono' hBm fun z hz ↦ hpt y hy z hz
    _ = ENNReal.ofReal (2 * r) * ∫⁻ y in B, ∫⁻ z in B, ∫⁻ t in Ioc (0 : ℝ) 1, F y z t := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        funext y
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (2 * r) * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in B, ∫⁻ z in B, F y z t := by
        congr 1
        have h1 : ∀ y, ∫⁻ z in B, ∫⁻ t in Ioc (0 : ℝ) 1, F y z t =
            ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in B, F y z t := fun y ↦
          lintegral_lintegral_swap (μ := volume.restrict B)
            (ν := volume.restrict (Ioc (0 : ℝ) 1)) (f := fun z t ↦ F y z t)
            ((hG.comp (by fun_prop) :
              Measurable fun p : E × ℝ ↦ G (p.1 + p.2 • (y - p.1)))).aemeasurable
        simp_rw [h1]
        have hH : Measurable fun p : E × ℝ ↦ ∫⁻ z in B, F p.1 z p.2 :=
          hFm.lintegral_prod_right'
        exact lintegral_lintegral_swap (μ := volume.restrict B)
          (ν := volume.restrict (Ioc (0 : ℝ) 1)) (f := fun y t ↦ ∫⁻ z in B, F y z t)
          hH.aemeasurable
    _ ≤ ENNReal.ofReal (2 * r) *
          ∫⁻ _ in Ioc (0 : ℝ) 1, 2 ^ finrank ℝ E * volume B * ∫⁻ w, G w := by
        gcongr ENNReal.ofReal (2 * r) * ?_
        exact setLIntegral_mono' measurableSet_Ioc fun t _ ↦
          lintegral_lintegral_comp_segment_le hG B t
    _ = 2 ^ finrank ℝ E * ENNReal.ofReal (2 * r) * volume B * ∫⁻ w in B, g w := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
          hG_def, lintegral_indicator hBm]
        ring

/-- `|u(y) - u_B| ≤ ⨍_B |u(y) - u(z)| dz` for continuous `u` on a ball of positive radius. -/
private theorem enorm_sub_setAverage_le {u : E → ℝ} (hu : Continuous u) (x : E) {r : ℝ}
    (hr : 0 < r) (y : E) :
    ‖u y - ⨍ z in ball x r, u z‖ₑ ≤
      (volume (ball x r))⁻¹ * ∫⁻ z in ball x r, ‖u y - u z‖ₑ := by
  set B := ball x r
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  set V := (volume B).toReal with hV_def
  have hV : 0 < V := ENNReal.toReal_pos hB0 hBt
  have hint : IntegrableOn u B :=
    (hu.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hint' : IntegrableOn (fun z ↦ u y - u z) B := (integrableOn_const (C := u y) hBt).sub hint
  have heq : u y - ⨍ z in B, u z = V⁻¹ * ∫ z in B, (u y - u z) := by
    rw [setAverage_eq, integral_sub (integrableOn_const (C := u y) hBt) hint, setIntegral_const,
      smul_eq_mul, smul_eq_mul]
    have hVr : volume.real B = V := rfl
    rw [hVr]
    field_simp
  rw [heq, ← ofReal_norm, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hV.le),
    ENNReal.ofReal_mul (inv_nonneg.2 hV.le), ENNReal.ofReal_inv_of_pos hV, hV_def,
    ENNReal.ofReal_toReal hBt]
  gcongr
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint']
  exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)

/-- **`L¹` Poincaré inequality on balls for `C¹` functions.**
For `u ∈ C¹(E)`, `d = finrank ℝ E`: `∫_{B_r(x)} |u - u_{x,r}| ≤ 2^{d+1} r ∫_{B_r(x)} ‖Du‖`. -/
theorem lintegral_enorm_sub_setAverage_le {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x : E)
    (r : ℝ) :
    ∫⁻ y in ball x r, ‖u y - ⨍ z in ball x r, u z‖ₑ ≤
      2 ^ (finrank ℝ E + 1) * ENNReal.ofReal r * ∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  set B := ball x r
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  calc ∫⁻ y in B, ‖u y - ⨍ z in B, u z‖ₑ
      ≤ ∫⁻ y in B, (volume B)⁻¹ * ∫⁻ z in B, ‖u y - u z‖ₑ :=
        lintegral_mono fun y ↦ enorm_sub_setAverage_le hu.continuous x hr y
    _ = (volume B)⁻¹ * ∫⁻ y in B, ∫⁻ z in B, ‖u y - u z‖ₑ :=
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hB0)
    _ ≤ (volume B)⁻¹ * (2 ^ finrank ℝ E * ENNReal.ofReal (2 * r) * volume B *
          ∫⁻ w in B, ‖fderiv ℝ u w‖ₑ) := by
        gcongr
        exact lintegral_lintegral_enorm_sub_le hu x r
    _ = 2 ^ (finrank ℝ E + 1) * ENNReal.ofReal r * ∫⁻ y in B, ‖fderiv ℝ u y‖ₑ := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, pow_succ]
        calc (volume B)⁻¹ * (2 ^ finrank ℝ E * (2 * ENNReal.ofReal r) * volume B *
              ∫⁻ w in B, ‖fderiv ℝ u w‖ₑ)
            = ((volume B)⁻¹ * volume B) * (2 ^ finrank ℝ E * 2 * ENNReal.ofReal r *
              ∫⁻ w in B, ‖fderiv ℝ u w‖ₑ) := by ring
          _ = _ := by rw [ENNReal.inv_mul_cancel hB0 hBt, one_mul]

/-- A continuous function is integrable on a ball. -/
private theorem integrableOn_ball_of_continuous {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) (x : E) (r : ℝ) : IntegrableOn f (ball x r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall

/-- The `L¹` Poincaré inequality for `C¹` functions, as real integrals. -/
private theorem integral_abs_sub_average_le_of_contDiff {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (x : E) {r : ℝ} (hr : 0 < r) :
    ∫ y in ball x r, |u y - ⨍ z in ball x r, u z| ≤
      2 ^ (finrank ℝ E + 1) * r * ∫ y in ball x r, ‖fderiv ℝ u y‖ := by
  have h1 : IntegrableOn (fun y ↦ u y - ⨍ z in ball x r, u z) (ball x r) :=
    integrableOn_ball_of_continuous (hu.continuous.sub continuous_const) x r
  have h2 : IntegrableOn (fderiv ℝ u) (ball x r) :=
    integrableOn_ball_of_continuous (hu.continuous_fderiv one_ne_zero) x r
  have hP := lintegral_enorm_sub_setAverage_le hu x r
  rw [← ofReal_integral_norm_eq_lintegral_eNorm h1,
    ← ofReal_integral_norm_eq_lintegral_eNorm h2] at hP
  have hI : 0 ≤ ∫ y in ball x r, ‖fderiv ℝ u y‖ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [show (2 : ℝ≥0∞) ^ (finrank ℝ E + 1) = ENNReal.ofReal (2 ^ (finrank ℝ E + 1)) by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hP
  simpa only [Real.norm_eq_abs] using hP

/-! ### Lipschitz functions -/

/-- The mollifier radii `1/(n+1) < 2/(n+1)`. -/
private noncomputable def poincareBump (n : ℕ) : ContDiffBump (0 : E) where
  rIn := 1 / (n + 1)
  rOut := 2 * (1 / (n + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tendsto_poincareBump_rOut :
    Tendsto (fun n ↦ (poincareBump (E := E) n).rOut) atTop (𝓝 0) := by
  simpa [poincareBump] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2

/-- The `L¹` Poincaré inequality for globally Lipschitz `v`, with `‖Dv‖` on the right. -/
private theorem integral_abs_sub_average_le_of_lipschitzWith {v : E → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K v) (x : E) {r : ℝ} (hr : 0 < r) :
    ∫ y in ball x r, |v y - ⨍ z in ball x r, v z| ≤
      2 ^ (finrank ℝ E + 1) * r * ∫ y in ball x r, ‖fderiv ℝ v y‖ := by
  set B := ball x r with hB_def
  have hBt : volume B < ⊤ := measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBt.ne
  set V := volume.real B with hV_def
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' hBt.ne
  set vn : ℕ → E → ℝ := fun n ↦ (poincareBump n).normed volume ⋆[lsmul ℝ ℝ, volume] v
    with hvn
  set ε : ℕ → ℝ := fun n ↦ K * (poincareBump (E := E) n).rOut with hε_def
  have hvnC : ∀ n, ContDiff ℝ 1 (vn n) := fun n ↦
    (contDiff_normed_convolution (μ := volume) (poincareBump n)
      hv.continuous.locallyIntegrable).of_le (by exact_mod_cast le_top)
  have hclose : ∀ n y, |vn n y - v y| ≤ ε n := fun n y ↦ by
    have := dist_normed_convolution_le_of_lipschitzWith (μ := volume) (poincareBump n) hv y
    rwa [Real.dist_eq] at this
  have hint : ∀ {f : E → ℝ}, Continuous f → IntegrableOn f B := fun hf ↦
    integrableOn_ball_of_continuous hf x r
  have havg : ∀ n, |(⨍ z in B, vn n z) - ⨍ z in B, v z| ≤ ε n := fun n ↦ by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← integral_sub (hint (hvnC n).continuous) (hint hv.continuous), abs_mul,
      abs_of_nonneg (inv_nonneg.2 hV0.le)]
    calc V⁻¹ * |∫ z in B, (vn n z - v z)| ≤ V⁻¹ * (ε n * V) := by
          gcongr
          rw [← Real.norm_eq_abs]
          exact norm_setIntegral_le_of_norm_le_const hBt fun y _ ↦ by
            simpa only [Real.norm_eq_abs] using hclose n y
      _ = ε n := by field_simp
  -- comparison with the mollifications
  have hcmp : ∀ n, ∫ y in B, |v y - ⨍ z in B, v z| ≤
      2 ^ (finrank ℝ E + 1) * r * (∫ y in B, ‖fderiv ℝ (vn n) y‖) + 2 * ε n * V := by
    intro n
    have hpt : ∀ y, |v y - ⨍ z in B, v z| ≤ |vn n y - ⨍ z in B, vn n z| + 2 * ε n := by
      intro y
      have h1 := abs_le.1 (hclose n y)
      have h2 := abs_le.1 (havg n)
      have h3 := le_abs_self (vn n y - ⨍ z in B, vn n z)
      have h4 := neg_abs_le (vn n y - ⨍ z in B, vn n z)
      rw [abs_le]
      constructor <;> linarith
    calc ∫ y in B, |v y - ⨍ z in B, v z|
        ≤ ∫ y in B, (|vn n y - ⨍ z in B, vn n z| + 2 * ε n) :=
          integral_mono (hint (hv.continuous.sub continuous_const).abs)
            ((hint ((hvnC n).continuous.sub continuous_const).abs).add (integrable_const _)) hpt
      _ = (∫ y in B, |vn n y - ⨍ z in B, vn n z|) + 2 * ε n * V := by
          rw [integral_add (f := fun y ↦ |vn n y - ⨍ z in B, vn n z|) (g := fun _ ↦ 2 * ε n)
            (hint ((hvnC n).continuous.sub continuous_const).abs) (integrable_const _),
            setIntegral_const, smul_eq_mul]
          ring
      _ ≤ _ := by
          gcongr
          exact integral_abs_sub_average_le_of_contDiff (hvnC n) x hr
  -- the limit
  have hD : Tendsto (fun n ↦ ∫ y in B, ‖fderiv ℝ (vn n) y‖) atTop
      (𝓝 (∫ y in B, ‖fderiv ℝ v y‖)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (K : ℝ))
      (fun n ↦ (measurable_fderiv ℝ _).norm.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun y ↦ ?_) ?_
    · rw [norm_norm]
      exact norm_fderiv_le_of_lipschitz ℝ
        (lipschitzWith_normed_convolution (μ := volume) (poincareBump n) hv)
    · filter_upwards [ae_restrict_of_ae (ae_tendsto_fderiv_normed_convolution (μ := volume)
        (C := 2) tendsto_poincareBump_rOut (Eventually.of_forall fun n ↦ le_rfl) hv)]
        with y hy
      exact (continuous_norm.tendsto _).comp hy
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa using tendsto_poincareBump_rOut.const_mul (K : ℝ)
  have hlim := (hD.const_mul (2 ^ (finrank ℝ E + 1) * r)).add
    ((hε.const_mul 2).mul_const V)
  simp only [mul_zero, zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n ↦ by simpa only [mul_assoc] using hcmp n

/-- **`L¹` Poincaré inequality on balls for Lipschitz functions.** Let `u` be `K`-Lipschitz on
`B = B_r(x)`, `r > 0`, with gradient `G y` at a.e. `y ∈ B`, and `d = finrank ℝ E`. Then
`∫_B |u - u_B| ≤ 2^{d+1} r ∫_B ‖G‖`. -/
theorem integral_abs_sub_average_le_of_lipschitzOnWith {x : E} {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzOnWith K u (ball x r)) {G : E → E}
    (hG : ∀ᵐ y ∂(volume.restrict (ball x r)), HasGradientAt u (G y) y) :
    ∫ y in ball x r, |u y - ⨍ z in ball x r, u z| ≤
      2 ^ (finrank ℝ E + 1) * r * ∫ y in ball x r, ‖G y‖ := by
  obtain ⟨v, hv, huv⟩ := hu.extend_real
  have hBm : MeasurableSet (ball x r) := measurableSet_ball
  have havg : ⨍ z in ball x r, u z = ⨍ z in ball x r, v z := by
    rw [setAverage_eq, setAverage_eq, setIntegral_congr_fun hBm huv]
  have hL : ∫ y in ball x r, |u y - ⨍ z in ball x r, u z| =
      ∫ y in ball x r, |v y - ⨍ z in ball x r, v z| := by
    rw [havg]
    exact setIntegral_congr_fun hBm fun y hy ↦ by simp only [huv hy]
  have hR : ∫ y in ball x r, ‖G y‖ = ∫ y in ball x r, ‖fderiv ℝ v y‖ := by
    refine integral_congr_ae ?_
    filter_upwards [hG, ae_restrict_mem hBm] with y hy hyB
    have hyv : HasGradientAt v (G y) y := hy.congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hyB) fun z hz ↦ (huv hz).symm)
    rw [← hyv.gradient, gradient, LinearIsometryEquiv.norm_map]
  rw [hL, hR]
  exact integral_abs_sub_average_le_of_lipschitzWith hv x hr

/-- **`L¹` Poincaré inequality on balls, `L²` gradient form.** Under the hypotheses of
`integral_abs_sub_average_le_of_lipschitzOnWith`,
`∫_B |u - u_B| ≤ 2^{d+1} r |B|^{1/2} (∫_B ‖G‖²)^{1/2}`. -/
theorem integral_abs_sub_average_le_mul_sqrt_of_lipschitzOnWith {x : E} {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzOnWith K u (ball x r)) {G : E → E}
    (hG : ∀ᵐ y ∂(volume.restrict (ball x r)), HasGradientAt u (G y) y) :
    ∫ y in ball x r, |u y - ⨍ z in ball x r, u z| ≤
      2 ^ (finrank ℝ E + 1) * r * (volume (ball x r)).toReal ^ (1 / 2 : ℝ) *
        (∫ y in ball x r, ‖G y‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hBm : MeasurableSet (ball x r) := measurableSet_ball
  have : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  -- `G` is a.e. the gradient of `u` on the ball, hence measurable and bounded by `K` there
  have hGu : ∀ᵐ y ∂(volume.restrict (ball x r)), G y = ∇ u y := by
    filter_upwards [hG] with y hy
    exact hy.gradient.symm
  have hGm : AEStronglyMeasurable (fun y ↦ ‖G y‖) (volume.restrict (ball x r)) :=
    ((measurable_gradient u).aestronglyMeasurable.congr
      (hGu.mono fun _ h ↦ h.symm)).norm
  have hGK : ∀ᵐ y ∂(volume.restrict (ball x r)), ‖‖G y‖‖ ≤ K := by
    filter_upwards [hG, ae_restrict_mem hBm] with y hy hyB
    rw [norm_norm]
    exact norm_le_of_hasGradientAt_of_lipschitzOnWith (isOpen_ball.mem_nhds hyB) hu hy
  -- Cauchy–Schwarz
  have hCS : ∫ y in ball x r, ‖G y‖ ≤
      (volume (ball x r)).toReal ^ (1 / 2 : ℝ) * (∫ y in ball x r, ‖G y‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (ball x r))
      (p := 2) (q := 2) Real.HolderConjugate.two_two (f := fun _ ↦ (1 : ℝ))
      (g := fun y ↦ ‖G y‖) (Eventually.of_forall fun _ ↦ zero_le_one)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (memLp_const 1)
      (MemLp.of_bound hGm K hGK)
    simp only [one_mul, integral_const, smul_eq_mul, Real.rpow_two] at h
    simpa [measureReal_def] using h
  calc ∫ y in ball x r, |u y - ⨍ z in ball x r, u z|
      ≤ 2 ^ (finrank ℝ E + 1) * r * ∫ y in ball x r, ‖G y‖ :=
        integral_abs_sub_average_le_of_lipschitzOnWith hr hu hG
    _ ≤ _ := by
        rw [mul_assoc _ ((volume (ball x r)).toReal ^ (1 / 2 : ℝ))]
        gcongr

end BasicElliptic
