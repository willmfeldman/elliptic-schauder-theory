/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Div.Harnack.IterationStep
public import BasicElliptic.Div.Harnack.Poincare
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The logarithmic estimate in Moser's Harnack inequality

Let `D : BasicElliptic.Div.HarnackData E z lam Λ ν` (a nonnegative Lipschitz weak solution `w` of
`-div (a ∇w + w b) = ⟪c, ∇w⟫` on `B_4 = ball z 4`), `k > 0`, `ū = w + k` and
`m = ⨍_{B_2} log ū`. Then `log ū - m` is in weak `L¹(B_2)` with a bound depending only on
`finrank ℝ E`, `lam`, `Λ`, `ν`:

`|{x ∈ B_2 : s < |log ū(x) - m|}| ≤ logConst E lam Λ ν |B_2| / s` for all `s > 0`.

* `BasicElliptic.Div.HarnackData.integral_norm_gradient_log_le`:
  `∫_{B_2} ‖ū⁻¹ F‖² ≤ 8 energyConst lam Λ ν |B_4|`.
* `BasicElliptic.Div.HarnackData.measureReal_abs_log_sub_average_le`: the weak `L¹` bound above,
  and its one-sided forms `measureReal_log_sub_average_le`, `measureReal_average_sub_log_le`.

## Proof

The energy inequality `Div.energy_pow` with `β = -1` and the cutoff `η = cutoff z 2 3` (equal to
`1` on `B_2`, `|η|, ‖∇η‖ ≤ 1`) bounds `∫_{B_2} ‖∇ log ū‖² = ∫_{B_2} ‖F‖² / ū²` by
`4 energyConst ∫_{B_4} (‖∇η‖² + η²) ≤ 8 energyConst |B_4|`. Since `log ū` is Lipschitz on `B_2`
with a.e. gradient `ū⁻¹ F`, the `L¹` Poincaré inequality in `L²` gradient form gives
`∫_{B_2} |log ū - m| ≤ 2^{d+2} |B_2|^{1/2} (8 energyConst |B_4|)^{1/2} = logConst |B_2|`, using
`|B_4| = 2^d |B_2|`. Chebyshev's inequality concludes.
-/

public section

open MeasureTheory Metric Set Filter RealInnerProductSpace
open scoped Gradient Topology NNReal

namespace BasicElliptic.Div

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The constant of the logarithmic estimate
`Div.HarnackData.measureReal_abs_log_sub_average_le`:
`2^{d+2} (8 energyConst lam Λ ν 2^d)^{1/2}`, `d = finrank ℝ E`. -/
noncomputable def logConst (lam Λ ν : ℝ) : ℝ :=
  2 ^ (Module.finrank ℝ E + 2) *
    (8 * energyConst lam Λ ν * 2 ^ Module.finrank ℝ E) ^ (1 / 2 : ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem logConst_nonneg {lam Λ ν : ℝ} (hlam : 0 < lam) (hν : 0 ≤ ν) :
    0 ≤ logConst E lam Λ ν := by
  have := energyConst_pos (Λ := Λ) hlam hν
  unfold logConst
  positivity

/-- The volume of `B_4` is `2^d` times that of `B_2`. -/
theorem measureReal_ball_four (z : E) :
    volume.real (ball z 4) = 2 ^ Module.finrank ℝ E * volume.real (ball z 2) := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, measureReal_def,
    Measure.addHaar_ball_mul_of_pos volume z (by norm_num : (0 : ℝ) < 2),
    Measure.addHaar_real_ball_center, measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

namespace HarnackData

variable {z : E} {lam Λ ν : ℝ} (D : HarnackData E z lam Λ ν)

/-- The energy inequality `Div.energy_pow` for the test `η² ū^β`, `η` Lipschitz with compact
support in `B_4`, `ū = w + k`, `β ≠ 0`. -/
private theorem energy_cutoff_pow (hlam : 0 < lam) (hν : 0 ≤ ν) {k : ℝ} (hk : 0 < k) {β : ℝ}
    (hβ : β ≠ 0) {η : E → ℝ} {Kη : ℝ≥0} (hη : LipschitzWith Kη η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ ball z 4) :
    ∫ y in ball z 4, η y ^ 2 * (D.w y + k) ^ (β - 1) * ‖D.F y‖ ^ 2 ≤
      energyConst lam Λ ν * (1 + |β|⁻¹) ^ 2 *
        ∫ y in ball z 4, (‖∇ η y‖ ^ 2 + η y ^ 2) * (D.w y + k) ^ (β + 1) := by
  have hU : IsOpen (ball z 4) := isOpen_ball
  have hUfin : volume (ball z 4) < ⊤ := measure_ball_lt_top
  set Bβ := k ^ β + (D.Mw + k) ^ β with hBβ
  obtain ⟨Kp, hp⟩ := exists_lipschitzOnWith_rpow (D.lipschitzOnWith_add (k := k)) hk
    (fun y hy ↦ D.mem_Icc hy) β
  obtain ⟨Kψ, hψ⟩ := lipschitzWith_mul_of_tsupport_subset hU hη hηc hηU hp
    (fun y hy ↦ D.abs_rpow_le hk β hy)
  obtain ⟨Cη, hCη⟩ := hηc.exists_bound_of_continuous hη.continuous
  have hCη' : ∀ y, |η y| ≤ Cη := fun y ↦ by simpa using hCη y
  have hCη0 : 0 ≤ Cη := (abs_nonneg _).trans (hCη' z)
  obtain ⟨Kφ, hφ⟩ := lipschitzWith_mul_of_tsupport_subset hU hη hηc hηU hψ.lipschitzOnWith
    (M := Cη * Bβ) (fun y hy ↦ by
      rw [abs_mul]
      exact mul_le_mul (hCη' y) (D.abs_rpow_le hk β hy) (abs_nonneg _) hCη0)
  have hφc : HasCompactSupport (fun y ↦ η y * (η y * (D.w y + k) ^ β)) := hηc.mul_right
  have hφU := tsupport_mul_subset_of_tsupport_subset hηU (fun y ↦ η y * (D.w y + k) ^ β)
  set Φ : E → E := fun y ↦
    (2 * η y * (D.w y + k) ^ β) • ∇ η y + (β * η y ^ 2 * (D.w y + k) ^ (β - 1)) • D.F y
    with hΦdef
  have hΦ : ∀ᵐ y ∂(volume.restrict (ball z 4)),
      HasGradientAt (fun y ↦ η y * (η y * (D.w y + k) ^ β)) (Φ y) y := by
    filter_upwards [D.hsol.1, ae_restrict_of_ae (ae_hasGradientAt_of_lipschitzWith hη),
      ae_restrict_mem measurableSet_ball] with y hwy hηy hy
    have hu := hasGradientAt_rpow_const (hasGradientAt_add_const hwy k) (D.add_pos hk hy) β
    have h := hasGradientAt_mul hηy (hasGradientAt_mul hηy hu)
    convert h using 1
    simp only [hΦdef, smul_add, smul_smul]
    module
  have hG : AEStronglyMeasurable (fun y ↦ -(D.w y • D.b y)) (volume.restrict (ball z 4)) :=
    (D.aestronglyMeasurable_w.smul D.hb_meas).neg
  have hf : AEStronglyMeasurable (fun y ↦ ⟪D.c y, D.F y⟫) (volume.restrict (ball z 4)) :=
    D.hc_meas.inner D.hF_meas
  have hΛ : ∀ y ∈ ball z 4, 0 ≤ Λ := fun y hy ↦ (norm_nonneg _).trans (D.ha y hy).2
  have hT := D.hsol.2.integral_eq_of_lipschitzWith hU hUfin D.ha_meas D.hF_meas hG hf
    (M₁ := Λ * D.MF) (M₂ := D.Mw * ν) (M₃ := ν * D.MF)
    (fun y hy ↦ ((D.a y).le_opNorm _).trans
      (mul_le_mul (D.ha y hy).2 (D.hF y hy) (norm_nonneg _) (hΛ y hy)))
    (fun y hy ↦ by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (D.hw_nonneg y hy)]
      exact mul_le_mul (D.w_le hy) (D.hbc y hy).1 (norm_nonneg _)
        ((D.hw_nonneg y hy).trans (D.w_le hy)))
    (fun y hy ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (D.hbc y hy).2 (D.hF y hy) (norm_nonneg _) hν))
    hφ hφc hφU hΦ
  exact energy_pow measurableSet_ball hUfin hlam hν hk hβ D.ha_meas D.ha D.hb_meas D.hc_meas
    D.hbc D.aestronglyMeasurable_w (fun y hy ↦ ⟨D.hw_nonneg y hy, D.w_le hy⟩) D.hF_meas D.hF
    hη.continuous.aestronglyMeasurable (fun y _ ↦ hCη' y)
    (measurable_gradient η).aestronglyMeasurable
    (fun y _ ↦ norm_gradient_le_of_lipschitzWith hη y)
    (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl) hT

/-- **Gradient bound for `log ū`.** For `k > 0`, `ū = w + k`:
`∫_{B_2} ‖ū⁻¹ F‖² ≤ 8 energyConst lam Λ ν |B_4|`. -/
theorem integral_norm_gradient_log_le (hlam : 0 < lam) (hν : 0 ≤ ν) {k : ℝ} (hk : 0 < k) :
    ∫ y in ball z 2, ‖(D.w y + k)⁻¹ • D.F y‖ ^ 2 ≤
      8 * energyConst lam Λ ν * volume.real (ball z 4) := by
  have hrs : (2 : ℝ) < 3 := by norm_num
  have h24 : ball z 2 ⊆ ball z 4 := ball_subset_ball (by norm_num)
  have hUfin : volume (ball z 4) < ⊤ := measure_ball_lt_top
  set η := cutoff z 2 3 with hηdef
  have hη := lipschitzWith_cutoff (z := z) hrs
  have hηc : HasCompactSupport η := hasCompactSupport_cutoff hrs
  have hηU : tsupport η ⊆ ball z 4 :=
    (tsupport_cutoff_subset hrs).trans (closedBall_subset_ball (by norm_num))
  have hE := D.energy_cutoff_pow hlam hν hk (β := -1) (by norm_num) hη hηc hηU
  have e1 : ((1 : ℝ) + |(-1 : ℝ)|⁻¹) ^ 2 = 4 := by norm_num
  simp only [show (-1 : ℝ) + 1 = 0 by norm_num, Real.rpow_zero, mul_one, e1] at hE
  have hηb : ∀ y, η y ^ 2 ≤ 1 := fun y ↦ by
    rw [← sq_abs]; nlinarith [abs_cutoff_le_one (z := z) (r := 2) (s := 3) y, abs_nonneg (η y)]
  have hDη : ∀ y, ‖∇ η y‖ ^ 2 ≤ 1 := fun y ↦ by
    have := norm_gradient_cutoff_le (z := z) hrs y
    norm_num at this
    nlinarith [norm_nonneg (∇ η y)]
  -- the right side
  have hR : ∫ y in ball z 4, (‖∇ η y‖ ^ 2 + η y ^ 2) ≤ 2 * volume.real (ball z 4) := by
    have hm : AEStronglyMeasurable (fun y ↦ ‖∇ η y‖ ^ 2 + η y ^ 2)
        (volume.restrict (ball z 4)) :=
      ((measurable_gradient η).norm.pow_const 2 |>.add
        (hη.continuous.measurable.pow_const 2)).aestronglyMeasurable
    have hi : IntegrableOn (fun y ↦ ‖∇ η y‖ ^ 2 + η y ^ 2) (ball z 4) :=
      integrableOn_of_abs_le measurableSet_ball hUfin hm (C := 2) fun y _ ↦ by
        rw [abs_of_nonneg (by positivity)]; linarith [hηb y, hDη y]
    calc ∫ y in ball z 4, (‖∇ η y‖ ^ 2 + η y ^ 2) ≤ ∫ _ in ball z 4, (2 : ℝ) :=
          setIntegral_mono_on hi (integrableOn_const hUfin.ne) measurableSet_ball
            fun y _ ↦ by linarith [hηb y, hDη y]
      _ = 2 * volume.real (ball z 4) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  -- the left side
  set B := k ^ ((-1 : ℝ) - 1) + (D.Mw + k) ^ ((-1 : ℝ) - 1) with hB
  have hLi : IntegrableOn (fun y ↦ η y ^ 2 * (D.w y + k) ^ ((-1 : ℝ) - 1) * ‖D.F y‖ ^ 2)
      (ball z 4) := by
    have hm : AEStronglyMeasurable
        (fun y ↦ η y ^ 2 * (D.w y + k) ^ ((-1 : ℝ) - 1) * ‖D.F y‖ ^ 2)
        (volume.restrict (ball z 4)) :=
      ((hη.continuous.aestronglyMeasurable.pow 2).mul
        ((D.continuousOn_rpow hk _).aestronglyMeasurable measurableSet_ball)).mul
        (D.hF_meas.norm.pow 2)
    refine integrableOn_of_abs_le measurableSet_ball hUfin hm (C := 1 * B * D.MF ^ 2)
      fun y hy ↦ ?_
    have hu := D.add_pos hk hy
    have h1 := D.abs_rpow_le hk ((-1 : ℝ) - 1) hy
    rw [abs_of_nonneg (Real.rpow_nonneg hu.le _)] at h1
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hu.le _))
      (sq_nonneg _))]
    have h3 : ‖D.F y‖ ^ 2 ≤ D.MF ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (D.hF y hy) 2
    exact mul_le_mul (mul_le_mul (hηb y) h1 (Real.rpow_nonneg hu.le _) zero_le_one) h3
      (sq_nonneg _) (mul_nonneg zero_le_one ((Real.rpow_nonneg hu.le _).trans h1))
  have hL : ∫ y in ball z 2, ‖(D.w y + k)⁻¹ • D.F y‖ ^ 2 =
      ∫ y in ball z 2, η y ^ 2 * (D.w y + k) ^ ((-1 : ℝ) - 1) * ‖D.F y‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    have hu := D.add_pos hk (h24 hy)
    simp only [hηdef, cutoff_eq_one hrs hy, one_pow, one_mul]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu,
      show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hu.le, Real.rpow_two, mul_pow, inv_pow]
  have hL2 : ∫ y in ball z 2, η y ^ 2 * (D.w y + k) ^ ((-1 : ℝ) - 1) * ‖D.F y‖ ^ 2 ≤
      ∫ y in ball z 4, η y ^ 2 * (D.w y + k) ^ ((-1 : ℝ) - 1) * ‖D.F y‖ ^ 2 :=
    setIntegral_mono_set hLi (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦
      by have := D.add_pos hk hy; positivity) (Eventually.of_forall h24)
  rw [hL]
  have h0 : (0 : ℝ) ≤ energyConst lam Λ ν := (energyConst_pos hlam hν).le
  calc _ ≤ _ := hL2
    _ ≤ energyConst lam Λ ν * 4 * ∫ y in ball z 4, (‖∇ η y‖ ^ 2 + η y ^ 2) := hE
    _ ≤ energyConst lam Λ ν * 4 * (2 * volume.real (ball z 4)) := by gcongr
    _ = _ := by ring

/-- **Logarithmic estimate** (weak `L¹` bound for `log ū`). For `k > 0`, `ū = w + k`,
`m = ⨍_{B_2} log ū` and `s > 0`:
`|{x ∈ B_2 : s < |log ū(x) - m|}| ≤ logConst E lam Λ ν |B_2| / s`. -/
theorem measureReal_abs_log_sub_average_le (hlam : 0 < lam) (hν : 0 ≤ ν) {k : ℝ} (hk : 0 < k)
    {s : ℝ} (hs : 0 < s) :
    volume.real {x | x ∈ ball z 2 ∧
        s < |Real.log (D.w x + k) - ⨍ y in ball z 2, Real.log (D.w y + k)|} ≤
      logConst E lam Λ ν * volume.real (ball z 2) / s := by
  set u : E → ℝ := fun y ↦ Real.log (D.w y + k) with hudef
  set m := ⨍ y in ball z 2, u y with hm
  have h24 : ball z 2 ⊆ ball z 4 := ball_subset_ball (by norm_num)
  obtain ⟨Ku, hu⟩ := exists_lipschitzOnWith_log (D.lipschitzOnWith_add (k := k)) hk
    (fun y hy ↦ D.mem_Icc hy)
  have hu2 : LipschitzOnWith Ku u (ball z 2) := hu.mono h24
  have hG : ∀ᵐ y ∂(volume.restrict (ball z 2)),
      HasGradientAt u ((D.w y + k)⁻¹ • D.F y) y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h24 D.hsol.1,
      ae_restrict_mem measurableSet_ball] with y hwy hy
    exact hasGradientAt_log (hasGradientAt_add_const hwy k) (D.add_pos hk (h24 hy)).ne'
  have hP := integral_abs_sub_average_le_mul_sqrt_of_lipschitzOnWith (by norm_num : (0 : ℝ) < 2)
    hu2 hG
  -- the gradient bound and `|B_4| = 2^d |B_2|`
  set d := Module.finrank ℝ E with hd
  set V := volume.real (ball z 2) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set E₀ := energyConst lam Λ ν with hE₀
  have hE₀0 : 0 ≤ E₀ := (energyConst_pos hlam hν).le
  have hgrad := D.integral_norm_gradient_log_le hlam hν hk
  rw [measureReal_ball_four, ← hd, ← hV, ← hE₀] at hgrad
  have hsq : (∫ y in ball z 2, ‖(D.w y + k)⁻¹ • D.F y‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      (8 * E₀ * 2 ^ d) ^ (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hV0]
    exact Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball fun _ _ ↦ by positivity)
      (by linarith) (by norm_num)
  have hVV : V ^ (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ) = V := by
    rw [← Real.rpow_add' hV0 (by norm_num)]; norm_num
  have hI : ∫ y in ball z 2, |u y - m| ≤ logConst E lam Λ ν * V := by
    refine hP.trans ?_
    rw [← measureReal_def, ← hV]
    calc 2 ^ (d + 1) * 2 * V ^ (1 / 2 : ℝ) *
          (∫ y in ball z 2, ‖(D.w y + k)⁻¹ • D.F y‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        2 ^ (d + 1) * 2 * V ^ (1 / 2 : ℝ) * ((8 * E₀ * 2 ^ d) ^ (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = 2 ^ (d + 2) * (8 * E₀ * 2 ^ d) ^ (1 / 2 : ℝ) * (V ^ (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ)) := by
          ring
      _ = logConst E lam Λ ν * V := by rw [hVV, logConst, ← hd, ← hE₀]
  -- integrability of `|u - m|` on `B_2`
  have hint : Integrable (fun y ↦ |u y - m|) (volume.restrict (ball z 2)) := by
    have hm' : AEStronglyMeasurable (fun y ↦ |u y - m|) (volume.restrict (ball z 2)) :=
      ((hu2.continuousOn.sub continuousOn_const).abs).aestronglyMeasurable measurableSet_ball
    refine integrableOn_of_abs_le measurableSet_ball measure_ball_lt_top hm'
      (C := Ku * 2 + |u z - m|) fun y hy ↦ ?_
    have h1 := hu2.dist_le_mul y hy z (mem_ball_self (by norm_num))
    rw [Real.dist_eq] at h1
    have h2 : (Ku : ℝ) * dist y z ≤ Ku * 2 :=
      mul_le_mul_of_nonneg_left (mem_ball.1 hy).le Ku.coe_nonneg
    rw [abs_abs]
    calc |u y - m| ≤ |u y - u z| + |u z - m| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  -- Chebyshev
  have hC := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun y ↦ abs_nonneg (u y - m)) hint s
  rw [measureReal_restrict_apply' measurableSet_ball] at hC
  have hsub : {x | x ∈ ball z 2 ∧ s < |u x - m|} ⊆ {x | s ≤ |u x - m|} ∩ ball z 2 :=
    fun x hx ↦ ⟨le_of_lt hx.2, hx.1⟩
  have hfin : volume ({x | s ≤ |u x - m|} ∩ ball z 2) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  rw [le_div_iff₀ hs]
  calc volume.real {x | x ∈ ball z 2 ∧ s < |u x - m|} * s ≤
        s * volume.real ({x | s ≤ |u x - m|} ∩ ball z 2) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) hs.le
    _ ≤ _ := hC.trans hI

/-- **Logarithmic estimate, upper tail.** For `k > 0`, `ū = w + k`, `m = ⨍_{B_2} log ū`, `s > 0`:
`|{x ∈ B_2 : s < log ū(x) - m}| ≤ logConst E lam Λ ν |B_2| / s`. -/
theorem measureReal_log_sub_average_le (hlam : 0 < lam) (hν : 0 ≤ ν) {k : ℝ} (hk : 0 < k)
    {s : ℝ} (hs : 0 < s) :
    volume.real {x | x ∈ ball z 2 ∧
        s < Real.log (D.w x + k) - ⨍ y in ball z 2, Real.log (D.w y + k)} ≤
      logConst E lam Λ ν * volume.real (ball z 2) / s := by
  refine le_trans (measureReal_mono (fun x (hx : x ∈ ball z 2 ∧ _) ↦
    (⟨hx.1, hx.2.trans_le (le_abs_self _)⟩ : x ∈ ball z 2 ∧ _)) ?_)
    (D.measureReal_abs_log_sub_average_le hlam hν hk hs)
  refine ne_top_of_le_ne_top (measure_ball_lt_top (x := z) (r := 2)).ne (measure_mono ?_)
  intro x hx
  exact hx.1

/-- **Logarithmic estimate, lower tail.** For `k > 0`, `ū = w + k`, `m = ⨍_{B_2} log ū`, `s > 0`:
`|{x ∈ B_2 : s < m - log ū(x)}| ≤ logConst E lam Λ ν |B_2| / s`. -/
theorem measureReal_average_sub_log_le (hlam : 0 < lam) (hν : 0 ≤ ν) {k : ℝ} (hk : 0 < k)
    {s : ℝ} (hs : 0 < s) :
    volume.real {x | x ∈ ball z 2 ∧
        s < (⨍ y in ball z 2, Real.log (D.w y + k)) - Real.log (D.w x + k)} ≤
      logConst E lam Λ ν * volume.real (ball z 2) / s := by
  refine le_trans (measureReal_mono (fun x (hx : x ∈ ball z 2 ∧ _) ↦
    (⟨hx.1, hx.2.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)⟩ : x ∈ ball z 2 ∧ _)) ?_)
    (D.measureReal_abs_log_sub_average_le hlam hν hk hs)
  refine ne_top_of_le_ne_top (measure_ball_lt_top (x := z) (r := 2)).ne (measure_mono ?_)
  intro x hx
  exact hx.1

end HarnackData

end BasicElliptic.Div
