/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Div.Harnack.BombieriGiusti
public import BasicElliptic.Div.Harnack.LogEstimate
public import BasicElliptic.Div.Harnack.Rescale

/-!
# Moser's Harnack inequality from the Moser bounds

The Moser iteration gives, for `D : BasicElliptic.Div.HarnackData E z lam Λ ν`, `k > 0`,
`ū = w + k` and `1 ≤ ρ' < ρ ≤ 2`, pointwise bounds of small powers of `ū` by their averages:

* `BasicElliptic.Div.MoserNegBound E lam Λ ν A γ`: for `0 < p ≤ 1` and `x ∈ B_ρ'`,
  `ū(x)^{-p} ≤ A (ρ - ρ')^{-γ} |B_2|⁻¹ ∫_{B_ρ} ū^{-p}`;
* `BasicElliptic.Div.MoserPosBound E lam Λ ν A γ`: for `0 < p ≤ 1/2` and `x ∈ B_ρ'`,
  `ū(x)^p ≤ A (ρ - ρ')^{-γ} |B_2|⁻¹ ∫_{B_ρ} ū^p`.

Given these for all admissible `lam, Λ, ν` (with `A, γ` depending only on `E, lam, Λ, ν`),

* `BasicElliptic.Div.harnackUnitStatement_of_moser` proves `Div.HarnackUnitStatement E`, and
* `BasicElliptic.Div.harnackStatement_of_moser` proves `Div.HarnackStatement E`.

## Proof

Let `m = ⨍_{B_2} log ū`. Apply the Bombieri–Giusti lemma `bombieri_giusti` with
`U σ = B_{2σ}`, `θ = 1/2`:

* to `f = e^{log ū - m} = ū / e^m`: hypothesis (H1) is `MoserPosBound` with `ρ' = 2σ'`,
  `ρ = 2σ` (the factor `e^{-mα}` cancels and `(2σ - 2σ')^{-γ} = 2^{-γ} (σ - σ')^{-γ}`),
  `α₀ = 1/2`; (H2) is the logarithmic estimate `HarnackData.measureReal_log_sub_average_le`.
  Hence `ū ≤ A₁ e^m` on `B_1`;
* to `f = e^{m - log ū} = e^m / ū`, with `MoserNegBound` (`α₀ = 1`) and
  `HarnackData.measureReal_average_sub_log_le`. Hence `e^m ≤ A₂ ū` on `B_1`.

So `w(x) ≤ ū(x) ≤ A₁ A₂ (w(x') + k)` for `x, x' ∈ B_1`, with `A₁, A₂` independent of `k`; let
`k ↓ 0`. The constant is `max 1 (A₁ A₂)`.
-/

public section

open MeasureTheory Metric Set Filter RealInnerProductSpace
open scoped Gradient Topology NNReal

namespace BasicElliptic.Div

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Moser bound for negative powers**: for all unit-scale data `D`, `k > 0`, `1 ≤ ρ' < ρ ≤ 2`,
`0 < p ≤ 1` and `x ∈ B_ρ'(z)`, `ū(x)^{-p} ≤ A (ρ - ρ')^{-γ} |B_2|⁻¹ ∫_{B_ρ} ū^{-p}`,
`ū = w + k`. -/
@[expose] def MoserNegBound (lam Λ ν A γ : ℝ) : Prop :=
  ∀ (z : E) (D : HarnackData E z lam Λ ν) (k : ℝ), 0 < k → ∀ ρ' ρ : ℝ, 1 ≤ ρ' → ρ' < ρ → ρ ≤ 2 →
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ x ∈ ball z ρ',
      (D.w x + k) ^ (-p) ≤ A * (ρ - ρ') ^ (-γ) *
        ((volume.real (ball z 2))⁻¹ * ∫ y in ball z ρ, (D.w y + k) ^ (-p))

/-- **Moser bound for small positive powers**: for all unit-scale data `D`, `k > 0`,
`1 ≤ ρ' < ρ ≤ 2`, `0 < p ≤ 1/2` and `x ∈ B_ρ'(z)`,
`ū(x)^p ≤ A (ρ - ρ')^{-γ} |B_2|⁻¹ ∫_{B_ρ} ū^p`, `ū = w + k`. -/
@[expose] def MoserPosBound (lam Λ ν A γ : ℝ) : Prop :=
  ∀ (z : E) (D : HarnackData E z lam Λ ν) (k : ℝ), 0 < k → ∀ ρ' ρ : ℝ, 1 ≤ ρ' → ρ' < ρ → ρ ≤ 2 →
    ∀ p : ℝ, 0 < p → p ≤ 1 / 2 → ∀ x ∈ ball z ρ',
      (D.w x + k) ^ p ≤ A * (ρ - ρ') ^ (-γ) *
        ((volume.real (ball z 2))⁻¹ * ∫ y in ball z ρ, (D.w y + k) ^ p)

variable {E}

private theorem exp_log_sub_rpow {u : ℝ} (hu : 0 < u) (m α : ℝ) :
    Real.exp (Real.log u - m) ^ α = u ^ α * Real.exp (-(m * α)) := by
  rw [← Real.exp_mul, Real.rpow_def_of_pos hu, ← Real.exp_add]; congr 1; ring

private theorem exp_sub_log_rpow {u : ℝ} (hu : 0 < u) (m α : ℝ) :
    Real.exp (m - Real.log u) ^ α = u ^ (-α) * Real.exp (m * α) := by
  rw [← Real.exp_mul, Real.rpow_def_of_pos hu, ← Real.exp_add]; congr 1; ring

/-- The Bombieri–Giusti lemma on the balls `U σ = B_{2σ}`, `θ = 1/2`, with (H1) in the form of
the Moser bounds (radii `1 ≤ ρ' < ρ ≤ 2`). -/
private theorem le_bgConst_of_moser {A γ α₀ CL : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀)
    {g : E → ℝ} (hg : ∀ x ∈ ball (0 : E) 4, 0 < g x) (hgbdd : ∃ M, ∀ x ∈ ball (0 : E) 2, g x ≤ M)
    (hmoser : ∀ ρ' ρ : ℝ, 1 ≤ ρ' → ρ' < ρ → ρ ≤ 2 → ∀ p : ℝ, 0 < p → p ≤ α₀ →
      ∀ x ∈ ball (0 : E) ρ', g x ^ p ≤ A * (ρ - ρ') ^ (-γ) *
        ((volume.real (ball (0 : E) 2))⁻¹ * ∫ y in ball (0 : E) ρ, g y ^ p))
    (hlog : ∀ s : ℝ, 0 < s → volume.real {x | x ∈ ball (0 : E) 2 ∧ s < Real.log (g x)} ≤
      CL * volume.real (ball (0 : E) 2) / s) :
    ∀ x ∈ ball (0 : E) 1, g x ≤ bgConst (1 / 2) γ (max 1 (max (A * 2 ^ (-γ)) CL)) α₀ := by
  set Cb := max 1 (max (A * 2 ^ (-γ)) CL) with hCb
  have hACb : A * 2 ^ (-γ) ≤ Cb := (le_max_left _ _).trans (le_max_right _ _)
  have hCLCb : CL ≤ Cb := (le_max_right _ _).trans (le_max_right _ _)
  intro x hx
  refine bombieri_giusti (θ := 1 / 2) (γ := γ) (C := Cb) (α₀ := α₀) (by norm_num) (by norm_num) hγ
    (le_max_left _ _) hα₀ volume (fun σ ↦ ball (0 : E) (2 * σ)) g
    (fun σ' σ _ h _ ↦ ball_subset_ball (by linarith)) (fun _ _ _ ↦ measurableSet_ball)
    measure_ball_lt_top (fun y hy ↦ hg y (ball_subset_ball (by norm_num) hy)) ?_ ?_ ?_ x
    (by rwa [show (2 : ℝ) * (1 / 2) = 1 by norm_num])
  · obtain ⟨M, hM⟩ := hgbdd
    exact ⟨M, fun y hy ↦ hM y (by simpa using hy)⟩
  · intro σ' σ α h1 h2 h3 hα hαle y hy
    change g y ^ α ≤ Cb * (σ - σ') ^ (-γ) *
      ((volume.real (ball (0 : E) (2 * 1)))⁻¹ * ∫ y in ball (0 : E) (2 * σ), g y ^ α)
    rw [mul_one]
    have hM := hmoser (2 * σ') (2 * σ) (by linarith) (by linarith) (by linarith) α hα hαle y hy
    rw [← mul_sub, Real.mul_rpow (by norm_num) (by linarith)] at hM
    have hI : 0 ≤ (volume.real (ball (0 : E) 2))⁻¹ * ∫ y in ball (0 : E) (2 * σ), g y ^ α :=
      mul_nonneg (inv_nonneg.2 measureReal_nonneg) (setIntegral_nonneg measurableSet_ball
        fun y hy ↦ Real.rpow_nonneg (hg y (ball_subset_ball (by linarith) hy)).le α)
    have ht : 0 ≤ (σ - σ') ^ (-γ) := Real.rpow_nonneg (by linarith) _
    calc g y ^ α ≤ A * (2 ^ (-γ) * (σ - σ') ^ (-γ)) *
          ((volume.real (ball (0 : E) 2))⁻¹ * ∫ y in ball (0 : E) (2 * σ), g y ^ α) := hM
      _ = A * 2 ^ (-γ) * ((σ - σ') ^ (-γ) *
          ((volume.real (ball (0 : E) 2))⁻¹ * ∫ y in ball (0 : E) (2 * σ), g y ^ α)) := by ring
      _ ≤ Cb * ((σ - σ') ^ (-γ) *
          ((volume.real (ball (0 : E) 2))⁻¹ * ∫ y in ball (0 : E) (2 * σ), g y ^ α)) :=
        mul_le_mul_of_nonneg_right hACb (mul_nonneg ht hI)
      _ = _ := by ring
  · intro s hs
    rw [mul_one]
    exact (hlog s hs).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCLCb measureReal_nonneg) hs.le)

/-- **Moser's Harnack inequality at unit scale from the Moser bounds.** If the Moser bounds
`MoserNegBound` and `MoserPosBound` hold with constants depending only on `lam, Λ, ν` (for a
given `E`), then `Div.HarnackUnitStatement E` holds. -/
theorem harnackUnitStatement_of_moser
    (hneg : 2 ≤ Module.finrank ℝ E → ∀ lam Λ ν : ℝ, 0 < lam → lam ≤ Λ → 0 ≤ ν →
      ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ MoserNegBound E lam Λ ν A γ)
    (hpos : 2 ≤ Module.finrank ℝ E → ∀ lam Λ ν : ℝ, 0 < lam → lam ≤ Λ → 0 ≤ ν →
      ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ MoserPosBound E lam Λ ν A γ) :
    HarnackUnitStatement E := by
  unfold HarnackUnitStatement
  intro hd lam Λ ν hlam hlamΛ hν
  obtain ⟨An, γn, hAn, hγn, hN⟩ := hneg hd lam Λ ν hlam hlamΛ hν
  obtain ⟨Ap, γp, hAp, hγp, hP⟩ := hpos hd lam Λ ν hlam hlamΛ hν
  set CL := logConst E lam Λ ν with hCL
  set A₁ := bgConst (1 / 2) γp (max 1 (max (Ap * 2 ^ (-γp)) CL)) (1 / 2) with hA₁
  set A₂ := bgConst (1 / 2) γn (max 1 (max (An * 2 ^ (-γn)) CL)) 1 with hA₂
  have hA₁0 : 0 < A₁ := bgConst_pos _ _ _ _
  have hA₂0 : 0 < A₂ := bgConst_pos _ _ _ _
  refine ⟨max 1 (A₁ * A₂), le_max_left _ _, ?_⟩
  intro a b c F w ha_meas ha hb_meas hc_meas hbc ⟨K, hK⟩ hw_nonneg hF_meas ⟨MF, hMF⟩ hsol
    x hx x' hx'
  obtain ⟨D, hDw⟩ : ∃ D : HarnackData E 0 lam Λ ν, D.w = w :=
    ⟨HarnackData.mk a b c F w ha_meas ha hb_meas hc_meas hbc K hK hw_nonneg hF_meas MF hMF hsol,
      rfl⟩
  have h14 : ball (0 : E) 1 ⊆ ball 0 4 := ball_subset_ball (by norm_num)
  have h24 : ball (0 : E) 2 ⊆ ball 0 4 := ball_subset_ball (by norm_num)
  have key : ∀ k : ℝ, 0 < k → D.w x + k ≤ A₁ * A₂ * (D.w x' + k) := by
    intro k hk
    set m := ⨍ y in ball (0 : E) 2, Real.log (D.w y + k) with hm
    have hu : ∀ y ∈ ball (0 : E) 4, 0 < D.w y + k := fun y hy ↦ D.add_pos hk hy
    -- the upper bound `ū ≤ A₁ e^m` on `B_1`
    have hup : ∀ y ∈ ball (0 : E) 1, Real.exp (Real.log (D.w y + k) - m) ≤ A₁ := by
      refine le_bgConst_of_moser hγp (by norm_num)
        (g := fun y ↦ Real.exp (Real.log (D.w y + k) - m)) (fun _ _ ↦ Real.exp_pos _)
        ⟨Real.exp (Real.log (D.Mw + k) - m), fun y hy ↦ ?_⟩ ?_ ?_
      · exact Real.exp_le_exp.2 (by
          linarith [Real.log_le_log (hu y (h24 hy)) (D.mem_Icc (k := k) (h24 hy)).2])
      · intro ρ' ρ h1 h2 h3 p hp hp2 y hy
        have hρ4 : ball (0 : E) ρ ⊆ ball 0 4 := ball_subset_ball (by linarith)
        have hM := hP 0 D k hk ρ' ρ h1 h2 h3 p hp hp2 y hy
        have hI : ∫ y in ball (0 : E) ρ, Real.exp (Real.log (D.w y + k) - m) ^ p =
            (∫ y in ball (0 : E) ρ, (D.w y + k) ^ p) * Real.exp (-(m * p)) := by
          rw [← integral_mul_const]
          exact setIntegral_congr_fun measurableSet_ball fun y hy ↦
            exp_log_sub_rpow (hu y (hρ4 hy)) m p
        rw [hI, exp_log_sub_rpow (hu y (hρ4 (ball_subset_ball h2.le hy)))]
        calc (D.w y + k) ^ p * Real.exp (-(m * p)) ≤
            Ap * (ρ - ρ') ^ (-γp) * ((volume.real (ball (0 : E) 2))⁻¹ *
              ∫ y in ball (0 : E) ρ, (D.w y + k) ^ p) * Real.exp (-(m * p)) :=
            mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le
          _ = _ := by ring
      · intro s hs
        simp only [Real.log_exp]
        exact D.measureReal_log_sub_average_le hlam hν hk hs
    -- the lower bound `e^m ≤ A₂ ū` on `B_1`
    have hlow : ∀ y ∈ ball (0 : E) 1, Real.exp (m - Real.log (D.w y + k)) ≤ A₂ := by
      refine le_bgConst_of_moser hγn one_pos
        (g := fun y ↦ Real.exp (m - Real.log (D.w y + k))) (fun _ _ ↦ Real.exp_pos _)
        ⟨Real.exp (m - Real.log k), fun y hy ↦ ?_⟩ ?_ ?_
      · exact Real.exp_le_exp.2 (by
          linarith [Real.log_le_log hk (D.mem_Icc (k := k) (h24 hy)).1])
      · intro ρ' ρ h1 h2 h3 p hp hp2 y hy
        have hρ4 : ball (0 : E) ρ ⊆ ball 0 4 := ball_subset_ball (by linarith)
        have hM := hN 0 D k hk ρ' ρ h1 h2 h3 p hp hp2 y hy
        have hI : ∫ y in ball (0 : E) ρ, Real.exp (m - Real.log (D.w y + k)) ^ p =
            (∫ y in ball (0 : E) ρ, (D.w y + k) ^ (-p)) * Real.exp (m * p) := by
          rw [← integral_mul_const]
          exact setIntegral_congr_fun measurableSet_ball fun y hy ↦
            exp_sub_log_rpow (hu y (hρ4 hy)) m p
        rw [hI, exp_sub_log_rpow (hu y (hρ4 (ball_subset_ball h2.le hy)))]
        calc (D.w y + k) ^ (-p) * Real.exp (m * p) ≤
            An * (ρ - ρ') ^ (-γn) * ((volume.real (ball (0 : E) 2))⁻¹ *
              ∫ y in ball (0 : E) ρ, (D.w y + k) ^ (-p)) * Real.exp (m * p) :=
            mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le
          _ = _ := by ring
      · intro s hs
        simp only [Real.log_exp]
        exact D.measureReal_average_sub_log_le hlam hν hk hs
    have e1 : D.w x + k = Real.exp (Real.log (D.w x + k) - m) * Real.exp m := by
      rw [← Real.exp_add, sub_add_cancel, Real.exp_log (hu x (h14 hx))]
    have e2 : Real.exp m = Real.exp (m - Real.log (D.w x' + k)) * (D.w x' + k) := by
      rw [Real.exp_sub, Real.exp_log (hu x' (h14 hx')),
        div_mul_cancel₀ _ (hu x' (h14 hx')).ne']
    have hu' := hu x' (h14 hx')
    calc D.w x + k = Real.exp (Real.log (D.w x + k) - m) * Real.exp m := e1
      _ ≤ A₁ * Real.exp m := mul_le_mul_of_nonneg_right (hup x hx) (Real.exp_pos _).le
      _ = A₁ * (Real.exp (m - Real.log (D.w x' + k)) * (D.w x' + k)) := by rw [← e2]
      _ ≤ A₁ * (A₂ * (D.w x' + k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hlow x' hx') hu'.le) hA₁0.le
      _ = A₁ * A₂ * (D.w x' + k) := by ring
  rw [hDw] at key
  have hAA : 0 < A₁ * A₂ := mul_pos hA₁0 hA₂0
  have hw' : 0 ≤ w x' := hw_nonneg x' (h14 hx')
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h := key (ε / (A₁ * A₂)) (div_pos hε hAA)
  rw [mul_add, mul_div_cancel₀ _ hAA.ne'] at h
  have h2 : A₁ * A₂ * w x' ≤ max 1 (A₁ * A₂) * w x' :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hw'
  have h3 : 0 < ε / (A₁ * A₂) := div_pos hε hAA
  linarith

/-- **Moser's Harnack inequality from the Moser bounds**: `Div.HarnackStatement E` follows from
`MoserNegBound` and `MoserPosBound` (with constants depending only on `lam, Λ, ν`) by
`harnackUnitStatement_of_moser` and rescaling (`Div.harnackStatement_of_unit`). -/
theorem harnackStatement_of_moser
    (hneg : 2 ≤ Module.finrank ℝ E → ∀ lam Λ ν : ℝ, 0 < lam → lam ≤ Λ → 0 ≤ ν →
      ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ MoserNegBound E lam Λ ν A γ)
    (hpos : 2 ≤ Module.finrank ℝ E → ∀ lam Λ ν : ℝ, 0 < lam → lam ≤ Λ → 0 ≤ ν →
      ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ MoserPosBound E lam Λ ν A γ) :
    HarnackStatement E :=
  harnackStatement_of_unit (harnackUnitStatement_of_moser hneg hpos)

end BasicElliptic.Div
