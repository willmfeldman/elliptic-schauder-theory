/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Div.Harnack.IterationStep
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Moser's iteration

Unit-scale setting of `BasicElliptic.Div.HarnackData` (`ū = w + k`, `k > 0`, on `B_4 = ball z 4`),
assuming the Sobolev inequality `HasSobolevIneq E χ CS` with `χ > 1`.

* `BasicElliptic.Div.HarnackData.moser_iter`: the iteration of the reverse Hölder step
  `Div.HarnackData.reverse_holder` along the exponents `q₀ χ^j` and the radii
  `ρ' + 2^{-j} (ρ - ρ')`. If `0 < |q₀| ≤ 2` and `|q₀ χ^j - 1| ≥ κ > 0` for all `j`, then for
  `1 ≤ ρ' < ρ ≤ 2` and `x ∈ B_ρ'`,
  `ū(x)^{q₀} ≤ iterConst χ C₁ κ (ρ - ρ')^{-iterExp χ} ∫_{B_ρ} ū^{q₀}`.
* `BasicElliptic.Div.moser_neg` (negative powers): there are `A ≥ 1`, `γ > 0` (depending only on
  `E, lam, Λ, ν, χ, CS`) with
  `ū(x)^{-p} ≤ A (ρ - ρ')^{-γ} |B_2|⁻¹ ∫_{B_ρ} ū^{-p}` for `0 < p ≤ 1`.
* `BasicElliptic.Div.moser_pos` (small positive powers, `χ ≤ 2`): the same for `ū^p`,
  `0 < p ≤ 1/2`.

With `U σ = ball z (2σ)`, `θ = 1/2` and `ρ = 2σ`, these give hypothesis (H1) of the
Bombieri–Giusti lemma `bombieri_giusti` for `f = ū / L` and `f = L / ū` (`L > 0`).

## Proof

Let `I_j = ∫_{B_{ρ_j}} ū^{q_j}`, `q_j = q₀ χ^j`, `ρ_j = ρ' + 2^{-j} δ`, `δ = ρ - ρ'`. The step gives
`I_{j+1}^{1/χ} ≤ X Y^j I_j`, `X = 36 C₁ (1 + κ⁻¹)² δ⁻²`, `Y = 4 χ²`, hence
`I_j^{χ^{-j}} ≤ X^{Σ χ^{-i}} Y^{Σ i χ^{-i}} I_0 ≤ X^{σ₁} Y^{σ₂} I_0` with the sums of the
geometric series `σ₁ = (1 - χ⁻¹)⁻¹`, `σ₂ = χ⁻¹ (1 - χ⁻¹)⁻²`. If `t < ū(x)^{q₀}`, then
`ū^{q₀} > t` on a small ball `B` around `x` (continuity), so `I_j^{χ^{-j}} ≥ |B|^{χ^{-j}} t → t`.
The negative powers use `q₀ = -p`, `κ = 1`. For the positive powers the exponents `q_j` must stay
away from `1` (where `β = q - 1 = 0`): replace `p` by `p' = χ^{-1/2} χ^{-N-1} ∈ (p/χ, p]`, so that
every `q_j` is `≤ χ^{-1/2}` or `≥ χ^{1/2}` (`κ = 1 - χ^{-1/2}`), and return to `p` by Jensen's
inequality `(⨍ ū^{p'})^{p/p'} ≤ ⨍ ū^p`; the constant is raised to the power `p/p' ≤ χ`, so it
stays uniform in `p`.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.
  14 (1961), 577–591.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Thms 8.17, 8.18.
-/

public section

open MeasureTheory Metric Set Filter
open scoped Topology NNReal

namespace BasicElliptic

namespace Div

/-! ### The numerical iteration -/

/-- The partial sums of `Σ r^i` and `Σ i r^i` are bounded by the full sums. -/
private theorem geom_partial_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    (∑ i ∈ Finset.range j, r ^ i) ≤ (1 - r)⁻¹ ∧
      (∑ i ∈ Finset.range j, (i : ℝ) * r ^ i) ≤ r / (1 - r) ^ 2 := by
  refine ⟨sum_le_hasSum _ (fun i _ ↦ pow_nonneg hr0 i) (hasSum_geometric_of_lt_one hr0 hr1),
    sum_le_hasSum _ (fun i _ ↦ by positivity) (hasSum_coe_mul_geometric_of_norm_lt_one ?_)⟩
  rw [Real.norm_of_nonneg hr0]; exact hr1

/-- **Numerical Moser iteration.** If `I_j ≥ 0` and `I_{j+1}^r ≤ X Y^j I_j` with `0 < r < 1`,
`X, Y ≥ 1`, then `I_j^{r^j} ≤ X^{(1-r)⁻¹} Y^{r/(1-r)²} I_0`. -/
private theorem iter_numeric {I : ℕ → ℝ} {r X Y : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hX : 1 ≤ X)
    (hY : 1 ≤ Y) (hI : ∀ j, 0 ≤ I j) (hstep : ∀ j : ℕ, I (j + 1) ^ r ≤ X * Y ^ j * I j)
    (j : ℕ) : I j ^ (r ^ j) ≤ X ^ (1 - r)⁻¹ * Y ^ (r / (1 - r) ^ 2) * I 0 := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  -- the claim with the partial sums
  have key : ∀ j : ℕ, I j ^ (r ^ j) ≤ X ^ (∑ i ∈ Finset.range j, r ^ i) *
      Y ^ (∑ i ∈ Finset.range j, (i : ℝ) * r ^ i) * I 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hrj : 0 ≤ r ^ j := pow_nonneg hr0.le j
      calc I (j + 1) ^ (r ^ (j + 1)) = (I (j + 1) ^ r) ^ (r ^ j) := by
            rw [← Real.rpow_mul (hI _), pow_succ']
        _ ≤ (X * Y ^ j * I j) ^ (r ^ j) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (hI _) _) (hstep j) hrj
        _ = X ^ (r ^ j) * Y ^ ((j : ℝ) * r ^ j) * I j ^ (r ^ j) := by
            rw [Real.mul_rpow (by positivity) (hI j), Real.mul_rpow hX0.le (by positivity),
              ← Real.rpow_natCast Y j, ← Real.rpow_mul hY0.le]
        _ ≤ X ^ (r ^ j) * Y ^ ((j : ℝ) * r ^ j) * (X ^ (∑ i ∈ Finset.range j, r ^ i) *
              Y ^ (∑ i ∈ Finset.range j, (i : ℝ) * r ^ i) * I 0) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.rpow_add hX0,
              Real.rpow_add hY0]
            ring
  obtain ⟨h1, h2⟩ := geom_partial_le hr0.le hr1 j
  refine (key j).trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le hX h1) (Real.rpow_le_rpow_of_exponent_le hY h2)
    (by positivity) (by positivity)) (hI 0))

/-- If `m^{r^j} t ≤ T` for all `j`, with `m > 0` and `0 < r < 1`, then `t ≤ T`. -/
private theorem le_of_rpow_pow_mul_le {m r t T : ℝ} (hm : 0 < m) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ j : ℕ, m ^ (r ^ j) * t ≤ T) : t ≤ T := by
  have h1 : Tendsto (fun j : ℕ ↦ m ^ (r ^ j)) atTop (𝓝 1) := by
    have := ((Real.continuousAt_const_rpow hm.ne').tendsto).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    simpa [Function.comp_def] using this
  have h2 := h1.mul_const t
  rw [one_mul] at h2
  exact le_of_tendsto' h2 h

/-- The constant of `Div.HarnackData.moser_iter`. -/
noncomputable def iterConst (χ C κ : ℝ) : ℝ :=
  (36 * C * (1 + κ⁻¹) ^ 2) ^ (1 - χ⁻¹)⁻¹ * (4 * χ ^ 2) ^ (χ⁻¹ / (1 - χ⁻¹) ^ 2)

/-- The exponent of `ρ - ρ'` in `Div.HarnackData.moser_iter`. -/
noncomputable def iterExp (χ : ℝ) : ℝ := 2 * (1 - χ⁻¹)⁻¹

theorem iterExp_pos {χ : ℝ} (hχ : 1 < χ) : 0 < iterExp χ := by
  have : χ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hχ
  unfold iterExp
  have : 0 < (1 - χ⁻¹)⁻¹ := inv_pos.2 (by linarith)
  positivity

theorem one_le_iterConst {χ C κ : ℝ} (hχ : 1 < χ) (hC : 1 ≤ C) (hκ : 0 < κ) :
    1 ≤ iterConst χ C κ := by
  have hr : χ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hχ
  have hr0 : 0 < χ⁻¹ := inv_pos.2 (by linarith)
  have e1 : 0 ≤ (1 - χ⁻¹)⁻¹ := inv_nonneg.2 (by linarith)
  have e2 : 0 ≤ χ⁻¹ / (1 - χ⁻¹) ^ 2 := by positivity
  have b1 : 1 ≤ 36 * C * (1 + κ⁻¹) ^ 2 := by
    have : 1 ≤ (1 + κ⁻¹) ^ 2 := one_le_pow₀ (by linarith [inv_pos.2 hκ])
    nlinarith
  have b2 : 1 ≤ 4 * χ ^ 2 := by nlinarith
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow b1 e1) (Real.one_le_rpow b2 e2)

/-! ### The iteration for the solution -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace HarnackData

variable {z : E} {lam Λ ν : ℝ} (D : HarnackData E z lam Λ ν)

/-- **Moser's iteration** from a single exponent `q₀`. Assume `HasSobolevIneq E χ CS`, `χ > 1`,
`0 < |q₀| ≤ 2`, and that the exponents `q₀ χ^j` stay away from `1`: `|q₀ χ^j - 1| ≥ κ > 0`. Then
for `k > 0`, `1 ≤ ρ' < ρ ≤ 2` and `x ∈ B_ρ'`,
`ū(x)^{q₀} ≤ iterConst χ C₁ κ (ρ - ρ')^{-iterExp χ} ∫_{B_ρ} ū^{q₀}`,
`ū = w + k`, `C₁ = stepConst E lam Λ ν CS`. -/
theorem moser_iter (hlam : 0 < lam) (hν : 0 ≤ ν) {χ CS : ℝ} (hχ : 1 < χ) (hCS : 0 ≤ CS)
    (hSob : HasSobolevIneq E χ CS) {k : ℝ} (hk : 0 < k) {q₀ κ : ℝ} (hq₀ : q₀ ≠ 0)
    (hq₀2 : |q₀| ≤ 2) (hκ : 0 < κ) (hκq : ∀ j : ℕ, κ ≤ |q₀ * χ ^ j - 1|) {ρ' ρ : ℝ}
    (h1 : 1 ≤ ρ') (hρ : ρ' < ρ) (h2 : ρ ≤ 2) {x : E} (hx : x ∈ ball z ρ') :
    (D.w x + k) ^ q₀ ≤ iterConst χ (stepConst E lam Λ ν CS) κ * (ρ - ρ') ^ (-iterExp χ) *
      ∫ y in ball z ρ, (D.w y + k) ^ q₀ := by
  set C₁ := stepConst E lam Λ ν CS with hC₁
  have hC₁ : 1 ≤ C₁ := one_le_stepConst hlam hν hCS
  have hχ0 : 0 < χ := by linarith
  set r := χ⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hχ0
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hχ
  set δ := ρ - ρ' with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  -- radii, exponents and integrals
  set ρs : ℕ → ℝ := fun j ↦ ρ' + δ / 2 ^ j with hρs
  set qs : ℕ → ℝ := fun j ↦ q₀ * χ ^ j with hqs
  set I : ℕ → ℝ := fun j ↦ ∫ y in ball z (ρs j), (D.w y + k) ^ qs j with hIdef
  have hρs_le : ∀ j, ρs j ≤ 2 := fun j ↦ by
    have : δ / 2 ^ j ≤ δ := div_le_self hδ0.le (one_le_pow₀ (by norm_num))
    simp only [hρs]; linarith
  have hρs_gt : ∀ j, ρ' < ρs j := fun j ↦ by
    have : 0 < δ / 2 ^ j := by positivity
    simp only [hρs]; linarith
  have hρsU : ∀ j, ball z (ρs j) ⊆ ball z 4 := fun j ↦ ball_subset_ball (by linarith [hρs_le j])
  have hI0 : ∀ j, 0 ≤ I j := fun j ↦ setIntegral_nonneg measurableSet_ball fun y hy ↦
    Real.rpow_nonneg (D.add_pos hk (hρsU j hy)).le _
  set X := 36 * C₁ * (1 + κ⁻¹) ^ 2 * (δ ^ 2)⁻¹ with hX
  set Y := 4 * χ ^ 2 with hY
  have hX1 : 1 ≤ X := by
    have a1 : 1 ≤ (1 + κ⁻¹) ^ 2 := one_le_pow₀ (by linarith [inv_pos.2 hκ])
    have a2 : 1 ≤ (δ ^ 2)⁻¹ := one_le_inv₀ (by positivity) |>.2 (pow_le_one₀ hδ0.le hδ1)
    have a3 : 1 ≤ 36 * C₁ := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ 36 * C₁ * (1 + κ⁻¹) ^ 2 * (δ ^ 2)⁻¹ := by gcongr
  have hY1 : 1 ≤ Y := by nlinarith
  -- one step
  have hstep : ∀ j : ℕ, I (j + 1) ^ r ≤ X * Y ^ j * I j := by
    intro j
    have hq : qs j ≠ 0 := mul_ne_zero hq₀ (pow_ne_zero _ hχ0.ne')
    have hq1 : qs j ≠ 1 := fun h ↦ by
      have := hκq j; rw [show q₀ * χ ^ j - 1 = 0 by simp only [hqs] at h; linarith] at this
      simp at this; linarith
    have hlt : ρs (j + 1) < ρs j := by
      simp only [hρs, pow_succ]
      have : δ / (2 ^ j * 2) < δ / 2 ^ j := div_lt_div_of_pos_left hδ0 (by positivity)
        (by linarith [pow_pos (two_pos (α := ℝ)) j])
      linarith
    have hRH := D.reverse_holder hlam hν hχ0 hCS hSob hk hq hq1
      (by linarith [hρs_gt (j + 1)]) hlt (by linarith [hρs_le j])
    have e1 : qs j * χ = qs (j + 1) := by simp only [hqs, pow_succ]; ring
    rw [e1, one_div] at hRH
    refine hRH.trans (mul_le_mul_of_nonneg_right ?_ (hI0 j))
    -- the coefficient
    have hχj : 1 ≤ χ ^ j := one_le_pow₀ hχ.le
    have c1 : 1 + |qs j| ≤ 3 * χ ^ j := by
      simp only [hqs, abs_mul, abs_of_pos (pow_pos hχ0 j)]
      nlinarith
    have c2 : 1 + |qs j - 1|⁻¹ ≤ 1 + κ⁻¹ := by
      have := inv_anti₀ hκ (hκq j); simp only [hqs]; linarith
    have c3 : ρs j - ρs (j + 1) = δ / 2 ^ (j + 1) := by
      simp only [hρs]; rw [pow_succ]; field_simp; ring
    rw [c3]
    calc C₁ * (1 + |qs j|) ^ 2 * (1 + |qs j - 1|⁻¹) ^ 2 * ((δ / 2 ^ (j + 1)) ^ 2)⁻¹
        ≤ C₁ * (3 * χ ^ j) ^ 2 * (1 + κ⁻¹) ^ 2 * ((δ / 2 ^ (j + 1)) ^ 2)⁻¹ := by
          gcongr
      _ = X * Y ^ j := by
          rw [hX, hY, mul_pow (4 : ℝ), show (4 : ℝ) ^ j = 2 ^ (j * 2) by rw [pow_mul']; norm_num]
          field_simp
          ring
  have hiter := iter_numeric hr0 hr1 hX1 hY1 hI0 hstep
  -- the constant
  set A := iterConst χ C₁ κ * δ ^ (-iterExp χ) with hA
  have hρs0 : ρs 0 = ρ := by simp only [hρs, hδ]; simp
  have hqs0 : qs 0 = q₀ := by simp [hqs]
  have hXY : X ^ (1 - r)⁻¹ * Y ^ (r / (1 - r) ^ 2) = A := by
    have hσ : 0 ≤ (1 - r)⁻¹ := inv_nonneg.2 (by linarith)
    rw [hA, iterConst, iterExp, hX, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast δ 2, ← Real.rpow_neg hδ0.le, ← Real.rpow_mul hδ0.le]
    rw [show -((2 : ℕ) : ℝ) * (1 - r)⁻¹ = -(2 * (1 - r)⁻¹) by push_cast; ring]
    ring
  rw [hXY] at hiter
  have hI0eq : I 0 = ∫ y in ball z ρ, (D.w y + k) ^ q₀ := by rw [← hρs0, ← hqs0]
  have hmain : ∀ j, I j ^ (r ^ j) ≤ A * ∫ y in ball z ρ, (D.w y + k) ^ q₀ := fun j ↦ by
    rw [← hI0eq]; exact hiter j
  -- the lower bound at `x`
  have hx4 : x ∈ ball z 4 := ball_subset_ball (by linarith) hx
  have hcont : ContinuousAt (fun y ↦ (D.w y + k) ^ q₀) x :=
    (D.continuousOn_rpow hk q₀).continuousAt (isOpen_ball.mem_nhds hx4)
  have hT0 : 0 ≤ A * ∫ y in ball z ρ, (D.w y + k) ^ q₀ :=
    (Real.rpow_nonneg (hI0 0) _).trans (hmain 0)
  refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
  rcases le_or_gt t 0 with ht0 | ht0
  · linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.eventually (lt_mem_nhds ht))
  have hxz : dist x z < ρ' := hx
  set ε' := min ε (ρ' - dist x z) with hε'def
  have hε' : 0 < ε' := lt_min hε (by linarith)
  have hsub : ball x ε' ⊆ ball z ρ' :=
    ball_subset_ball' (by linarith [min_le_right ε (ρ' - dist x z)])
  set m := volume.real (ball x ε') with hmdef
  have hm : 0 < m :=
    ENNReal.toReal_pos (measure_ball_pos volume x hε').ne' measure_ball_lt_top.ne
  refine le_of_rpow_pow_mul_le hm hr0.le hr1 fun j ↦ le_trans ?_ (hmain j)
  have hχj : 0 ≤ χ ^ j := pow_nonneg hχ0.le j
  have hlow : m * t ^ (χ ^ j) ≤ I j := by
    have hsubj : ball x ε' ⊆ ball z (ρs j) := hsub.trans (ball_subset_ball (hρs_gt j).le)
    calc m * t ^ (χ ^ j) = t ^ (χ ^ j) * volume.real (ball x ε') := mul_comm _ _
      _ ≤ ∫ y in ball x ε', (D.w y + k) ^ qs j := by
          refine setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne
            (fun y hy ↦ ?_) (D.integrableOn_rpow hk _ ((hsubj.trans (hρsU j))))
          have hu := D.add_pos hk (hρsU j (hsubj hy))
          rw [hqs, Real.rpow_mul hu.le]
          exact Real.rpow_le_rpow ht0.le
            (hball y (ball_subset_ball (min_le_left _ _) hy)).le hχj
      _ ≤ I j := setIntegral_mono_set (D.integrableOn_rpow hk _ (hρsU j))
          (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦
            Real.rpow_nonneg (D.add_pos hk (hρsU j hy)).le _) (Eventually.of_forall hsubj)
  have hprod : χ ^ j * r ^ j = 1 := by rw [← mul_pow, hr, mul_inv_cancel₀ hχ0.ne', one_pow]
  calc m ^ (r ^ j) * t = (m * t ^ (χ ^ j)) ^ (r ^ j) := by
        rw [Real.mul_rpow hm.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le, hprod,
          Real.rpow_one]
    _ ≤ I j ^ (r ^ j) := Real.rpow_le_rpow (by positivity) hlow (pow_nonneg hr0.le j)

end HarnackData

/-- The volume of a ball does not depend on its centre. -/
private theorem measureReal_ball_eq (z : E) (r : ℝ) :
    volume.real (ball z r) = volume.real (ball (0 : E) r) := by
  simp only [Measure.real, Measure.addHaar_ball_center volume z r]

private theorem measureReal_ball_pos {r : ℝ} (hr : 0 < r) : 0 < volume.real (ball (0 : E) r) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne

/-- **Moser's iteration for negative powers.** Assume the Sobolev inequality
`HasSobolevIneq E χ CS` with `χ > 1`. There are `A > 0`, `γ > 0` (depending only on `E`, `lam`,
`Λ`, `ν`, `χ`, `CS`) such that for all unit-scale data `D`, `k > 0`, `1 ≤ ρ' < ρ ≤ 2`,
`0 < p ≤ 1` and `x ∈ B_ρ'`, with `ū = w + k`,
`ū(x)^{-p} ≤ A (ρ - ρ')^{-γ} |B_2|⁻¹ ∫_{B_ρ} ū^{-p}`. -/
theorem moser_neg {lam Λ ν χ CS : ℝ} (hlam : 0 < lam) (hν : 0 ≤ ν) (hχ : 1 < χ)
    (hCS : 0 ≤ CS) (hSob : HasSobolevIneq E χ CS) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧
      ∀ (z : E) (D : HarnackData E z lam Λ ν) (k : ℝ), 0 < k →
        ∀ ρ' ρ : ℝ, 1 ≤ ρ' → ρ' < ρ → ρ ≤ 2 → ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ x ∈ ball z ρ',
          (D.w x + k) ^ (-p) ≤ A * (ρ - ρ') ^ (-γ) *
            ((volume.real (ball z 2))⁻¹ * ∫ y in ball z ρ, (D.w y + k) ^ (-p)) := by
  set A₀ := iterConst χ (stepConst E lam Λ ν CS) 1 with hA₀
  have hA₀1 : 1 ≤ A₀ := one_le_iterConst hχ (one_le_stepConst hlam hν hCS) one_pos
  set V := volume.real (ball (0 : E) 2) with hV
  have hV0 : 0 < V := measureReal_ball_pos two_pos
  refine ⟨A₀ * V, iterExp χ, by positivity, iterExp_pos hχ, ?_⟩
  intro z D k hk ρ' ρ h1 hρ h2 p hp hp1 x hx
  have hχ0 : 0 < χ := by linarith
  have h := D.moser_iter hlam hν hχ hCS hSob hk (q₀ := -p) (κ := 1) (by linarith)
    (by rw [abs_neg, abs_of_pos hp]; linarith) one_pos (fun j ↦ by
      rw [show -p * χ ^ j - 1 = -(p * χ ^ j + 1) by ring, abs_neg,
        abs_of_pos (by positivity)]
      linarith [mul_pos hp (pow_pos hχ0 j)]) h1 hρ h2 hx
  rw [measureReal_ball_eq z 2, ← hV]
  calc _ ≤ _ := h
    _ = A₀ * V * (ρ - ρ') ^ (-iterExp χ) * (V⁻¹ * ∫ y in ball z ρ, (D.w y + k) ^ (-p)) := by
      rw [hA₀]; field_simp

/-- The exponents `c χ^j / χ^M` (`c = χ^{-1/2}`) stay at distance `≥ 1 - c` from `1`. -/
private theorem one_sub_le_abs {χ : ℝ} (hχ : 1 < χ) (M j : ℕ) :
    1 - (Real.sqrt χ)⁻¹ ≤ |(Real.sqrt χ)⁻¹ / χ ^ M * χ ^ j - 1| := by
  have hχ0 : 0 < χ := by linarith
  set s := Real.sqrt χ with hs
  have hs1 : 1 < s := by rw [hs, Real.lt_sqrt zero_le_one]; simpa using hχ
  have hs0 : 0 < s := by linarith
  have hss : s * s = χ := Real.mul_self_sqrt hχ0.le
  rcases le_or_gt j M with hj | hj
  · have h1 : χ ^ j ≤ χ ^ M := pow_le_pow_right₀ hχ.le hj
    have h2 : s⁻¹ / χ ^ M * χ ^ j ≤ s⁻¹ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hχ0 M)]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hs0.le)
    rw [abs_sub_comm]
    exact (sub_le_sub_left h2 1).trans (le_abs_self _)
  · have h1 : χ ^ M * χ ≤ χ ^ j := by rw [← pow_succ]; exact pow_le_pow_right₀ hχ.le hj
    have h2 : s ≤ s⁻¹ / χ ^ M * χ ^ j := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hχ0 M)]
      calc s * χ ^ M = s⁻¹ * (χ ^ M * χ) := by rw [← hss]; field_simp
        _ ≤ s⁻¹ * χ ^ j := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hs0.le)
    have h3 : 1 - s⁻¹ ≤ s - 1 := by
      have e : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0.ne'
      have h4 : 0 ≤ (s - 1) ^ 2 * s⁻¹ := by positivity
      have e2 : (s - 1) ^ 2 * s⁻¹ = s - 2 + s⁻¹ := by field_simp; ring
      linarith
    exact h3.trans ((sub_le_sub_right h2 1).trans (le_abs_self _))

/-- **Moser's iteration for small positive powers.** Assume the Sobolev inequality
`HasSobolevIneq E χ CS` with `1 < χ ≤ 2`. There are `A > 0`, `γ > 0` (depending only on `E`,
`lam`, `Λ`, `ν`, `χ`, `CS`) such that for all unit-scale data `D`, `k > 0`, `1 ≤ ρ' < ρ ≤ 2`,
`0 < p ≤ 1/2` and `x ∈ B_ρ'`, with `ū = w + k`,
`ū(x)^p ≤ A (ρ - ρ')^{-γ} |B_2|⁻¹ ∫_{B_ρ} ū^p`. -/
theorem moser_pos {lam Λ ν χ CS : ℝ} (hlam : 0 < lam) (hν : 0 ≤ ν) (hχ : 1 < χ) (hχ2 : χ ≤ 2)
    (hCS : 0 ≤ CS) (hSob : HasSobolevIneq E χ CS) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧
      ∀ (z : E) (D : HarnackData E z lam Λ ν) (k : ℝ), 0 < k →
        ∀ ρ' ρ : ℝ, 1 ≤ ρ' → ρ' < ρ → ρ ≤ 2 → ∀ p : ℝ, 0 < p → p ≤ 1 / 2 → ∀ x ∈ ball z ρ',
          (D.w x + k) ^ p ≤ A * (ρ - ρ') ^ (-γ) *
            ((volume.real (ball z 2))⁻¹ * ∫ y in ball z ρ, (D.w y + k) ^ p) := by
  have hχ0 : 0 < χ := by linarith
  set c := (Real.sqrt χ)⁻¹ with hc
  have hs1 : 1 < Real.sqrt χ := by rw [Real.lt_sqrt zero_le_one]; simpa using hχ
  have hc1 : c < 1 := inv_lt_one_of_one_lt₀ hs1
  have hc0 : 0 < c := inv_pos.2 (by linarith)
  have hc2 : 1 / 2 ≤ c := by
    have : Real.sqrt χ ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    rw [hc, one_div]; exact inv_anti₀ (by linarith) this
  set κ := 1 - c with hκ
  have hκ0 : 0 < κ := by linarith
  set A₀ := iterConst χ (stepConst E lam Λ ν CS) κ with hA₀
  have hA₀1 : 1 ≤ A₀ := one_le_iterConst hχ (one_le_stepConst hlam hν hCS) hκ0
  set V := volume.real (ball (0 : E) 2) with hV
  set V₁ := volume.real (ball (0 : E) 1) with hV₁
  have hV0 : 0 < V := measureReal_ball_pos two_pos
  have hV₁0 : 0 < V₁ := measureReal_ball_pos one_pos
  set A₁ := max 1 (A₀ * V) with hA₁
  have hA₁1 : 1 ≤ A₁ := le_max_left _ _
  set γ₀ := iterExp χ with hγ₀
  have hγ₀ : 0 < γ₀ := iterExp_pos hχ
  refine ⟨A₁ ^ χ * (V / V₁), γ₀ * χ, by positivity, by positivity, ?_⟩
  intro z D k hk ρ' ρ h1 hρ h2 p hp hp2 x hx
  -- the modified exponent `p'`
  obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near (x := c / p) (by rw [le_div_iff₀ hp]; linarith) hχ
  set p' := c / χ ^ (N + 1) with hp'
  have hp'0 : 0 < p' := by positivity
  have hp'p : p' < p := by
    rw [hp', div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hp] at hN2; linarith
  have hpp' : p ≤ χ * p' := by
    rw [hp', pow_succ, ← div_div, mul_div_cancel₀ _ hχ0.ne', le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hp] at hN1; linarith
  set R := p / p' with hR
  have hR1 : 1 ≤ R := by rw [hR, le_div_iff₀ hp'0]; linarith
  have hRχ : R ≤ χ := by rw [hR, div_le_iff₀ hp'0]; exact hpp'
  have hp'R : p' * R = p := by rw [hR]; field_simp
  -- the iteration at `p'`
  have h := D.moser_iter hlam hν hχ hCS hSob hk (q₀ := p') (κ := κ) hp'0.ne'
    (by rw [abs_of_pos hp'0]; linarith) hκ0 (fun j ↦ one_sub_le_abs hχ (N + 1) j) h1 hρ h2 hx
  set δ := ρ - ρ' with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  have hρ4 : ball z ρ ⊆ ball z 4 := ball_subset_ball (by linarith)
  set Vρ := volume.real (ball z ρ) with hVρ
  have hVρ0 : 0 < Vρ := ENNReal.toReal_pos (measure_ball_pos volume z (by linarith)).ne'
    measure_ball_lt_top.ne
  have hVρV : Vρ ≤ V := by
    rw [hVρ, hV, ← measureReal_ball_eq z 2]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball h2))
  have hV₁Vρ : V₁ ≤ Vρ := by
    rw [hVρ, hV₁, ← measureReal_ball_eq z 1]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne
      (measure_mono (ball_subset_ball (by linarith)))
  set I' := ∫ y in ball z ρ, (D.w y + k) ^ p' with hI'
  set J := ∫ y in ball z ρ, (D.w y + k) ^ p with hJ
  have hI'0 : 0 ≤ I' := setIntegral_nonneg measurableSet_ball fun y hy ↦
    Real.rpow_nonneg (D.add_pos hk (hρ4 hy)).le _
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_ball fun y hy ↦
    Real.rpow_nonneg (D.add_pos hk (hρ4 hy)).le _
  -- Jensen: `(Vρ⁻¹ I')^R ≤ Vρ⁻¹ J`
  have hJen : (Vρ⁻¹ * I') ^ R ≤ Vρ⁻¹ * J := by
    have hj := ConvexOn.map_set_average_le (μ := volume) (t := ball z ρ)
      (f := fun y ↦ (D.w y + k) ^ p') (convexOn_rpow hR1)
      (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
      (measure_ball_pos volume z (by linarith)).ne' measure_ball_lt_top.ne
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦
        Real.rpow_nonneg (D.add_pos hk (hρ4 hy)).le _)
      (D.integrableOn_rpow hk p' hρ4)
      ((D.integrableOn_rpow hk p hρ4).congr_fun (fun y hy ↦ by
        simp only [Function.comp_apply]
        rw [← Real.rpow_mul (D.add_pos hk (hρ4 hy)).le, hp'R]) measurableSet_ball)
    simp only [setAverage_eq, smul_eq_mul] at hj
    refine hj.trans_eq ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    rw [← Real.rpow_mul (D.add_pos hk (hρ4 hy)).le, hp'R]
  -- assembly
  set Z := A₁ * δ ^ (-γ₀) with hZ
  have hδγ : 1 ≤ δ ^ (-γ₀) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by linarith)
  have hZ1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hA₁1 hδγ
  have hux := D.add_pos hk (ball_subset_ball (by linarith) hx)
  have hbase : (D.w x + k) ^ p' ≤ Z * (Vρ⁻¹ * I') := by
    refine h.trans ?_
    have : A₀ * Vρ ≤ A₁ := (mul_le_mul_of_nonneg_left hVρV (by linarith)).trans (le_max_right _ _)
    calc A₀ * δ ^ (-γ₀) * I' = A₀ * Vρ * δ ^ (-γ₀) * (Vρ⁻¹ * I') := by
          field_simp
      _ ≤ A₁ * δ ^ (-γ₀) * (Vρ⁻¹ * I') := by gcongr
  have hV' : Vρ⁻¹ ≤ V / V₁ * V⁻¹ := by
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hV0.ne', one_div]
    exact inv_anti₀ hV₁0 hV₁Vρ
  rw [measureReal_ball_eq z 2, ← hV]
  calc (D.w x + k) ^ p = ((D.w x + k) ^ p') ^ R := by
        rw [← Real.rpow_mul hux.le, hp'R]
    _ ≤ (Z * (Vρ⁻¹ * I')) ^ R := Real.rpow_le_rpow (by positivity) hbase (by linarith)
    _ = Z ^ R * (Vρ⁻¹ * I') ^ R := Real.mul_rpow (by linarith) (by positivity)
    _ ≤ Z ^ χ * (Vρ⁻¹ * J) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hZ1 hRχ) hJen (by positivity)
          (by positivity)
    _ ≤ Z ^ χ * (V / V₁ * V⁻¹ * J) := by gcongr
    _ = A₁ ^ χ * (V / V₁) * δ ^ (-(γ₀ * χ)) * (V⁻¹ * J) := by
        rw [hZ, Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hδ0.le, neg_mul]
        ring

end Div

end BasicElliptic
