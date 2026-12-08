/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Div.Boundary.HalfBall
public import BasicElliptic.Defs.Holder
import BasicElliptic.Holder.Algebra

/-!
# Half-ball geometry for the flat-boundary estimates

Helpers shared by the flat-boundary `C^{1,α}` theorems (`Div/Boundary/Main.lean` and its
Dirichlet analogue):

* `Div.exists_flat_centre`: for `⟪x, ν⟫ > -r/2`, a centre `z` with `⟪z, ν⟫ ≥ 0` and radii
  `0 < δ ≤ ρ`, `ρ + δ ≤ R` with `halfBall ν x (r/2) ⊆ halfBall ν z ρ` and `B_R(z) ⊆ B_r(x)`;
* `Div.halfBall_cap_subset`: for `-r/2 < h = ⟪x, ν⟫ < 0` and the foot point `x' = x - h ν`,
  `halfBall ν x (r/2) ⊆ halfBall ν x' (3 (r + h)/4)` and `B_{r+h}(x') ⊆ B_r(x)`;
* `Div.abs_sub_le_regionOsc_halfBall`: `|w p - w q| ≤ osc_{halfBall ν x r} w` for `w` continuous
  on the closed half ball;
* `Div.holderSeminormOn_eq_of_eqOn`: Hölder seminorms only depend on the values on the set.

## Proof

For `h < 0` and `y` in the cap, `‖y - x'‖² = ‖y - x‖² + 2h ⟪y - x, ν⟫ + h²` with
`⟪y - x, ν⟫ ≥ -h`, so `‖y - x'‖² ≤ r²/4 - h²`; the radii follow by elementary algebra.
-/

open MeasureTheory Metric Set Filter RealInnerProductSpace InnerProductSpace
open scoped NNReal

public section

namespace BasicElliptic.Div

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Choice of centre** (see the module docstring). -/
theorem exists_flat_centre {ν x : E} {r : ℝ} (hν : ‖ν‖ = 1) (hr : 0 < r)
    (hx : -(r / 2) < ⟪x, ν⟫) :
    ∃ z : E, ∃ ρ R δ : ℝ, 0 ≤ ⟪z, ν⟫ ∧ 0 < δ ∧ δ ≤ ρ ∧ ρ + δ ≤ R ∧
      halfBall ν x (r / 2) ⊆ halfBall ν z ρ ∧ closedBall z R ⊆ closedBall x r ∧
      ball z R ⊆ ball x r := by
  rcases le_or_gt 0 ⟪x, ν⟫ with h0 | h0
  · exact ⟨x, r / 2, r, r / 2, h0, by positivity, le_rfl, by linarith, subset_rfl, subset_rfl,
      subset_rfl⟩
  set h := ⟪x, ν⟫ with hh
  set z := x - h • ν with hz
  have hzν : ⟪z, ν⟫ = 0 := by
    rw [hz, inner_sub_left, real_inner_smul_left, real_inner_self_of_norm_eq_one hν]; ring
  have hdz : dist z x = -h := by
    rw [hz, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hν, mul_one,
      Real.norm_eq_abs, abs_of_neg h0]
  set ρ := √(r ^ 2 / 4 - h ^ 2) with hρ
  have hρ2 : 0 < r ^ 2 / 4 - h ^ 2 := by nlinarith
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hρ2
  have hρsq : ρ ^ 2 = r ^ 2 / 4 - h ^ 2 := Real.sq_sqrt hρ2.le
  set R := r + h with hR
  have hR0 : 0 < R := by linarith
  have hRρ : ρ < R := by
    have : ρ ^ 2 < R ^ 2 := by rw [hρsq, hR]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hR0.le this
  refine ⟨z, ρ, R, min ρ (R - ρ), hzν.ge, lt_min hρ0 (by linarith), min_le_left _ _,
    by linarith [min_le_right ρ (R - ρ)], ?_, ?_, ?_⟩
  · rintro y ⟨hy, hyH⟩
    refine ⟨?_, hyH⟩
    rw [mem_closedBall, dist_eq_norm]
    have hyx : ‖y - x‖ ≤ r / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.1 hy
    have e : y - z = (y - x) + h • ν := by rw [hz]; abel
    have hsq : ‖y - z‖ ^ 2 ≤ ρ ^ 2 := by
      rw [e, norm_add_sq_real, real_inner_smul_right, norm_smul, hν, Real.norm_eq_abs, mul_one,
        sq_abs, hρsq, inner_sub_left]
      have hy0 : 0 ≤ ⟪y, ν⟫ := mem_halfSpace.1 hyH
      have : ‖y - x‖ ^ 2 ≤ r ^ 2 / 4 := by nlinarith [norm_nonneg (y - x)]
      nlinarith
    exact pow_le_pow_iff_left₀ (norm_nonneg _) hρ0.le two_ne_zero |>.1 hsq
  · intro y hy
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle y z x]
  · intro y hy
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y z x]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a centre below the plane (`-r/2 < h < 0`), the cap `halfBall ν x (r/2)` lies in
`halfBall ν x' (3 (r + h) / 4)`, `x' = x - h ν`, and `halfBall ν x' (r + h) ⊆ halfBall ν x r`. -/
theorem halfBall_cap_subset {ν x : E} {r : ℝ} (hν : ‖ν‖ = 1) (hx : -(r / 2) < ⟪x, ν⟫)
    (h0 : ⟪x, ν⟫ < 0) :
    0 ≤ ⟪x - ⟪x, ν⟫ • ν, ν⟫ ∧
      halfBall ν x (r / 2) ⊆ halfBall ν (x - ⟪x, ν⟫ • ν) (3 * (r + ⟪x, ν⟫) / 4) ∧
      closedBall (x - ⟪x, ν⟫ • ν) (r + ⟪x, ν⟫) ⊆ closedBall x r ∧
      ball (x - ⟪x, ν⟫ • ν) (r + ⟪x, ν⟫) ⊆ ball x r := by
  set h := ⟪x, ν⟫ with hh
  set z := x - h • ν with hz
  have hzν : ⟪z, ν⟫ = 0 := by
    rw [hz, inner_sub_left, real_inner_smul_left, real_inner_self_of_norm_eq_one hν]; ring
  have hdz : dist z x = -h := by
    rw [hz, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hν, mul_one,
      Real.norm_eq_abs, abs_of_neg h0]
  refine ⟨hzν.ge, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hyH⟩
    refine ⟨?_, hyH⟩
    rw [mem_closedBall, dist_eq_norm]
    have hyx : ‖y - x‖ ≤ r / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.1 hy
    have e : y - z = (y - x) + h • ν := by rw [hz]; abel
    have hpos : 0 ≤ 3 * (r + h) / 4 := by linarith
    have hsq : ‖y - z‖ ^ 2 ≤ (3 * (r + h) / 4) ^ 2 := by
      rw [e, norm_add_sq_real, real_inner_smul_right, norm_smul, hν, Real.norm_eq_abs, mul_one,
        sq_abs, inner_sub_left]
      have hy0 : 0 ≤ ⟪y, ν⟫ := mem_halfSpace.1 hyH
      have : ‖y - x‖ ^ 2 ≤ r ^ 2 / 4 := by nlinarith [norm_nonneg (y - x)]
      nlinarith [sq_nonneg (25 * h + 9 * r)]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero |>.1 hsq
  · intro y hy
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle y z x]
  · intro y hy
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y z x]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Oscillation bound from `regionOsc` for a function continuous on a closed half ball. -/
theorem abs_sub_le_regionOsc_halfBall {ν x : E} {r : ℝ} {w : E → ℝ}
    (hw : ContinuousOn w (halfBall ν x r)) {p q : E} (hp : p ∈ halfBall ν x r)
    (hq : q ∈ halfBall ν x r) : |w p - w q| ≤ regionOsc w (halfBall ν x r) := by
  have hc := (isCompact_halfBall ν x r).image_of_continuousOn hw
  have h1 : ∀ y ∈ halfBall ν x r, w y ≤ sSup (w '' halfBall ν x r) := fun y hy ↦
    le_csSup hc.bddAbove (mem_image_of_mem w hy)
  have h2 : ∀ y ∈ halfBall ν x r, sInf (w '' halfBall ν x r) ≤ w y := fun y hy ↦
    csInf_le hc.bddBelow (mem_image_of_mem w hy)
  rw [regionOsc_def, abs_le]
  constructor <;> linarith [h1 p hp, h1 q hq, h2 p hp, h2 q hq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Hölder seminorms only depend on the values on the set. -/
theorem holderSeminormOn_eq_of_eqOn {α : ℝ≥0} {F F' : E → E →L[ℝ] ℝ} {S : Set E}
    (h : EqOn F F' S) : holderSeminormOn α F S = holderSeminormOn α F' S := by
  have hiff : ∀ C : ℝ≥0, HolderOnWith C α F S ↔ HolderOnWith C α F' S := fun C ↦ by
    simp only [holderOnWith_iff_dist_le]
    constructor
    · intro hF p hp q hq; rw [← h hp, ← h hq]; exact hF p hp q hq
    · intro hF p hp q hq; rw [h hp, h hq]; exact hF p hp q hq
  simp only [holderSeminormOn, eHolderSeminormOn, hiff]

end BasicElliptic.Div
