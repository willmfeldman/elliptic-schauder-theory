/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Div.Harnack.Energy
public import BasicElliptic.Div.Harnack.LipschitzTest
public import BasicElliptic.Div.Harnack.Sobolev
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The reverse Hölder step of Moser's iteration

Unit-scale setting of Moser's Harnack inequality: `BasicElliptic.Div.HarnackData E z lam Λ ν`
bundles a nonnegative Lipschitz weak solution `w` (with a.e. gradient `F`) of
`-div (a ∇w + w b) = ⟪c, ∇w⟫` on `B_4 = ball z 4`, with `lam ‖ξ‖² ≤ ⟪a ξ, ξ⟫`, `‖a‖ ≤ Λ`,
`‖b‖, ‖c‖ ≤ ν`, and `F` bounded. For `k > 0` write `ū = w + k`.

* `BasicElliptic.cutoff z r s`: the Lipschitz cutoff
  `y ↦ min 1 (max 0 ((s - ‖y - z‖) / (s - r)))`, equal to `1` on `ball z r`, supported in
  `closedBall z s`, `(s - r)⁻¹`-Lipschitz, with `‖∇ cutoff‖ ≤ (s - r)⁻¹`.
* `BasicElliptic.Div.HarnackData.energy_cutoff`: the energy inequality `Div.energy_pow_v` for the
  test `η² ū^β`, `η` Lipschitz with compact support in `B_4`, derived from the weak equation
  through the Lipschitz-test extension `Div.IsWeakEqOn.integral_eq_of_lipschitzWith`.
* `BasicElliptic.Div.HarnackData.reverse_holder`: the reverse Hölder step. If the Sobolev
  inequality `HasSobolevIneq E χ CS` holds, then for `q ≠ 0, 1` and `0 ≤ ρ' < ρ ≤ 3`
  `(∫_{B_ρ'} ū^{qχ})^{1/χ} ≤ C₁ (1 + |q|)² (1 + |q - 1|⁻¹)² (ρ - ρ')⁻² ∫_{B_ρ} ū^q`,
  with `C₁ = stepConst E lam Λ ν CS` (it depends on `E` only through `finrank ℝ E` and the
  volume of a ball of radius `4`).

## Proof of the step

Let `η` be the cutoff between `ρ'` and `(ρ' + ρ) / 2`, `v = ū^{q/2}`, `β = q - 1`. The energy
inequality gives `∫ η² ‖∇v‖² ≤ C₀ (q/2)² (1 + |β|⁻¹)² ∫ (‖∇η‖² + η²) v²`. The Sobolev inequality
for `g = η v` (Lipschitz with compact support in `B_4`, `∇g = v ∇η + η ∇v` a.e.) and
`g = v` on `B_ρ'` give the claim, since `‖∇η‖² + η² ≤ 13 (ρ - ρ')⁻²` on `B_ρ` and vanishes
outside.
-/

public section

open MeasureTheory Metric Set Filter RealInnerProductSpace
open scoped Gradient Topology NNReal

namespace BasicElliptic

variable {E : Type*} [NormedAddCommGroup E]

/-! ### Lipschitz cutoffs -/

section Cutoff

/-- The Lipschitz cutoff `y ↦ min 1 (max 0 ((s - ‖y - z‖) / (s - r)))`: equal to `1` on
`ball z r` and to `0` outside `ball z s`. -/
noncomputable def cutoff (z : E) (r s : ℝ) (y : E) : ℝ :=
  min 1 (max 0 ((s - ‖y - z‖) / (s - r)))

variable {z : E} {r s : ℝ}

theorem cutoff_nonneg (y : E) : 0 ≤ cutoff z r s y :=
  le_min zero_le_one (le_max_left _ _)

theorem cutoff_le_one (y : E) : cutoff z r s y ≤ 1 :=
  min_le_left _ _

theorem abs_cutoff_le_one (y : E) : |cutoff z r s y| ≤ 1 := by
  rw [abs_of_nonneg (cutoff_nonneg y)]; exact cutoff_le_one y

theorem cutoff_eq_one (hrs : r < s) {y : E} (hy : y ∈ ball z r) : cutoff z r s y = 1 := by
  rw [mem_ball, dist_eq_norm] at hy
  have h : 1 ≤ (s - ‖y - z‖) / (s - r) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  exact min_eq_left (h.trans (le_max_right _ _))

theorem cutoff_eq_zero (hrs : r < s) {y : E} (hy : y ∉ ball z s) : cutoff z r s y = 0 := by
  rw [mem_ball, dist_eq_norm, not_lt] at hy
  have h : (s - ‖y - z‖) / (s - r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold cutoff
  rw [max_eq_left h, min_eq_right zero_le_one]

/-- The cutoff is `(s - r)⁻¹`-Lipschitz. -/
theorem lipschitzWith_cutoff (hrs : r < s) :
    LipschitzWith (Real.toNNReal (s - r)⁻¹) (cutoff z r s) := by
  have hsr : 0 < s - r := by linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hsr.le), Real.dist_eq]
  have h1 : |max 0 ((s - ‖x - z‖) / (s - r)) - max 0 ((s - ‖y - z‖) / (s - r))| ≤
      |(s - ‖x - z‖) / (s - r) - (s - ‖y - z‖) / (s - r)| := by
    rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
  have h2 : |(s - ‖x - z‖) / (s - r) - (s - ‖y - z‖) / (s - r)| ≤ (s - r)⁻¹ * dist x y := by
    rw [← sub_div, abs_div, abs_of_pos hsr, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hsr.le)
    rw [show s - ‖x - z‖ - (s - ‖y - z‖) = ‖y - z‖ - ‖x - z‖ by ring, dist_eq_norm]
    calc |‖y - z‖ - ‖x - z‖| ≤ ‖(y - z) - (x - z)‖ := abs_norm_sub_norm_le _ _
      _ = ‖x - y‖ := by rw [sub_sub_sub_cancel_right, norm_sub_rev]
  have h0 : |min 1 (max 0 ((s - ‖x - z‖) / (s - r))) - min 1 (max 0 ((s - ‖y - z‖) / (s - r)))| ≤
      |max 0 ((s - ‖x - z‖) / (s - r)) - max 0 ((s - ‖y - z‖) / (s - r))| := by
    have := abs_min_sub_min_le_max (1 : ℝ) (max 0 ((s - ‖x - z‖) / (s - r))) 1
      (max 0 ((s - ‖y - z‖) / (s - r)))
    simpa using this
  exact h0.trans (h1.trans h2)

theorem tsupport_cutoff_subset (hrs : r < s) : tsupport (cutoff z r s) ⊆ closedBall z s := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
  by_contra h
  exact hy (cutoff_eq_zero hrs fun h' ↦ h (ball_subset_closedBall h'))

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hasCompactSupport_cutoff (hrs : r < s) : HasCompactSupport (cutoff z r s) :=
  (isCompact_closedBall z s).of_isClosed_subset (isClosed_tsupport _) (tsupport_cutoff_subset hrs)

/-- The gradient of any real function vanishes outside its topological support. -/
theorem gradient_eq_zero_of_notMem_tsupport {f : E → ℝ} {y : E} (h : y ∉ tsupport f) :
    ∇ f y = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport ℝ h, map_zero]

theorem norm_gradient_cutoff_le (hrs : r < s) (y : E) : ‖∇ (cutoff z r s) y‖ ≤ (s - r)⁻¹ := by
  have := norm_gradient_le_of_lipschitzWith (lipschitzWith_cutoff (z := z) hrs) y
  rwa [Real.coe_toNNReal _ (inv_nonneg.2 (by linarith))] at this

end Cutoff

namespace Div

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A function bounded and a.e. strongly measurable on a measurable set of finite measure is
integrable there. -/
theorem integrableOn_of_abs_le {f : E → ℝ} {s : Set E} (hs : MeasurableSet s)
    (hsfin : volume s < ⊤) (hf : AEStronglyMeasurable f (volume.restrict s)) {C : ℝ}
    (hC : ∀ y ∈ s, |f y| ≤ C) : IntegrableOn f s := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hsfin.ne
  exact Integrable.of_bound hf C (ae_restrict_of_forall_mem hs fun y hy ↦ by
    rw [Real.norm_eq_abs]; exact hC y hy)

variable (E) in
/-- **Unit-scale data for Moser's Harnack inequality.** A nonnegative weak solution `w`,
Lipschitz on `B_4 = ball z 4` with a.e. gradient `F` (bounded), of
`-div (a ∇w + w b) = ⟪c, ∇w⟫` on `B_4`, with `a` measurable and uniformly elliptic with constants
`lam, Λ`, and `b, c` measurable with `‖b‖, ‖c‖ ≤ ν`. These are the hypotheses of
`Div.HarnackStatement` with `R = 1` (the Lipschitz constant and the bound on `F` are named). -/
structure HarnackData (z : E) (lam Λ ν : ℝ) where
  /-- The coefficient matrix. -/
  a : E → E →L[ℝ] E
  /-- The drift coefficient in the divergence. -/
  b : E → E
  /-- The drift coefficient on the right-hand side. -/
  c : E → E
  /-- The a.e. gradient of `w`. -/
  F : E → E
  /-- The solution. -/
  w : E → ℝ
  ha_meas : AEStronglyMeasurable a (volume.restrict (ball z 4))
  ha : IsUniformlyElliptic lam Λ a (ball z 4)
  hb_meas : AEStronglyMeasurable b (volume.restrict (ball z 4))
  hc_meas : AEStronglyMeasurable c (volume.restrict (ball z 4))
  hbc : ∀ y ∈ ball z 4, ‖b y‖ ≤ ν ∧ ‖c y‖ ≤ ν
  /-- A Lipschitz constant of `w` on `B_4`. -/
  K : ℝ≥0
  hw_lip : LipschitzOnWith K w (ball z 4)
  hw_nonneg : ∀ y ∈ ball z 4, 0 ≤ w y
  hF_meas : AEStronglyMeasurable F (volume.restrict (ball z 4))
  /-- A bound for `F` on `B_4`. -/
  MF : ℝ
  hF : ∀ y ∈ ball z 4, ‖F y‖ ≤ MF
  hsol : IsWeakSolOnField a (fun y ↦ -(w y • b y)) (fun y ↦ ⟪c y, F y⟫) (ball z 4) w F

namespace HarnackData

variable {z : E} {lam Λ ν : ℝ} (D : HarnackData E z lam Λ ν)

/-- An upper bound for `w` on `B_4`. -/
noncomputable def Mw : ℝ := D.w z + 4 * D.K

theorem w_le {y : E} (hy : y ∈ ball z 4) : D.w y ≤ D.Mw := by
  have h := D.hw_lip.dist_le_mul y hy z (mem_ball_self (by norm_num))
  rw [Real.dist_eq] at h
  have h2 : dist y z < 4 := hy
  have : (D.K : ℝ) * dist y z ≤ D.K * 4 := mul_le_mul_of_nonneg_left h2.le D.K.coe_nonneg
  unfold Mw
  linarith [le_abs_self (D.w y - D.w z)]

theorem continuousOn_w : ContinuousOn D.w (ball z 4) := D.hw_lip.continuousOn

theorem aestronglyMeasurable_w : AEStronglyMeasurable D.w (volume.restrict (ball z 4)) :=
  D.continuousOn_w.aestronglyMeasurable measurableSet_ball

theorem lipschitzOnWith_add {k : ℝ} : LipschitzOnWith D.K (fun y ↦ D.w y + k) (ball z 4) :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [dist_add_right]; exact D.hw_lip.dist_le_mul x hx y hy

theorem add_pos {k : ℝ} (hk : 0 < k) {y : E} (hy : y ∈ ball z 4) : 0 < D.w y + k := by
  linarith [D.hw_nonneg y hy]

theorem mem_Icc {k : ℝ} {y : E} (hy : y ∈ ball z 4) : D.w y + k ∈ Icc k (D.Mw + k) :=
  ⟨by linarith [D.hw_nonneg y hy], by linarith [D.w_le hy]⟩

theorem continuousOn_rpow {k : ℝ} (hk : 0 < k) (γ : ℝ) :
    ContinuousOn (fun y ↦ (D.w y + k) ^ γ) (ball z 4) :=
  (D.continuousOn_w.add continuousOn_const).rpow_const fun _ hy ↦ Or.inl (D.add_pos hk hy).ne'

theorem abs_rpow_le {k : ℝ} (hk : 0 < k) (γ : ℝ) {y : E} (hy : y ∈ ball z 4) :
    |(D.w y + k) ^ γ| ≤ k ^ γ + (D.Mw + k) ^ γ := by
  have hu := D.add_pos hk hy
  obtain ⟨h1, h2⟩ := D.mem_Icc (k := k) hy
  have e1 : 0 ≤ k ^ γ := Real.rpow_nonneg hk.le γ
  have e2 : 0 ≤ (D.Mw + k) ^ γ := Real.rpow_nonneg (hu.le.trans h2) γ
  rw [abs_of_nonneg (Real.rpow_nonneg hu.le γ)]
  rcases le_total 0 γ with hγ | hγ
  · linarith [Real.rpow_le_rpow hu.le h2 hγ]
  · linarith [Real.rpow_le_rpow_of_nonpos hk h1 hγ]

theorem integrableOn_rpow {k : ℝ} (hk : 0 < k) (γ : ℝ) {s : Set E} (hs : s ⊆ ball z 4) :
    IntegrableOn (fun y ↦ (D.w y + k) ^ γ) s :=
  (integrableOn_of_abs_le measurableSet_ball measure_ball_lt_top
    ((D.continuousOn_rpow hk γ).aestronglyMeasurable measurableSet_ball)
    fun _ hy ↦ D.abs_rpow_le hk γ hy).mono_set hs

/-- **The energy inequality for a Lipschitz cutoff.** For `η` Lipschitz with compact support in
`B_4`, `k > 0` and `β ≠ 0`, the weak equation tested with `η² ū^β` (`ū = w + k`) gives
`∫_{B_4} η² ‖∇v‖² ≤ C₀ ((β+1)/2)² (1 + |β|⁻¹)² ∫_{B_4} (‖∇η‖² + η²) v²` for `v = ū^{(β+1)/2}`,
`∇v = ((β+1)/2) ū^{(β-1)/2} F`, `C₀ = energyConst lam Λ ν`. -/
theorem energy_cutoff (hlam : 0 < lam) (hν : 0 ≤ ν) {k : ℝ} (hk : 0 < k) {β : ℝ} (hβ : β ≠ 0)
    {η : E → ℝ} {Kη : ℝ≥0} (hη : LipschitzWith Kη η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ ball z 4) :
    ∫ y in ball z 4, η y ^ 2 * ‖((β + 1) / 2 * (D.w y + k) ^ ((β - 1) / 2)) • D.F y‖ ^ 2 ≤
      energyConst lam Λ ν * ((β + 1) / 2) ^ 2 * (1 + |β|⁻¹) ^ 2 *
        ∫ y in ball z 4, (‖∇ η y‖ ^ 2 + η y ^ 2) * ((D.w y + k) ^ ((β + 1) / 2)) ^ 2 := by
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
  -- the gradient of the test function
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
  exact energy_pow_v measurableSet_ball hUfin hlam hν hk hβ D.ha_meas D.ha D.hb_meas D.hc_meas
    D.hbc D.aestronglyMeasurable_w (fun y hy ↦ ⟨D.hw_nonneg y hy, D.w_le hy⟩) D.hF_meas D.hF
    hη.continuous.aestronglyMeasurable (fun y _ ↦ hCη' y)
    (measurable_gradient η).aestronglyMeasurable
    (fun y _ ↦ norm_gradient_le_of_lipschitzWith hη y)
    (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl) hT
    (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)

end HarnackData

private theorem sq_rpow_half {x : ℝ} (hx : 0 < x) (q : ℝ) : (x ^ (q / 2)) ^ 2 = x ^ q := by
  rw [sq, ← Real.rpow_add hx]; congr 1; ring

variable (E) in
/-- The constant of the reverse Hölder step `Div.HarnackData.reverse_holder`. It depends only on
`lam, Λ, ν`, the Sobolev constant `CS`, `finrank ℝ E` and the volume of a ball of radius `4`. -/
noncomputable def stepConst (lam Λ ν CS : ℝ) : ℝ :=
  26 * (CS * (volume (ball (0 : E) 4)).toReal ^ (1 / (Module.finrank ℝ E : ℝ)) + 1) *
    energyConst lam Λ ν

theorem one_le_stepConst {lam Λ ν CS : ℝ} (hlam : 0 < lam) (hν : 0 ≤ ν) (hCS : 0 ≤ CS) :
    1 ≤ stepConst E lam Λ ν CS := by
  have h1 := one_le_energyConst (Λ := Λ) hlam hν
  have h2 : 0 ≤ CS * (volume (ball (0 : E) 4)).toReal ^ (1 / (Module.finrank ℝ E : ℝ)) := by
    positivity
  unfold stepConst
  nlinarith

namespace HarnackData

variable {z : E} {lam Λ ν : ℝ} (D : HarnackData E z lam Λ ν)

/-- **Reverse Hölder step** of Moser's iteration. If `HasSobolevIneq E χ CS`, then for
`q ≠ 0, 1`, `k > 0` and `0 ≤ ρ' < ρ ≤ 3`, with `ū = w + k`,
`(∫_{B_ρ'} ū^{qχ})^{1/χ} ≤ C₁ (1 + |q|)² (1 + |q - 1|⁻¹)² (ρ - ρ')⁻² ∫_{B_ρ} ū^q`,
`C₁ = stepConst E lam Λ ν CS`. (This is the step for `v = ū^{q/2}`, i.e. `β = q - 1`.) -/
theorem reverse_holder (hlam : 0 < lam) (hν : 0 ≤ ν) {χ CS : ℝ} (hχ : 0 < χ) (hCS : 0 ≤ CS)
    (hSob : HasSobolevIneq E χ CS) {k : ℝ} (hk : 0 < k) {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    {ρ' ρ : ℝ} (hρ'0 : 0 ≤ ρ') (hρ : ρ' < ρ) (hρ3 : ρ ≤ 3) :
    (∫ y in ball z ρ', (D.w y + k) ^ (q * χ)) ^ (1 / χ) ≤
      stepConst E lam Λ ν CS * (1 + |q|) ^ 2 * (1 + |q - 1|⁻¹) ^ 2 * ((ρ - ρ') ^ 2)⁻¹ *
        ∫ y in ball z ρ, (D.w y + k) ^ q := by
  have hU : IsOpen (ball z 4) := isOpen_ball
  have hUfin : volume (ball z 4) < ⊤ := measure_ball_lt_top
  set δ := ρ - ρ' with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ3 : δ ≤ 3 := by rw [hδ]; linarith
  have hρU : ball z ρ ⊆ ball z 4 := ball_subset_ball (by linarith)
  have hρ'U : ball z ρ' ⊆ ball z 4 := ball_subset_ball (by linarith)
  -- the cutoff
  set s := (ρ' + ρ) / 2 with hs
  have hrs : ρ' < s := by rw [hs]; linarith
  set η := cutoff z ρ' s with hηdef
  have hη := lipschitzWith_cutoff (z := z) hrs
  have hηc : HasCompactSupport η := hasCompactSupport_cutoff hrs
  have hηρ : tsupport η ⊆ ball z ρ :=
    (tsupport_cutoff_subset hrs).trans (closedBall_subset_ball (by rw [hs]; linarith))
  have hηU : tsupport η ⊆ ball z 4 := hηρ.trans hρU
  have hη0 : ∀ y ∉ ball z ρ, η y = 0 ∧ ∇ η y = 0 := fun y hy ↦
    ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hy (hηρ h),
      gradient_eq_zero_of_notMem_tsupport fun h ↦ hy (hηρ h)⟩
  have hDη : ∀ y, ‖∇ η y‖ ≤ 2 / δ := fun y ↦ by
    have := norm_gradient_cutoff_le (z := z) hrs y
    have e : s - ρ' = δ / 2 := by rw [hs, hδ]; ring
    rwa [e, inv_div] at this
  have hηb : ∀ y, |η y| ≤ 1 := abs_cutoff_le_one
  have hη1 : ∀ y ∈ ball z ρ', η y = 1 := fun y hy ↦ cutoff_eq_one hrs hy
  -- the energy inequality
  have hE := D.energy_cutoff hlam hν hk (sub_ne_zero.2 hq1) hη hηc hηU
  simp only [sub_add_cancel] at hE
  set E₀ := energyConst lam Λ ν with hE₀
  have hE₀1 : 1 ≤ E₀ := one_le_energyConst hlam hν
  set X := (1 + |q - 1|⁻¹) ^ 2 with hX
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith [inv_nonneg.2 (abs_nonneg (q - 1))]
  set Gv : E → E := fun y ↦ (q / 2 * (D.w y + k) ^ ((q - 1 - 1) / 2)) • D.F y with hGv
  set v : E → ℝ := fun y ↦ (D.w y + k) ^ (q / 2) with hv
  set P := ∫ y in ball z 4, (‖∇ η y‖ ^ 2 + η y ^ 2) * v y ^ 2 with hP
  -- measurability and bounds
  set Bv := k ^ (q / 2) + (D.Mw + k) ^ (q / 2) with hBv
  have hvb : ∀ y ∈ ball z 4, |v y| ≤ Bv := fun y hy ↦ D.abs_rpow_le hk _ hy
  have hvm : AEStronglyMeasurable v (volume.restrict (ball z 4)) :=
    (D.continuousOn_rpow hk _).aestronglyMeasurable measurableSet_ball
  have hDηm : AEStronglyMeasurable (fun y ↦ ‖∇ η y‖) (volume.restrict (ball z 4)) :=
    (measurable_gradient η).norm.aestronglyMeasurable
  have hηm : AEStronglyMeasurable η (volume.restrict (ball z 4)) :=
    hη.continuous.aestronglyMeasurable
  have hPi : IntegrableOn (fun y ↦ (‖∇ η y‖ ^ 2 + η y ^ 2) * v y ^ 2) (ball z 4) := by
    have hm : AEStronglyMeasurable (fun y ↦ (‖∇ η y‖ ^ 2 + η y ^ 2) * v y ^ 2)
        (volume.restrict (ball z 4)) := ((hDηm.pow 2).add (hηm.pow 2)).mul (hvm.pow 2)
    refine integrableOn_of_abs_le measurableSet_ball hUfin hm
      (C := ((2 / δ) ^ 2 + 1) * Bv ^ 2) fun y hy ↦ ?_
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (‖∇ η y‖ ^ 2 + η y ^ 2) * v y ^ 2)]
    have h1 : ‖∇ η y‖ ^ 2 ≤ (2 / δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hDη y) 2
    have h2 : η y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hηb y, abs_nonneg (η y)]
    have h3 : v y ^ 2 ≤ Bv ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hvb y hy) 2
    exact mul_le_mul (by linarith) h3 (sq_nonneg _) (by positivity)
  set BG := |q / 2| * (k ^ ((q - 1 - 1) / 2) + (D.Mw + k) ^ ((q - 1 - 1) / 2)) * D.MF with hBG
  have hGvi : IntegrableOn (fun y ↦ η y ^ 2 * ‖Gv y‖ ^ 2) (ball z 4) := by
    have hGm : AEStronglyMeasurable Gv (volume.restrict (ball z 4)) :=
      (((D.continuousOn_rpow hk ((q - 1 - 1) / 2)).aestronglyMeasurable
        measurableSet_ball).const_mul (q / 2)).smul D.hF_meas
    have hm : AEStronglyMeasurable (fun y ↦ η y ^ 2 * ‖Gv y‖ ^ 2)
        (volume.restrict (ball z 4)) := (hηm.pow 2).mul (hGm.norm.pow 2)
    refine integrableOn_of_abs_le measurableSet_ball hUfin hm (C := 1 * BG ^ 2) fun y hy ↦ ?_
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ η y ^ 2 * ‖Gv y‖ ^ 2)]
    have h2 : η y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hηb y, abs_nonneg (η y)]
    have hG : ‖Gv y‖ ≤ BG := by
      simp only [hGv, norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (D.abs_rpow_le hk _ hy) (abs_nonneg _))
        (D.hF y hy) (norm_nonneg _)
        (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (D.abs_rpow_le hk _ hy)))
    exact mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) hG 2) (sq_nonneg _) zero_le_one
  have hP0 : 0 ≤ P := setIntegral_nonneg measurableSet_ball fun y _ ↦ by positivity
  -- `P ≤ 13 δ⁻² ∫_{B_ρ} ū^q`
  have hPb : P ≤ 13 * (δ ^ 2)⁻¹ * ∫ y in ball z ρ, (D.w y + k) ^ q := by
    rw [hP, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hρU
      (fun y hy ↦ by rw [(hη0 y hy.2).1, (hη0 y hy.2).2]; simp), ← integral_const_mul]
    refine setIntegral_mono_on (hPi.mono_set hρU)
      ((D.integrableOn_rpow hk q hρU).const_mul _) measurableSet_ball fun y hy ↦ ?_
    have hu := D.add_pos hk (hρU hy)
    simp only [hv, sq_rpow_half hu]
    have h1 : ‖∇ η y‖ ^ 2 ≤ (2 / δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hDη y) 2
    have h2 : η y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hηb y, abs_nonneg (η y)]
    have h3 : (2 / δ) ^ 2 + 1 ≤ 13 * (δ ^ 2)⁻¹ := by
      rw [div_pow, div_eq_mul_inv]
      have : 1 ≤ 9 * (δ ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; nlinarith
      linarith
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu.le _)
  -- the Sobolev inequality for `g = η v`
  obtain ⟨Kv, hvL⟩ := exists_lipschitzOnWith_rpow (D.lipschitzOnWith_add (k := k)) hk
    (fun y hy ↦ D.mem_Icc hy) (q / 2)
  obtain ⟨Kg, hg⟩ := lipschitzWith_mul_of_tsupport_subset hU hη hηc hηU hvL hvb
  have hgc : HasCompactSupport (fun y ↦ η y * v y) := hηc.mul_right
  have hgU : tsupport (fun y ↦ η y * v y) ⊆ ball z 4 :=
    tsupport_mul_subset_of_tsupport_subset hηU v
  have hS := hSob _ _ Kg hg hgc (ae_hasGradientAt_of_lipschitzWith hg)
  -- the left side
  have hL : ∫ y in ball z ρ', (D.w y + k) ^ (q * χ) ≤ ∫ y, |η y * v y| ^ (2 * χ) := by
    have e : ∫ y in ball z ρ', (D.w y + k) ^ (q * χ) = ∫ y in ball z ρ', |η y * v y| ^ (2 * χ) := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      have hu := D.add_pos hk (hρ'U hy)
      simp only [hη1 y hy, one_mul, hv, abs_of_nonneg (Real.rpow_nonneg hu.le _),
        ← Real.rpow_mul hu.le]
      congr 1; ring
    rw [e]
    refine setIntegral_le_integral ?_ (Eventually.of_forall fun y ↦ by positivity)
    refine ((continuous_abs.comp hg.continuous).rpow_const fun _ ↦ Or.inr (by positivity))
      |>.integrable_of_hasCompactSupport ?_
    exact hgc.comp_left (g := fun t : ℝ ↦ |t| ^ (2 * χ))
      (by simp [Real.zero_rpow (by positivity : (2 * χ) ≠ 0)])
  -- the support
  set V := (volume (ball (0 : E) 4)).toReal ^ (1 / (Module.finrank ℝ E : ℝ)) with hV
  have hsupp :
      (volume (tsupport fun y ↦ η y * v y)).toReal ^ (1 / (Module.finrank ℝ E : ℝ)) ≤ V := by
    refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by positivity)
    rw [← Measure.addHaar_ball_center volume z 4]
    exact ENNReal.toReal_mono hUfin.ne (measure_mono hgU)
  -- the gradient
  have hgrad : ∫ y, ‖∇ (fun y ↦ η y * v y) y‖ ^ 2 ≤ 2 * P + 2 * (E₀ * (q / 2) ^ 2 * X * P) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball z 4) fun y hy ↦ by
      rw [gradient_eq_zero_of_notMem_tsupport fun h ↦ hy (hgU h)]; simp]
    have hR : ∫ y in ball z 4, (2 * ((‖∇ η y‖ ^ 2 + η y ^ 2) * v y ^ 2) +
        2 * (η y ^ 2 * ‖Gv y‖ ^ 2)) = 2 * P + 2 * ∫ y in ball z 4, η y ^ 2 * ‖Gv y‖ ^ 2 := by
      rw [integral_add (hPi.const_mul 2) (hGvi.const_mul 2), integral_const_mul,
        integral_const_mul]
    have hmono : ∫ y in ball z 4, ‖∇ (fun y ↦ η y * v y) y‖ ^ 2 ≤
        ∫ y in ball z 4, (2 * ((‖∇ η y‖ ^ 2 + η y ^ 2) * v y ^ 2) +
          2 * (η y ^ 2 * ‖Gv y‖ ^ 2)) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ by positivity)
        ((hPi.const_mul 2).add (hGvi.const_mul 2)) ?_
      filter_upwards [D.hsol.1, ae_restrict_of_ae (ae_hasGradientAt_of_lipschitzWith hη),
        ae_restrict_mem measurableSet_ball] with y hwy hηy hy
      have hu := D.add_pos hk hy
      have hvy := hasGradientAt_rpow_const (hasGradientAt_add_const hwy k) hu (q / 2)
      have h := (hasGradientAt_mul hηy hvy).gradient
      have e2 : (q / 2 * (D.w y + k) ^ (q / 2 - 1)) • D.F y = Gv y := by
        simp only [hGv]; congr 3; ring
      rw [h, e2]
      have t1 : ‖η y • Gv y + v y • ∇ η y‖ ≤ |η y| * ‖Gv y‖ + |v y| * ‖∇ η y‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul (η y) (Gv y), norm_smul (v y) (∇ η y), Real.norm_eq_abs, Real.norm_eq_abs]
      have t2 : ‖η y • Gv y + v y • ∇ η y‖ ^ 2 ≤ (|η y| * ‖Gv y‖ + |v y| * ‖∇ η y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) t1 2
      have t3 : (|η y| * ‖Gv y‖ + |v y| * ‖∇ η y‖) ^ 2 ≤
          2 * (η y ^ 2 * ‖Gv y‖ ^ 2) + 2 * (v y ^ 2 * ‖∇ η y‖ ^ 2) := by
        have e1 : (|η y| * ‖Gv y‖) ^ 2 = η y ^ 2 * ‖Gv y‖ ^ 2 := by rw [mul_pow, sq_abs]
        have e3 : (|v y| * ‖∇ η y‖) ^ 2 = v y ^ 2 * ‖∇ η y‖ ^ 2 := by rw [mul_pow, sq_abs]
        rw [← e1, ← e3]
        linarith [two_mul_le_add_sq (|η y| * ‖Gv y‖) (|v y| * ‖∇ η y‖),
          add_sq (|η y| * ‖Gv y‖) (|v y| * ‖∇ η y‖)]
      have t4 : 0 ≤ η y ^ 2 * v y ^ 2 := by positivity
      linarith
    linarith [mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 2)]
  -- assembly
  set I := ∫ y in ball z ρ, (D.w y + k) ^ q with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_ball fun y hy ↦
    Real.rpow_nonneg (D.add_pos hk (hρU hy)).le _
  have hV0 : 0 ≤ V := by positivity
  have hq2 : 1 + E₀ * (q / 2) ^ 2 * X ≤ E₀ * (1 + |q|) ^ 2 * X := by
    have h1 : 1 ≤ E₀ * X := one_le_mul_of_one_le_of_one_le hE₀1 hX1
    have h3 : 1 ≤ (1 + |q|) ^ 2 - (q / 2) ^ 2 := by
      have e : (1 + |q|) ^ 2 = 1 + 2 * |q| + q ^ 2 := by rw [add_sq, sq_abs]; ring
      have e2 : (q / 2) ^ 2 = q ^ 2 / 4 := by ring
      rw [e, e2]
      linarith [sq_nonneg q, abs_nonneg q]
    have h4 : E₀ * X * 1 ≤ E₀ * X * ((1 + |q|) ^ 2 - (q / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have key : E₀ * (1 + |q|) ^ 2 * X - (1 + E₀ * (q / 2) ^ 2 * X) =
        (E₀ * X * ((1 + |q|) ^ 2 - (q / 2) ^ 2) - E₀ * X * 1) + (E₀ * X - 1) := by ring
    rw [← sub_nonneg, key]
    exact add_nonneg (by linarith) (by linarith)
  have hLHS : (∫ y in ball z ρ', (D.w y + k) ^ (q * χ)) ^ (1 / χ) ≤
      CS * V * (2 * P + 2 * (E₀ * (q / 2) ^ 2 * X * P)) := by
    refine (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball fun y hy ↦
      Real.rpow_nonneg (D.add_pos hk (hρ'U hy)).le _) hL (by positivity)).trans (hS.trans ?_)
    gcongr
  calc _ ≤ CS * V * (2 * P + 2 * (E₀ * (q / 2) ^ 2 * X * P)) := hLHS
    _ = 2 * (CS * V) * (1 + E₀ * (q / 2) ^ 2 * X) * P := by ring
    _ ≤ 2 * (CS * V + 1) * (E₀ * (1 + |q|) ^ 2 * X) * (13 * (δ ^ 2)⁻¹ * I) := by
      gcongr
      · linarith
    _ = stepConst E lam Λ ν CS * (1 + |q|) ^ 2 * X * (δ ^ 2)⁻¹ * I := by
      rw [stepConst, ← hV, ← hE₀]; ring

end HarnackData

end Div

end BasicElliptic
