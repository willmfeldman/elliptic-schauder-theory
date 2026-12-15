/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Defs.Elliptic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Energy (Caccioppoli) inequalities for Moser's iteration

Let `U` be a measurable set of finite measure and let `w ≥ 0` (bounded, with a.e. gradient `F`)
satisfy the weak identity of `-div (a ∇w + w b) = ⟪c, ∇w⟫` on `U`, with
`lam ‖ξ‖² ≤ ⟪a ξ, ξ⟫`, `‖a‖ ≤ Λ`, `‖b‖, ‖c‖ ≤ ν`. For `k > 0` put `ū = w + k`. For a cutoff
`η` with "gradient" `Dη` (only the formulas matter: no differentiability is assumed here) and
`β ≠ 0`, the test function `φ = η² ū^β`, with gradient `Φ = 2 η ū^β Dη + β η² ū^{β-1} F`, gives
(GT (8.47)–(8.50) with `d = 0`)

`∫_U η² ū^{β-1} ‖F‖² ≤ energyConst lam Λ ν (1 + |β|⁻¹)² ∫_U (‖Dη‖² + η²) ū^{β+1}`.

The tested weak identity is taken as a hypothesis, in the form
`∫_U ⟪a F, Φ⟫ = ∫_U ⟪-(w b), Φ⟫ + ∫_U ⟪c, F⟫ φ`
(`Div.IsWeakEqOn a (fun y ↦ -(w y • b y)) (fun y ↦ ⟪c y, F y⟫) F U U` evaluated at the Lipschitz
test `φ`), so that this file is independent of the Lipschitz-test extension.

* `BasicElliptic.Div.energyConst lam Λ ν`: the explicit constant, `≥ 1`.
* `BasicElliptic.Div.energy_pow`: the energy inequality for `ū^β`, `β ≠ 0`. For `β = -1` it is
  the logarithmic estimate `∫ η² ‖F‖² / ū² ≤ 4 energyConst ∫ (‖Dη‖² + η²)`.
* `BasicElliptic.Div.energy_pow_v`: the same for `v = ū^{(β+1)/2}` and its gradient
  `Gv = ((β+1)/2) ū^{(β-1)/2} F`.

## Proof

Write `s = ū^{(β-1)/2}`, `t = ū^{(β+1)/2}`, so `ū^{β-1} = s²`, `ū^β = s t`, `ū^{β+1} = t²` and
`t = ū s`. Expanding `⟪a F, Φ⟫` the identity reads `β ∫ η² ū^{β-1} ⟪a F, F⟫ = ∫ R` with
`R = ⟪-(w b), Φ⟫ + ⟪c, F⟫ φ - 2 η ū^β ⟪a F, Dη⟫`. Since `0 ≤ w ≤ ū` (no splitting off of the
`k b` term is needed), pointwise on `U`
`|R| ≤ 2|Λ| X Y + (|β| + 1) ν X Z + 2 ν Y Z` with `X = |η| s ‖F‖`, `Y = ‖Dη‖ t`, `Z = |η| t`,
and Young's inequality gives `|R| ≤ (|β| lam / 2) X² + K (Y² + Z²)`,
`K = (2|Λ| + (|β|+1) ν)² / (|β| lam) + ν`. Ellipticity gives
`|β| lam I ≤ |β ∫ η² ū^{β-1} ⟪a F, F⟫| = |∫ R| ≤ (|β| lam / 2) I + K J`, hence
`I ≤ 2 K / (|β| lam) J ≤ energyConst lam Λ ν (1 + |β|⁻¹)² J`. All integrability comes from
boundedness on the finite-measure set `U`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §8.5, (8.47)–(8.50).
* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.
  14 (1961), 577–591.
-/

public section

open MeasureTheory Set RealInnerProductSpace

namespace BasicElliptic

namespace Div

/-- The constant of the energy inequality `Div.energy_pow`; it depends only on `lam, Λ, ν`. -/
noncomputable def energyConst (lam Λ ν : ℝ) : ℝ :=
  1 + 2 * ((2 * |Λ| + ν) / lam) ^ 2 + 2 * ν / lam

theorem one_le_energyConst {lam Λ ν : ℝ} (hlam : 0 < lam) (hν : 0 ≤ ν) :
    1 ≤ energyConst lam Λ ν := by
  have h1 : 0 ≤ 2 * ν / lam := by positivity
  have h2 : 0 ≤ 2 * ((2 * |Λ| + ν) / lam) ^ 2 := by positivity
  unfold energyConst
  linarith

theorem energyConst_pos {lam Λ ν : ℝ} (hlam : 0 < lam) (hν : 0 ≤ ν) :
    0 < energyConst lam Λ ν :=
  one_pos.trans_le (one_le_energyConst hlam hν)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Bounded measurable functions on `U` -/

section Bdd

variable {G : Type*} [NormedAddCommGroup G] {U : Set E}

/-- `f` is a.e. strongly measurable on `volume.restrict U` and bounded on `U`. -/
private def BddOn (U : Set E) (f : E → G) : Prop :=
  AEStronglyMeasurable f (volume.restrict U) ∧ ∃ C, ∀ y ∈ U, ‖f y‖ ≤ C

private lemma BddOn.integrable {f : E → G} (hU : MeasurableSet U) (hUfin : volume U < ⊤)
    (h : BddOn U f) : Integrable f (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUfin.ne
  obtain ⟨hm, C, hC⟩ := h
  exact Integrable.of_bound hm C (ae_restrict_of_forall_mem hU hC)

private lemma BddOn.add {f g : E → G} (hf : BddOn U f) (hg : BddOn U g) :
    BddOn U (fun y ↦ f y + g y) := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  exact ⟨hfm.add hgm, C + D, fun y hy ↦ (norm_add_le _ _).trans (add_le_add (hC y hy) (hD y hy))⟩

private lemma BddOn.neg {f : E → G} (hf : BddOn U f) : BddOn U (fun y ↦ -f y) := by
  obtain ⟨hfm, C, hC⟩ := hf
  exact ⟨hfm.neg, C, fun y hy ↦ by rw [norm_neg]; exact hC y hy⟩

private lemma BddOn.sub {f g : E → G} (hf : BddOn U f) (hg : BddOn U g) :
    BddOn U (fun y ↦ f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma BddOn.mul {f g : E → ℝ} (hf : BddOn U f) (hg : BddOn U g) :
    BddOn U (fun y ↦ f y * g y) := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  refine ⟨hfm.mul hgm, C * D, fun y hy ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC y hy) (hD y hy) (norm_nonneg _) ((norm_nonneg _).trans (hC y hy))

private lemma BddOn.const (c : ℝ) : BddOn U (fun _ : E ↦ c) :=
  ⟨aestronglyMeasurable_const, ‖c‖, fun _ _ ↦ le_rfl⟩

private lemma BddOn.const_mul {f : E → ℝ} (hf : BddOn U f) (c : ℝ) :
    BddOn U (fun y ↦ c * f y) :=
  (BddOn.const c).mul hf

private lemma BddOn.pow {f : E → ℝ} (hf : BddOn U f) (n : ℕ) : BddOn U (fun y ↦ f y ^ n) := by
  obtain ⟨hfm, C, hC⟩ := hf
  refine ⟨hfm.pow n, C ^ n, fun y hy ↦ ?_⟩
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC y hy) n

private lemma BddOn.norm {f : E → E} (hf : BddOn U f) : BddOn U (fun y ↦ ‖f y‖) := by
  obtain ⟨hfm, C, hC⟩ := hf
  exact ⟨hfm.norm, C, fun y hy ↦ by rw [norm_norm]; exact hC y hy⟩

private lemma BddOn.smul {f : E → ℝ} {g : E → E} (hf : BddOn U f) (hg : BddOn U g) :
    BddOn U (fun y ↦ f y • g y) := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  refine ⟨hfm.smul hgm, C * D, fun y hy ↦ ?_⟩
  rw [norm_smul]
  exact mul_le_mul (hC y hy) (hD y hy) (norm_nonneg _) ((norm_nonneg _).trans (hC y hy))

private lemma BddOn.inner {f g : E → E} (hf : BddOn U f) (hg : BddOn U g) :
    BddOn U (fun y ↦ ⟪f y, g y⟫) := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  refine ⟨hfm.inner hgm, C * D, fun y hy ↦ ?_⟩
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (hC y hy) (hD y hy) (norm_nonneg _) ((norm_nonneg _).trans (hC y hy)))

private lemma BddOn.apply {a : E → E →L[ℝ] E} {f : E → E} (ha : BddOn U a) (hf : BddOn U f) :
    BddOn U (fun y ↦ a y (f y)) := by
  obtain ⟨ham, C, hC⟩ := ha
  obtain ⟨hfm, D, hD⟩ := hf
  refine ⟨(isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous
    |>.comp_aestronglyMeasurable (ham.prodMk hfm), C * D, fun y hy ↦ ?_⟩
  exact ((a y).le_opNorm _).trans
    (mul_le_mul (hC y hy) (hD y hy) (norm_nonneg _) ((norm_nonneg _).trans (hC y hy)))

private lemma bddOn_rpow {w : E → ℝ} {M k : ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict U))
    (hw : ∀ y ∈ U, 0 ≤ w y ∧ w y ≤ M) (hk : 0 < k) (γ : ℝ) :
    BddOn U (fun y ↦ (w y + k) ^ γ) := by
  refine ⟨((hw_meas.aemeasurable.add_const k).pow_const γ).aestronglyMeasurable,
    k ^ γ + (M + k) ^ γ, fun y hy ↦ ?_⟩
  obtain ⟨hw0, hwM⟩ := hw y hy
  have hu : 0 < w y + k := by linarith
  have h1 : 0 ≤ k ^ γ := Real.rpow_nonneg hk.le γ
  have h2 : 0 ≤ (M + k) ^ γ := Real.rpow_nonneg (by linarith) γ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hu.le γ)]
  rcases le_total 0 γ with hγ | hγ
  · have := Real.rpow_le_rpow hu.le (by linarith : w y + k ≤ M + k) hγ
    linarith
  · have := Real.rpow_le_rpow_of_nonpos hk (by linarith : k ≤ w y + k) hγ
    linarith

end Bdd

/-! ### Pointwise estimates -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise bound for the right-hand side `R = ⟪-(w b), Φ⟫ + ⟪c, F⟫ φ - 2 η ū^β ⟪a F, Dη⟫`,
written with `s = ū^{(β-1)/2}`, `t = ū^{(β+1)/2} = ū s`. -/
private lemma rhs_bound {A : E →L[ℝ] E} {bv cv F D : E} {L ν β w u e s t : ℝ}
    (hA : ‖A‖ ≤ L) (hb : ‖bv‖ ≤ ν) (hc : ‖cv‖ ≤ ν) (hw : 0 ≤ w) (hwu : w ≤ u) (hs : 0 ≤ s)
    (hts : t = u * s) :
    |⟪-(w • bv), (2 * e * (s * t)) • D + (β * e ^ 2 * (s * s)) • F⟫ +
        ⟪cv, F⟫ * (e ^ 2 * (s * t)) - 2 * e * (s * t) * ⟪A F, D⟫| ≤
      2 * L * (|e| * s * ‖F‖) * (‖D‖ * t) + (|β| + 1) * ν * (|e| * s * ‖F‖) * (|e| * t) +
        2 * ν * (‖D‖ * t) * (|e| * t) := by
  have hu : 0 ≤ u := hw.trans hwu
  have ht : 0 ≤ t := hts ▸ mul_nonneg hu hs
  have hν : 0 ≤ ν := (norm_nonneg _).trans hb
  have hL : 0 ≤ L := (norm_nonneg _).trans hA
  -- the norm of `Φ`
  have hΦ : ‖(2 * e * (s * t)) • D + (β * e ^ 2 * (s * s)) • F‖ ≤
      2 * |e| * (s * t) * ‖D‖ + |β| * |e| ^ 2 * (s * s) * ‖F‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [abs_mul, abs_pow, abs_two, abs_of_nonneg hs, abs_of_nonneg ht]
  have h1 : |⟪-(w • bv), (2 * e * (s * t)) • D + (β * e ^ 2 * (s * s)) • F⟫| ≤
      (u * ν) * (2 * |e| * (s * t) * ‖D‖ + |β| * |e| ^ 2 * (s * s) * ‖F‖) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ hΦ (norm_nonneg _) (by positivity))
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hw]
    exact mul_le_mul hwu hb (norm_nonneg _) hu
  have h2 : |⟪cv, F⟫ * (e ^ 2 * (s * t))| ≤ ν * ‖F‖ * (|e| ^ 2 * (s * t)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ e ^ 2 * (s * t)), ← sq_abs e]
    refine mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have h3 : |2 * e * (s * t) * ⟪A F, D⟫| ≤ 2 * |e| * (s * t) * (L * ‖F‖ * ‖D‖) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (mul_nonneg hs ht)]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right ((A.le_opNorm F).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (norm_nonneg _)
  have key : (u * ν) * (2 * |e| * (s * t) * ‖D‖ + |β| * |e| ^ 2 * (s * s) * ‖F‖) +
      ν * ‖F‖ * (|e| ^ 2 * (s * t)) + 2 * |e| * (s * t) * (L * ‖F‖ * ‖D‖) =
      2 * L * (|e| * s * ‖F‖) * (‖D‖ * t) + (|β| + 1) * ν * (|e| * s * ‖F‖) * (|e| * t) +
        2 * ν * (‖D‖ * t) * (|e| * t) := by
    subst hts; ring
  calc _ ≤ |⟪-(w • bv), (2 * e * (s * t)) • D + (β * e ^ 2 * (s * s)) • F⟫| +
        |⟪cv, F⟫ * (e ^ 2 * (s * t))| + |2 * e * (s * t) * ⟪A F, D⟫| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by rw [← key]; gcongr

/-- Young's inequality, in the combination used by `Div.energy_pow`. -/
private lemma young_combo {X Y Z L ν B ε : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (hν : 0 ≤ ν) (hB : 0 ≤ B) (hε : 0 < ε) :
    2 * L * X * Y + (B + 1) * ν * X * Z + 2 * ν * Y * Z ≤
      ε / 2 * X ^ 2 + ((2 * L + (B + 1) * ν) ^ 2 / ε + ν) * (Y ^ 2 + Z ^ 2) := by
  set p := 2 * L + (B + 1) * ν with hp
  have h1 : 2 * L * X * Y + (B + 1) * ν * X * Z ≤ p * X * (Y + Z) := by
    have : 0 ≤ 2 * L * X * Z + (B + 1) * ν * X * Y := by positivity
    nlinarith
  have h2 : p * X * (Y + Z) ≤ ε / 2 * X ^ 2 + p ^ 2 / ε * (Y ^ 2 + Z ^ 2) := by
    have h3 : p * X * (Y + Z) ≤ ε / 2 * X ^ 2 + p ^ 2 / (2 * ε) * (Y + Z) ^ 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ two_ne_zero (by positivity),
        le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (ε * X - p * (Y + Z))]
    have h4 : p ^ 2 / (2 * ε) * (Y + Z) ^ 2 ≤ p ^ 2 / ε * (Y ^ 2 + Z ^ 2) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hε]
      have : 0 ≤ p ^ 2 * ε := by positivity
      nlinarith [sq_nonneg (Y - Z)]
    linarith
  have h5 : 2 * ν * Y * Z ≤ ν * (Y ^ 2 + Z ^ 2) := by nlinarith [sq_nonneg (Y - Z)]
  nlinarith

/-- The constant `2 K / (B lam)` of the proof is at most `energyConst lam Λ ν (1 + B⁻¹)²`. -/
private lemma const_bound {lam Λ ν B : ℝ} (hlam : 0 < lam) (hν : 0 ≤ ν) (hB : 0 < B) :
    2 * ((2 * |Λ| + (B + 1) * ν) ^ 2 / (B * lam) + ν) / (B * lam) ≤
      energyConst lam Λ ν * (1 + B⁻¹) ^ 2 := by
  set A := 2 * |Λ| + ν with hA
  set q := 1 + B⁻¹ with hq
  have hA0 : 0 ≤ A := by positivity
  have hBi : 0 < B⁻¹ := inv_pos.2 hB
  have hq1 : 1 ≤ q := by linarith
  have hp : (2 * |Λ| + (B + 1) * ν) / B ≤ A * q := by
    have hAqB : A * q * B = A * B + A := by rw [hq]; field_simp
    rw [div_le_iff₀ hB, hAqB, hA]
    nlinarith [mul_nonneg (abs_nonneg Λ) hB.le]
  have hp2 : ((2 * |Λ| + (B + 1) * ν) / B) ^ 2 ≤ (A * q) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hp 2
  have hBq : B⁻¹ ≤ q ^ 2 := by nlinarith
  have heq : 2 * ((2 * |Λ| + (B + 1) * ν) ^ 2 / (B * lam) + ν) / (B * lam) =
      2 * ((2 * |Λ| + (B + 1) * ν) / B) ^ 2 / lam ^ 2 + 2 * ν / lam * B⁻¹ := by
    field_simp
  rw [heq]
  have h1 : 2 * ((2 * |Λ| + (B + 1) * ν) / B) ^ 2 / lam ^ 2 ≤ 2 * (A / lam) ^ 2 * q ^ 2 := by
    have : 2 * (A / lam) ^ 2 * q ^ 2 = 2 * (A * q) ^ 2 / lam ^ 2 := by field_simp
    rw [this]
    gcongr
  have h2 : 2 * ν / lam * B⁻¹ ≤ 2 * ν / lam * q ^ 2 :=
    mul_le_mul_of_nonneg_left hBq (by positivity)
  have h3 : 0 ≤ q ^ 2 := by positivity
  unfold energyConst
  nlinarith

/-! ### The energy inequalities -/

/-- **Energy (Caccioppoli) inequality for powers** (GT (8.47)–(8.50), `d = 0`). Let `0 ≤ w ≤ M`
on the finite-measure set `U`, `k > 0`, `ū = w + k`, `β ≠ 0`, and let the weak identity of
`-div (a F + w b) = ⟪c, F⟫` hold for the test `φ = η² ū^β` with gradient
`Φ = 2 η ū^β Dη + β η² ū^{β-1} F` (`hT`). Then
`∫_U η² ū^{β-1} ‖F‖² ≤ energyConst lam Λ ν (1 + |β|⁻¹)² ∫_U (‖Dη‖² + η²) ū^{β+1}`.
The bounds `M`, `MF`, `Cη`, `CD` are qualitative. For `β = -1` this is the logarithmic estimate. -/
theorem energy_pow {U : Set E} (hU : MeasurableSet U) (hUfin : volume U < ⊤)
    {lam Λ ν M MF Cη CD k β : ℝ} {a : E → E →L[ℝ] E} {b c F Dη Φ : E → E} {w η φ : E → ℝ}
    (hlam : 0 < lam) (hν : 0 ≤ ν) (hk : 0 < k) (hβ : β ≠ 0)
    (ha_meas : AEStronglyMeasurable a (volume.restrict U)) (ha : IsUniformlyElliptic lam Λ a U)
    (hb_meas : AEStronglyMeasurable b (volume.restrict U))
    (hc_meas : AEStronglyMeasurable c (volume.restrict U))
    (hbc : ∀ y ∈ U, ‖b y‖ ≤ ν ∧ ‖c y‖ ≤ ν)
    (hw_meas : AEStronglyMeasurable w (volume.restrict U)) (hw : ∀ y ∈ U, 0 ≤ w y ∧ w y ≤ M)
    (hF_meas : AEStronglyMeasurable F (volume.restrict U)) (hF : ∀ y ∈ U, ‖F y‖ ≤ MF)
    (hη_meas : AEStronglyMeasurable η (volume.restrict U)) (hη : ∀ y ∈ U, |η y| ≤ Cη)
    (hDη_meas : AEStronglyMeasurable Dη (volume.restrict U)) (hDη : ∀ y ∈ U, ‖Dη y‖ ≤ CD)
    (hφ : ∀ᵐ y ∂(volume.restrict U), φ y = η y ^ 2 * (w y + k) ^ β)
    (hΦ : ∀ᵐ y ∂(volume.restrict U), Φ y =
      (2 * η y * (w y + k) ^ β) • Dη y + (β * η y ^ 2 * (w y + k) ^ (β - 1)) • F y)
    (hT : ∫ y in U, ⟪a y (F y), Φ y⟫ =
      (∫ y in U, ⟪-(w y • b y), Φ y⟫) + ∫ y in U, ⟪c y, F y⟫ * φ y) :
    ∫ y in U, η y ^ 2 * (w y + k) ^ (β - 1) * ‖F y‖ ^ 2 ≤
      energyConst lam Λ ν * (1 + |β|⁻¹) ^ 2 *
        ∫ y in U, (‖Dη y‖ ^ 2 + η y ^ 2) * (w y + k) ^ (β + 1) := by
  -- bounded building blocks
  have bη : BddOn U η := ⟨hη_meas, Cη, fun y hy ↦ by rw [Real.norm_eq_abs]; exact hη y hy⟩
  have bD : BddOn U Dη := ⟨hDη_meas, CD, hDη⟩
  have bF : BddOn U F := ⟨hF_meas, MF, hF⟩
  have bb : BddOn U b := ⟨hb_meas, ν, fun y hy ↦ (hbc y hy).1⟩
  have bc : BddOn U c := ⟨hc_meas, ν, fun y hy ↦ (hbc y hy).2⟩
  have ba : BddOn U a := ⟨ha_meas, Λ, fun y hy ↦ (ha y hy).2⟩
  have bw : BddOn U w := ⟨hw_meas, M, fun y hy ↦ by
    rw [Real.norm_of_nonneg (hw y hy).1]; exact (hw y hy).2⟩
  have bu : ∀ γ : ℝ, BddOn U (fun y ↦ (w y + k) ^ γ) := bddOn_rpow hw_meas hw hk
  have baF : BddOn U (fun y ↦ a y (F y)) := ba.apply bF
  have bΦ : BddOn U (fun y ↦
      (2 * η y * (w y + k) ^ β) • Dη y + (β * η y ^ 2 * (w y + k) ^ (β - 1)) • F y) :=
    ((bη.const_mul 2).mul (bu β) |>.smul bD).add
      (((bη.pow 2).const_mul β).mul (bu (β - 1)) |>.smul bF)
  -- integrability of the integrands
  have iI : Integrable (fun y ↦ η y ^ 2 * (w y + k) ^ (β - 1) * ‖F y‖ ^ 2)
      (volume.restrict U) :=
    (((bη.pow 2).mul (bu _)).mul (bF.norm.pow 2)).integrable hU hUfin
  have iJ : Integrable (fun y ↦ (‖Dη y‖ ^ 2 + η y ^ 2) * (w y + k) ^ (β + 1))
      (volume.restrict U) :=
    (((bD.norm.pow 2).add (bη.pow 2)).mul (bu _)).integrable hU hUfin
  have iQ : Integrable (fun y ↦ η y ^ 2 * (w y + k) ^ (β - 1) * ⟪a y (F y), F y⟫)
      (volume.restrict U) :=
    (((bη.pow 2).mul (bu _)).mul (baF.inner bF)).integrable hU hUfin
  have iD : Integrable (fun y ↦ 2 * η y * (w y + k) ^ β * ⟪a y (F y), Dη y⟫)
      (volume.restrict U) :=
    (((bη.const_mul 2).mul (bu _)).mul (baF.inner bD)).integrable hU hUfin
  have iB : Integrable (fun y ↦ ⟪-(w y • b y),
      (2 * η y * (w y + k) ^ β) • Dη y + (β * η y ^ 2 * (w y + k) ^ (β - 1)) • F y⟫)
      (volume.restrict U) :=
    ((bw.smul bb).neg.inner bΦ).integrable hU hUfin
  have iC : Integrable (fun y ↦ ⟪c y, F y⟫ * (η y ^ 2 * (w y + k) ^ β)) (volume.restrict U) :=
    ((bc.inner bF).mul ((bη.pow 2).mul (bu _))).integrable hU hUfin
  -- rewrite the tested identity
  set I := ∫ y in U, η y ^ 2 * (w y + k) ^ (β - 1) * ‖F y‖ ^ 2 with hI
  set J := ∫ y in U, (‖Dη y‖ ^ 2 + η y ^ 2) * (w y + k) ^ (β + 1) with hJ
  set Q := ∫ y in U, η y ^ 2 * (w y + k) ^ (β - 1) * ⟪a y (F y), F y⟫ with hQ
  have e1 : ∫ y in U, ⟪a y (F y), Φ y⟫ =
      (∫ y in U, 2 * η y * (w y + k) ^ β * ⟪a y (F y), Dη y⟫) + β * Q := by
    rw [hQ, ← integral_const_mul, ← integral_add iD (iQ.const_mul β)]
    refine integral_congr_ae (hΦ.mono fun y hy ↦ ?_)
    simp only [hy, inner_add_right, real_inner_smul_right]
    ring
  have e2 : ∫ y in U, ⟪-(w y • b y), Φ y⟫ = ∫ y in U, ⟪-(w y • b y),
      (2 * η y * (w y + k) ^ β) • Dη y + (β * η y ^ 2 * (w y + k) ^ (β - 1)) • F y⟫ :=
    integral_congr_ae (hΦ.mono fun y hy ↦ by simp only [hy])
  have e3 : ∫ y in U, ⟪c y, F y⟫ * φ y = ∫ y in U, ⟪c y, F y⟫ * (η y ^ 2 * (w y + k) ^ β) :=
    integral_congr_ae (hφ.mono fun y hy ↦ by simp only [hy])
  rw [e1, e2, e3] at hT
  -- `β Q = ∫ R`
  set R : E → ℝ := fun y ↦ ⟪-(w y • b y),
      (2 * η y * (w y + k) ^ β) • Dη y + (β * η y ^ 2 * (w y + k) ^ (β - 1)) • F y⟫ +
      ⟪c y, F y⟫ * (η y ^ 2 * (w y + k) ^ β) - 2 * η y * (w y + k) ^ β * ⟪a y (F y), Dη y⟫
    with hR
  have iBC : Integrable (fun y ↦ ⟪-(w y • b y),
      (2 * η y * (w y + k) ^ β) • Dη y + (β * η y ^ 2 * (w y + k) ^ (β - 1)) • F y⟫ +
      ⟪c y, F y⟫ * (η y ^ 2 * (w y + k) ^ β)) (volume.restrict U) := iB.add iC
  have hRint : ∫ y in U, R y = (∫ y in U, ⟪-(w y • b y),
      (2 * η y * (w y + k) ^ β) • Dη y + (β * η y ^ 2 * (w y + k) ^ (β - 1)) • F y⟫) +
      (∫ y in U, ⟪c y, F y⟫ * (η y ^ 2 * (w y + k) ^ β)) -
      ∫ y in U, 2 * η y * (w y + k) ^ β * ⟪a y (F y), Dη y⟫ := by
    rw [← integral_add iB iC, ← integral_sub iBC iD]
  have hβQ : β * Q = ∫ y in U, R y := by
    rw [hRint]
    linarith
  -- pointwise bounds
  set B := |β| with hB
  have hB0 : 0 < B := abs_pos.2 hβ
  set ε := B * lam with hε
  have hε0 : 0 < ε := mul_pos hB0 hlam
  set K := (2 * |Λ| + (B + 1) * ν) ^ 2 / ε + ν with hK
  have hpt : ∀ y ∈ U, |R y| ≤ ε / 2 * (η y ^ 2 * (w y + k) ^ (β - 1) * ‖F y‖ ^ 2) +
      K * ((‖Dη y‖ ^ 2 + η y ^ 2) * (w y + k) ^ (β + 1)) := by
    intro y hy
    obtain ⟨hw0, -⟩ := hw y hy
    have hu : 0 < w y + k := by linarith
    set u := w y + k with hu_def
    set s := u ^ ((β - 1) / 2) with hs_def
    set t := u ^ ((β + 1) / 2) with ht_def
    have hs : 0 ≤ s := Real.rpow_nonneg hu.le _
    have ht : 0 ≤ t := Real.rpow_nonneg hu.le _
    have hss : u ^ (β - 1) = s * s := by
      rw [hs_def, ← Real.rpow_add hu]; congr 1; ring
    have hst : u ^ β = s * t := by
      rw [hs_def, ht_def, ← Real.rpow_add hu]; congr 1; ring
    have htt : u ^ (β + 1) = t * t := by
      rw [ht_def, ← Real.rpow_add hu]; congr 1; ring
    have hts : t = u * s := by
      rw [ht_def, hs_def, show (β + 1) / 2 = (β - 1) / 2 + 1 by ring,
        Real.rpow_add_one hu.ne']
      ring
    have h1 := rhs_bound (A := a y) (bv := b y) (cv := c y) (F := F y) (D := Dη y) (e := η y)
      (β := β) ((ha y hy).2.trans (le_abs_self Λ)) (hbc y hy).1 (hbc y hy).2 hw0
      (by linarith : w y ≤ u) hs hts
    have h2 := young_combo (X := |η y| * s * ‖F y‖) (Y := ‖Dη y‖ * t) (Z := |η y| * t)
      (L := |Λ|) (ν := ν) (B := B) (by positivity) (by positivity) (by positivity)
      (abs_nonneg _) hν hB0.le hε0
    simp only [hR]
    rw [hss, hst, htt]
    refine h1.trans (h2.trans (le_of_eq ?_))
    rw [hK, ← sq_abs (η y)]
    ring
  -- ellipticity
  have hIQ : lam * I ≤ Q := by
    rw [hI, hQ, ← integral_const_mul]
    refine integral_mono_ae (iI.const_mul lam) iQ (ae_restrict_of_forall_mem hU fun y hy ↦ ?_)
    have hu : 0 < w y + k := by linarith [(hw y hy).1]
    have h0 : 0 ≤ η y ^ 2 * (w y + k) ^ (β - 1) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hu.le _)
    have := mul_le_mul_of_nonneg_left ((ha y hy).1 (F y)) h0
    simp only
    linarith
  have hI0 : 0 ≤ I := integral_nonneg_of_ae (ae_restrict_of_forall_mem hU fun y hy ↦ by
    have hu : 0 < w y + k := by linarith [(hw y hy).1]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hu.le _)) (sq_nonneg _))
  have hJ0 : 0 ≤ J := integral_nonneg_of_ae (ae_restrict_of_forall_mem hU fun y hy ↦ by
    have hu : 0 < w y + k := by linarith [(hw y hy).1]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hu.le _))
  have hQ0 : 0 ≤ Q := le_trans (mul_nonneg hlam.le hI0) hIQ
  -- the integrated inequality
  have hRb : |∫ y in U, R y| ≤ ε / 2 * I + K * J := by
    refine (abs_integral_le_integral_abs).trans ?_
    rw [hI, hJ, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (iI.const_mul _) (iJ.const_mul _)]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦ abs_nonneg _)
      ((iI.const_mul _).add (iJ.const_mul _)) (ae_restrict_of_forall_mem hU hpt)
  have hmain : ε * I ≤ ε / 2 * I + K * J := by
    calc ε * I = B * (lam * I) := by rw [hε]; ring
      _ ≤ B * Q := mul_le_mul_of_nonneg_left hIQ hB0.le
      _ = |∫ y in U, R y| := by rw [← hβQ, abs_mul, abs_of_nonneg hQ0]
      _ ≤ _ := hRb
  have hI2 : I ≤ 2 * K / ε * J := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε0]
    linarith
  calc I ≤ 2 * K / ε * J := hI2
    _ ≤ energyConst lam Λ ν * (1 + |β|⁻¹) ^ 2 * J :=
      mul_le_mul_of_nonneg_right (const_bound hlam hν hB0) hJ0

/-- **Energy inequality for `v = ū^{(β+1)/2}`.** Under the hypotheses of `Div.energy_pow`, with
`v = ū^{(β+1)/2}` and its a.e. gradient `Gv = ((β+1)/2) ū^{(β-1)/2} F` (given up to a.e. equality
on `U`),
`∫_U η² ‖Gv‖² ≤ energyConst lam Λ ν ((β+1)/2)² (1 + |β|⁻¹)² ∫_U (‖Dη‖² + η²) v²`. -/
theorem energy_pow_v {U : Set E} (hU : MeasurableSet U) (hUfin : volume U < ⊤)
    {lam Λ ν M MF Cη CD k β : ℝ} {a : E → E →L[ℝ] E} {b c F Dη Φ Gv : E → E}
    {w η φ v : E → ℝ}
    (hlam : 0 < lam) (hν : 0 ≤ ν) (hk : 0 < k) (hβ : β ≠ 0)
    (ha_meas : AEStronglyMeasurable a (volume.restrict U)) (ha : IsUniformlyElliptic lam Λ a U)
    (hb_meas : AEStronglyMeasurable b (volume.restrict U))
    (hc_meas : AEStronglyMeasurable c (volume.restrict U))
    (hbc : ∀ y ∈ U, ‖b y‖ ≤ ν ∧ ‖c y‖ ≤ ν)
    (hw_meas : AEStronglyMeasurable w (volume.restrict U)) (hw : ∀ y ∈ U, 0 ≤ w y ∧ w y ≤ M)
    (hF_meas : AEStronglyMeasurable F (volume.restrict U)) (hF : ∀ y ∈ U, ‖F y‖ ≤ MF)
    (hη_meas : AEStronglyMeasurable η (volume.restrict U)) (hη : ∀ y ∈ U, |η y| ≤ Cη)
    (hDη_meas : AEStronglyMeasurable Dη (volume.restrict U)) (hDη : ∀ y ∈ U, ‖Dη y‖ ≤ CD)
    (hφ : ∀ᵐ y ∂(volume.restrict U), φ y = η y ^ 2 * (w y + k) ^ β)
    (hΦ : ∀ᵐ y ∂(volume.restrict U), Φ y =
      (2 * η y * (w y + k) ^ β) • Dη y + (β * η y ^ 2 * (w y + k) ^ (β - 1)) • F y)
    (hT : ∫ y in U, ⟪a y (F y), Φ y⟫ =
      (∫ y in U, ⟪-(w y • b y), Φ y⟫) + ∫ y in U, ⟪c y, F y⟫ * φ y)
    (hv : ∀ᵐ y ∂(volume.restrict U), v y = (w y + k) ^ ((β + 1) / 2))
    (hGv : ∀ᵐ y ∂(volume.restrict U), Gv y = ((β + 1) / 2 * (w y + k) ^ ((β - 1) / 2)) • F y) :
    ∫ y in U, η y ^ 2 * ‖Gv y‖ ^ 2 ≤
      energyConst lam Λ ν * ((β + 1) / 2) ^ 2 * (1 + |β|⁻¹) ^ 2 *
        ∫ y in U, (‖Dη y‖ ^ 2 + η y ^ 2) * v y ^ 2 := by
  have hE := energy_pow hU hUfin hlam hν hk hβ ha_meas ha hb_meas hc_meas hbc hw_meas hw hF_meas
    hF hη_meas hη hDη_meas hDη hφ hΦ hT
  have hw' : ∀ᵐ y ∂(volume.restrict U), 0 < w y + k :=
    ae_restrict_of_forall_mem hU fun y hy ↦ by linarith [(hw y hy).1]
  have eL : ∫ y in U, η y ^ 2 * ‖Gv y‖ ^ 2 =
      ((β + 1) / 2) ^ 2 * ∫ y in U, η y ^ 2 * (w y + k) ^ (β - 1) * ‖F y‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((hGv.and hw').mono fun y ⟨hy, hu⟩ ↦ ?_)
    have hss : (w y + k) ^ (β - 1) = (w y + k) ^ ((β - 1) / 2) * (w y + k) ^ ((β - 1) / 2) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    simp only [hy, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hu.le ((β - 1) / 2)), hss]
    rw [← sq_abs ((β + 1) / 2)]
    ring
  have eR : ∫ y in U, (‖Dη y‖ ^ 2 + η y ^ 2) * v y ^ 2 =
      ∫ y in U, (‖Dη y‖ ^ 2 + η y ^ 2) * (w y + k) ^ (β + 1) := by
    refine integral_congr_ae ((hv.and hw').mono fun y ⟨hy, hu⟩ ↦ ?_)
    dsimp only
    rw [hy, ← Real.rpow_natCast ((w y + k) ^ ((β + 1) / 2)) 2, ← Real.rpow_mul hu.le]
    congr 2
    push_cast
    ring
  rw [eL, eR]
  calc _ ≤ ((β + 1) / 2) ^ 2 * (energyConst lam Λ ν * (1 + |β|⁻¹) ^ 2 *
        ∫ y in U, (‖Dη y‖ ^ 2 + η y ^ 2) * (w y + k) ^ (β + 1)) :=
        mul_le_mul_of_nonneg_left hE (sq_nonneg _)
    _ = _ := by ring

end Div

end BasicElliptic
