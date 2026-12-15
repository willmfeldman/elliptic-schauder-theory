/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.EMetricSpace.Lipschitz
import BasicElliptic.Common.Mollify
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Sobolev inequality for compactly supported Lipschitz functions

* `BasicElliptic.HasSobolevIneq E χ CS`: for every compactly supported Lipschitz `g` with a.e.
  gradient `G`, `(∫ |g|^{2χ})^{1/χ} ≤ CS |tsupport g|^{1/d} ∫ ‖G‖²`, `d = finrank ℝ E`; that is,
  `‖g‖_{L^{2χ}} ≤ CS^{1/2} |tsupport g|^{1/(2d)} ‖∇g‖_{L²}`.
* `BasicElliptic.hasSobolevIneq`: for `d ≥ 2` it holds with `χ = d/(d−1)` (Gagliardo–Nirenberg–
  Sobolev with `p = 2d/(d+1)`, `p* = 2d/(d−1)`, Hölder on the support, and mollification).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Function ContinuousLinearMap Module
open scoped Convolution Topology NNReal ENNReal

namespace BasicElliptic

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Sobolev inequality with exponent `2χ` and constant `CS`, for compactly supported Lipschitz
functions with an a.e. gradient `G`: `(∫ |g|^{2χ})^{1/χ} ≤ CS |tsupport g|^{1/d} ∫ ‖G‖²`. -/
def HasSobolevIneq (χ CS : ℝ) : Prop :=
  ∀ (g : E → ℝ) (G : E → E) (K : NNReal), LipschitzWith K g → HasCompactSupport g →
    (∀ᵐ y, HasGradientAt g (G y) y) →
    (∫ y, |g y| ^ (2 * χ)) ^ (1 / χ) ≤
      CS * (volume (tsupport g)).toReal ^ (1 / (Module.finrank ℝ E : ℝ)) * ∫ y, ‖G y‖ ^ 2

/-! ### Gagliardo–Nirenberg–Sobolev for Lipschitz functions -/

section Lipschitz

variable {E}

/-- The mollifier radii `1/(n+1) < 2/(n+1)`. -/
private def sobBump (n : ℕ) : ContDiffBump (0 : E) where
  rIn := 1 / (n + 1)
  rOut := 2 * (1 / (n + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tendsto_sobBump_rOut :
    Tendsto (fun n ↦ (sobBump (E := E) n).rOut) atTop (𝓝 0) := by
  simpa [sobBump] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem sobBump_rOut_le (n : ℕ) : (sobBump (E := E) n).rOut ≤ 2 := by
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  simp only [sobBump]
  linarith

/-- Dominated convergence for `∫⁻ ‖fₙ‖ₑ^q`, `q > 0`, with `fₙ` uniformly bounded and supported in a
fixed compact set. -/
private theorem tendsto_lintegral_enorm_rpow {F : Type*} [NormedAddCommGroup F]
    {f : ℕ → E → F} {f₀ : E → F} {S : Set E} (hS : IsCompact S) {M q : ℝ} (hq : 0 < q)
    (hm : ∀ n, AEStronglyMeasurable (f n) volume) (hb : ∀ n y, ‖f n y‖ ≤ M)
    (hsupp : ∀ n, support (f n) ⊆ S)
    (hlim : ∀ᵐ y, Tendsto (fun n ↦ f n y) atTop (𝓝 (f₀ y))) :
    Tendsto (fun n ↦ ∫⁻ y, ‖f n y‖ₑ ^ q) atTop (𝓝 (∫⁻ y, ‖f₀ y‖ₑ ^ q)) := by
  refine tendsto_lintegral_of_dominated_convergence' (S.indicator fun _ ↦ ENNReal.ofReal M ^ q)
    (fun n ↦ (hm n).eNorm.pow_const q) (fun n ↦ Eventually.of_forall fun y ↦ ?_) ?_ ?_
  · by_cases hy : y ∈ S
    · change ‖f n y‖ₑ ^ q ≤ _
      rw [indicator_of_mem hy, ← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hb n y)) hq.le
    · have : f n y = 0 := notMem_support.1 fun h ↦ hy (hsupp n h)
      simp [this, ENNReal.zero_rpow_of_pos hq]
  · rw [lintegral_indicator_const hS.measurableSet]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
      hS.measure_lt_top.ne
  · filter_upwards [hlim] with y hy
    exact ((ENNReal.continuous_rpow_const.tendsto _).comp
      ((continuous_eNorm.tendsto _).comp hy))

/-- **Gagliardo–Nirenberg–Sobolev inequality for Lipschitz functions** with compact support,
obtained from Mathlib's `C¹` version by mollification. -/
private theorem eLpNorm_le_eLpNorm_fderiv_of_lipschitzWith {g : E → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hgc : HasCompactSupport g) {p p' : ℝ≥0} (hp : 1 ≤ p)
    (hp'0 : 0 < p') (hn : 0 < finrank ℝ E) (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    eLpNorm g p' volume ≤
      eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E) p *
        eLpNorm (fderiv ℝ g) p volume := by
  set gn : ℕ → E → ℝ := fun n ↦ (sobBump n).normed volume ⋆[lsmul ℝ ℝ, volume] g with hgn
  set S := cthickening 2 (tsupport g) with hS_def
  have hS : IsCompact S := hgc.isCompact.cthickening
  have htsupp : ∀ n, tsupport (gn n) ⊆ S := fun n ↦
    (tsupport_normed_convolution_subset _ g).trans (cthickening_mono (sobBump_rOut_le n) _)
  have hC1 : ∀ n, ContDiff ℝ 1 (gn n) := fun n ↦
    (contDiff_normed_convolution (μ := volume) (sobBump n)
      hg.continuous.locallyIntegrable).of_le (by exact_mod_cast le_top)
  have hGNS : ∀ n, eLpNorm (gn n) p' volume ≤
      eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E) p *
        eLpNorm (fderiv ℝ (gn n)) p volume := fun n ↦
    eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume (hC1 n)
      (hasCompactSupport_normed_convolution _ hgc) hp hn hp'
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hpR : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le one_pos hp)
  have hp'R : (0 : ℝ) < p' := by exact_mod_cast hp'0
  -- the left side converges
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hL : Tendsto (fun n ↦ ∫⁻ y, ‖gn n y‖ₑ ^ (p' : ℝ)) atTop
      (𝓝 (∫⁻ y, ‖g y‖ₑ ^ (p' : ℝ))) := by
    refine tendsto_lintegral_enorm_rpow hS (M := M + K * 2) hp'R
      (fun n ↦ (hC1 n).continuous.aestronglyMeasurable) (fun n y ↦ ?_)
      (fun n ↦ (subset_tsupport _).trans (htsupp n)) (Eventually.of_forall fun y ↦
        ContDiffBump.convolution_tendsto_right_of_continuous tendsto_sobBump_rOut
          hg.continuous y)
    have hd := dist_normed_convolution_le_of_lipschitzWith (μ := volume) (sobBump n) hg y
    rw [Real.dist_eq] at hd
    have h1 := hM y
    have h2 : (K : ℝ) * (sobBump (E := E) n).rOut ≤ K * 2 :=
      mul_le_mul_of_nonneg_left (sobBump_rOut_le n) K.coe_nonneg
    rw [Real.norm_eq_abs] at h1 ⊢
    have := abs_sub_abs_le_abs_sub (gn n y) (g y)
    linarith
  -- the right side converges
  have hR : Tendsto (fun n ↦ ∫⁻ y, ‖fderiv ℝ (gn n) y‖ₑ ^ (p : ℝ)) atTop
      (𝓝 (∫⁻ y, ‖fderiv ℝ g y‖ₑ ^ (p : ℝ))) :=
    tendsto_lintegral_enorm_rpow hS (M := K) hpR
      (fun n ↦ (measurable_fderiv ℝ _).aestronglyMeasurable)
      (fun n y ↦ norm_fderiv_le_of_lipschitz ℝ
        (lipschitzWith_normed_convolution (μ := volume) (sobBump n) hg))
      (fun n ↦ (support_fderiv_subset ℝ).trans (htsupp n))
      (ae_tendsto_fderiv_normed_convolution (C := 2) tendsto_sobBump_rOut
        (Eventually.of_forall fun n ↦ le_rfl) hg)
  have hL' := (ENNReal.continuous_rpow_const (y := 1 / (p' : ℝ))).tendsto _ |>.comp hL
  have hR' := ENNReal.Tendsto.const_mul
    ((ENNReal.continuous_rpow_const (y := 1 / (p : ℝ))).tendsto _ |>.comp hR)
    (Or.inr (ENNReal.coe_ne_top (r := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E) p)))
  rw [eLpNorm_nnreal_eq_lintegral hp'0.ne' hg.continuous.aestronglyMeasurable,
    eLpNorm_nnreal_eq_lintegral hp0 (measurable_fderiv ℝ g).aestronglyMeasurable]
  refine le_of_tendsto_of_tendsto' hL' hR' fun n ↦ ?_
  have := hGNS n
  rwa [eLpNorm_nnreal_eq_lintegral hp'0.ne' (hC1 n).continuous.aestronglyMeasurable,
    eLpNorm_nnreal_eq_lintegral hp0 (measurable_fderiv ℝ _).aestronglyMeasurable] at this

end Lipschitz

/-- **Sobolev inequality**, `d = finrank ℝ E ≥ 2`, exponent `χ = d / (d − 1)`. -/
theorem hasSobolevIneq (hd : 2 ≤ Module.finrank ℝ E) :
    ∃ CS : ℝ, 0 < CS ∧
      HasSobolevIneq E ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) CS := by
  set d := finrank ℝ E with hd_def
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  set p : ℝ≥0 := ⟨2 * d / (d + 1), by positivity⟩ with hp_def
  set p' : ℝ≥0 := ⟨2 * d / (d - 1), div_nonneg (by positivity) hd1.le⟩ with hp'_def
  have hpR : (p : ℝ) = 2 * d / (d + 1) := rfl
  have hp'R : (p' : ℝ) = 2 * d / (d - 1) := rfl
  have hp1 : 1 ≤ p := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, hpR, le_div_iff₀ (by positivity)]; linarith
  have hp2 : (p : ℝ) ≤ 2 := by rw [hpR, div_le_iff₀ (by positivity)]; linarith
  have hp'0 : 0 < p' := by rw [← NNReal.coe_pos, hp'R]; exact div_pos (by positivity) hd1
  have hn : 0 < d := by omega
  have hp' : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (d : ℝ)⁻¹ := by
    rw [hpR, hp'R]; field_simp; ring
  set C := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E) p with hC_def
  refine ⟨(C : ℝ) ^ 2 + 1, by positivity, ?_⟩
  intro g G K hg hgc hG
  set S := tsupport g with hS_def
  have hVS : volume S ≠ ⊤ := hgc.measure_lt_top.ne
  -- Gagliardo–Nirenberg–Sobolev
  have h1 := eLpNorm_le_eLpNorm_fderiv_of_lipschitzWith hg hgc hp1 hp'0 hn hp'
  -- Hölder on the support
  have hDm : AEStronglyMeasurable (fderiv ℝ g) volume :=
    (measurable_fderiv ℝ g).aestronglyMeasurable
  have h2 : eLpNorm (fderiv ℝ g) p volume ≤
      eLpNorm (fderiv ℝ g) 2 volume * volume S ^ (1 / (2 * (d : ℝ))) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hDm (support_fderiv_subset ℝ),
      ← eLpNorm_restrict_eq_of_support_subset (p := 2) hDm (support_fderiv_subset ℝ)]
    have hp2' : ((p : ℝ≥0∞)) ≤ 2 := by
      rw [← ENNReal.coe_ofNat, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; simpa using hp2
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict S) hp2' hDm.restrict
    rw [Measure.restrict_apply_univ] at this
    convert this using 3
    simp only [ENNReal.coe_toReal, ENNReal.toReal_ofNat, hpR]
    field_simp
    ring
  have h3 : eLpNorm g p' volume ≤
      C * (eLpNorm (fderiv ℝ g) 2 volume * volume S ^ (1 / (2 * (d : ℝ)))) :=
    h1.trans (by gcongr)
  -- conversion to real integrals
  have hgL : MemLp g p' volume := hg.continuous.memLp_of_hasCompactSupport hgc
  have hDL : MemLp (fderiv ℝ g) 2 volume :=
    (hgc.fderiv (𝕜 := ℝ)).memLp_of_bound hDm K
      (Eventually.of_forall fun y ↦ norm_fderiv_le_of_lipschitz ℝ hg)
  have hfin : C * (eLpNorm (fderiv ℝ g) 2 volume * volume S ^ (1 / (2 * (d : ℝ)))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hDL.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hVS))
  have h4 := ENNReal.toReal_mono hfin h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
    hgL.eLpNorm_eq_integral_rpow_norm (by simp [hp'0.ne']) ENNReal.coe_ne_top,
    hDL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at h4
  set A := ∫ y, |g y| ^ (2 * ((d : ℝ) / ((d : ℝ) - 1))) with hA_def
  set B := ∫ y, ‖fderiv ℝ g y‖ ^ 2 with hB_def
  set V := (volume S).toReal with hV_def
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ by positivity
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ by positivity
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hpA : ∫ y, ‖g y‖ ^ ((p' : ℝ≥0∞)).toReal = A := by
    simp only [ENNReal.coe_toReal, hp'R, Real.norm_eq_abs, hA_def]
    congr 1; funext y; congr 1; ring
  have hpB : ∫ y, ‖fderiv ℝ g y‖ ^ (2 : ℝ≥0∞).toReal = B := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, hB_def]
  rw [hpA, hpB, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    at h4
  -- the gradient
  have hGB : ∫ y, ‖G y‖ ^ 2 = B := by
    refine integral_congr_ae ?_
    filter_upwards [hG] with y hy
    rw [← hy.gradient, gradient, LinearIsometryEquiv.norm_map]
  rw [hGB]
  -- squaring
  have ha : (A ^ (((p' : ℝ≥0∞)).toReal)⁻¹) ^ 2 = A ^ (1 / ((d : ℝ) / ((d : ℝ) - 1))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0, ENNReal.coe_toReal, hp'R]
    congr 1
    field_simp
    push_cast
    ring
  have hb : (B ^ ((2 : ℝ≥0∞).toReal)⁻¹) ^ 2 = B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
  have hw : (V ^ (1 / (2 * (d : ℝ)))) ^ 2 = V ^ (1 / (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV0]
    congr 1
    field_simp
    push_cast
    ring
  rw [← ha]
  calc (A ^ (((p' : ℝ≥0∞)).toReal)⁻¹) ^ 2
      ≤ ((C : ℝ) * ((B ^ ((2 : ℝ≥0∞).toReal)⁻¹) * V ^ (1 / (2 * (d : ℝ))))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h4 2
    _ = (C : ℝ) ^ 2 * V ^ (1 / (d : ℝ)) * B := by rw [mul_pow, mul_pow, hb, hw]; ring
    _ ≤ ((C : ℝ) ^ 2 + 1) * V ^ (1 / (d : ℝ)) * B := by
        gcongr
        linarith

end BasicElliptic
