/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Defs.Div
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import BasicElliptic.Common.Mollify
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Lipschitz test functions

Moser's method tests the weak identity with Lipschitz functions such as `η² ū^β` and `η²/ū`
(`η ∈ C¹_c`, `ū = w + k ≥ k > 0` Lipschitz), whose gradients exist only almost everywhere. This
file provides the toolkit.

* Pointwise calculus for `HasGradientAt` (Mathlib has the `HasFDerivAt` calculus but not the
  gradient wrappers): `hasGradientAt_add`, `hasGradientAt_sub`, `hasGradientAt_neg`,
  `hasGradientAt_add_const`, `hasGradientAt_const_mul`, `hasGradientAt_mul`,
  `hasGradientAt_comp` (chain rule with a real function differentiable at the value),
  `hasGradientAt_rpow_const`, `hasGradientAt_pow`, `hasGradientAt_log`, `hasGradientAt_inv`.
* Rademacher: `ae_hasGradientAt_of_lipschitzWith`, `ae_hasGradientAt_of_lipschitzOnWith`, with
  the bounds `norm_gradient_le_of_lipschitzWith`, `norm_le_of_hasGradientAt_of_lipschitzOnWith`.
* Products with a cutoff: `lipschitzWith_mul_of_tsupport_subset` (`η` Lipschitz with compact
  support in the open `U`, `g` Lipschitz and bounded on `U` ⇒ `η g` Lipschitz on all of `E`), its
  `C¹` form `exists_lipschitzWith_mul_of_contDiff`, and
  `hasCompactSupport_mul_of_hasCompactSupport`,
  `tsupport_mul_subset_of_tsupport_subset`; Lipschitz compositions on the range,
  `exists_lipschitzOnWith_comp`, `exists_lipschitzOnWith_rpow`, `exists_lipschitzOnWith_log`.
* **The weak identity for Lipschitz tests**, `Div.IsWeakEqOn.integral_eq_of_lipschitzWith`: if
  `IsWeakEqOn a G f F U U` with `U` open of finite measure and `a F`, `G`, `f` bounded on `U`,
  then `∫_U ⟪a F, Φ⟫ = ∫_U ⟪G, Φ⟫ + ∫_U f φ` for every Lipschitz `φ` with compact support in `U`
  and every `Φ` with `HasGradientAt φ (Φ y) y` for a.e. `y ∈ U`.
  `Div.IsWeakEqOn.integral_eq_of_lipschitzWith_gradient` is the form with `Φ = ∇φ`.

## Proof of the weak identity

Mollify: `φₙ = ρₙ ⋆ φ` with `ρₙ` normed bumps of radii `1/(n+1) < 2/(n+1)`. Then `φₙ` is smooth
with compact support in the `2/(n+1)`-neighbourhood of `tsupport φ`, so in `U` for `n` large
(`BasicElliptic.Common.Mollify`); `φₙ → φ` pointwise with `|φₙ| ≤ sup|φ| + 2K`; `φₙ` is
`K`-Lipschitz, so `‖∇φₙ‖ ≤ K`; and `∇φₙ = ρₙ ⋆ ∇φ → ∇φ = Φ` a.e. on `U`. Dominated convergence
on the finite-measure `U` passes the identity for `φₙ` to the limit.

## Provenance

The cutoff-product argument (positive distance from `tsupport η` to `Uᶜ`, via
`IsCompact.exists_cthickening_subset_open`) follows GMT-foundations (the author's own code):
* Upstream: gmt-foundations (W. M. Feldman,
  <https://github.com/willmfeldman/gmt-foundations>), path `GMTFoundations/Sobolev/Lipschitz.lean`
  (`integral_fderiv_mul_eq_neg`), tag `v0.4.0` (commit `d23e1de`).
* Changes: coordinate-free (`E` any finite-dimensional real inner product space); new statements
  and proofs.
-/

open MeasureTheory Metric Set Filter Function ContinuousLinearMap InnerProductSpace
open RealInnerProductSpace
open scoped Gradient ContDiff Topology NNReal Convolution

public section

namespace BasicElliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Pointwise calculus for `HasGradientAt` -/

section Calculus

variable [CompleteSpace E] {u v : E → ℝ} {F H : E → E} {Fy Hy : E} {y : E}

private theorem toDual_smul (c : ℝ) (F : E) : toDual ℝ E (c • F) = c • toDual ℝ E F := by
  simp

/-- Sum rule for gradients. -/
theorem hasGradientAt_add (hu : HasGradientAt u Fy y) (hv : HasGradientAt v Hy y) :
    HasGradientAt (fun x ↦ u x + v x) (Fy + Hy) y := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hu.hasFDerivAt.add hv.hasFDerivAt

/-- Difference rule for gradients. -/
theorem hasGradientAt_sub (hu : HasGradientAt u Fy y) (hv : HasGradientAt v Hy y) :
    HasGradientAt (fun x ↦ u x - v x) (Fy - Hy) y := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hu.hasFDerivAt.sub hv.hasFDerivAt

/-- Negation rule for gradients. -/
theorem hasGradientAt_neg (hu : HasGradientAt u Fy y) :
    HasGradientAt (fun x ↦ -u x) (-Fy) y := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact hu.hasFDerivAt.neg

/-- Adding a constant does not change the gradient. -/
theorem hasGradientAt_add_const (hu : HasGradientAt u Fy y) (c : ℝ) :
    HasGradientAt (fun x ↦ u x + c) Fy y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hu.hasFDerivAt.add_const c

/-- Constant multiples. -/
theorem hasGradientAt_const_mul (hu : HasGradientAt u Fy y) (c : ℝ) :
    HasGradientAt (fun x ↦ c * u x) (c • Fy) y := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_smul]
  exact hu.hasFDerivAt.const_mul c

/-- Product rule for gradients: `∇(u v) = u ∇v + v ∇u`. -/
theorem hasGradientAt_mul (hu : HasGradientAt u Fy y) (hv : HasGradientAt v Hy y) :
    HasGradientAt (fun x ↦ u x * v x) (u y • Hy + v y • Fy) y := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, toDual_smul, toDual_smul]
  exact hu.hasFDerivAt.mul hv.hasFDerivAt

/-- Chain rule: if `u` has gradient `Fy` at `y` and `g : ℝ → ℝ` has derivative `g'` at `u y`,
then `g ∘ u` has gradient `g' • Fy` at `y`. -/
theorem hasGradientAt_comp {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' (u y))
    (hu : HasGradientAt u Fy y) : HasGradientAt (fun x ↦ g (u x)) (g' • Fy) y := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_smul]
  exact hg.comp_hasFDerivAt y hu.hasFDerivAt

/-- Real powers of a positive function: `∇(u^p) = p u^{p-1} ∇u` where `u > 0`. -/
theorem hasGradientAt_rpow_const (hu : HasGradientAt u Fy y) (hpos : 0 < u y) (p : ℝ) :
    HasGradientAt (fun x ↦ u x ^ p) ((p * u y ^ (p - 1)) • Fy) y :=
  hasGradientAt_comp (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')) hu

/-- Natural powers: `∇(u^n) = n u^{n-1} ∇u`. -/
theorem hasGradientAt_pow (hu : HasGradientAt u Fy y) (n : ℕ) :
    HasGradientAt (fun x ↦ u x ^ n) (((n : ℝ) * u y ^ (n - 1)) • Fy) y :=
  hasGradientAt_comp (hasDerivAt_pow n (u y)) hu

/-- Logarithm of a nonvanishing function: `∇(log u) = u⁻¹ ∇u`. -/
theorem hasGradientAt_log (hu : HasGradientAt u Fy y) (hne : u y ≠ 0) :
    HasGradientAt (fun x ↦ Real.log (u x)) ((u y)⁻¹ • Fy) y :=
  hasGradientAt_comp (Real.hasDerivAt_log hne) hu

/-- Reciprocal of a nonvanishing function: `∇(u⁻¹) = -(u²)⁻¹ ∇u`. -/
theorem hasGradientAt_inv (hu : HasGradientAt u Fy y) (hne : u y ≠ 0) :
    HasGradientAt (fun x ↦ (u x)⁻¹) (-(u y ^ 2)⁻¹ • Fy) y :=
  hasGradientAt_comp (hasDerivAt_inv hne) hu

/-- `‖∇φ‖ ≤ K` everywhere for `φ` `K`-Lipschitz. -/
theorem norm_gradient_le_of_lipschitzWith {φ : E → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (y : E) : ‖∇ φ y‖ ≤ K := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hφ

/-- If `φ` is `K`-Lipschitz on a neighbourhood `s` of `y` and has gradient `Fy` at `y`, then
`‖Fy‖ ≤ K`. -/
theorem norm_le_of_hasGradientAt_of_lipschitzOnWith {φ : E → ℝ} {K : ℝ≥0} {s : Set E} {y Fy : E}
    (hs : s ∈ 𝓝 y) (hφ : LipschitzOnWith K φ s) (h : HasGradientAt φ Fy y) : ‖Fy‖ ≤ K := by
  rw [← h.gradient, gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitzOn ℝ hs hφ

end Calculus

/-! ### Rademacher's theorem in gradient form -/

section Rademacher

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {φ : E → ℝ} {K : ℝ≥0}

/-- The gradient `∇φ` of any real function is (Borel) measurable. -/
theorem measurable_gradient (φ : E → ℝ) : Measurable (∇ φ) :=
  (toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ φ)

/-- **Rademacher's theorem**, gradient form: a Lipschitz function has gradient `∇φ y` at almost
every `y`. -/
theorem ae_hasGradientAt_of_lipschitzWith (hφ : LipschitzWith K φ) :
    ∀ᵐ y ∂μ, HasGradientAt φ (∇ φ y) y := by
  filter_upwards [hφ.ae_differentiableAt (μ := μ)] with y hy
  exact hy.hasGradientAt

/-- **Rademacher's theorem**, gradient form, on an open set: a function Lipschitz on the open
`U` has gradient `∇φ y` at almost every `y ∈ U`. -/
theorem ae_hasGradientAt_of_lipschitzOnWith {U : Set E} (hU : IsOpen U)
    (hφ : LipschitzOnWith K φ U) : ∀ᵐ y ∂(μ.restrict U), HasGradientAt φ (∇ φ y) y := by
  filter_upwards [hφ.ae_differentiableWithinAt (μ := μ) hU.measurableSet,
    ae_restrict_mem hU.measurableSet] with y hy hyU
  exact (hy.differentiableAt (hU.mem_nhds hyU)).hasGradientAt

end Rademacher

/-! ### Products with a cutoff -/

section Product

variable {U : Set E} {η g : E → ℝ}

omit [InnerProductSpace ℝ E] in
/-- **Lipschitz cutoff products.** If `η` is `Kη`-Lipschitz with compact support in the open
set `U`, and `g` is Lipschitz and bounded on `U`, then `η g` is Lipschitz on all of `E`.

Both points in `U`: the product rule. One point in `tsupport η` and the other outside `U`: their
distance is at least `δ > 0`, the distance from `tsupport η` to `Uᶜ`. Otherwise both values
vanish. -/
theorem lipschitzWith_mul_of_tsupport_subset (hU : IsOpen U) {Kη Kg : ℝ≥0} {M : ℝ}
    (hη : LipschitzWith Kη η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U)
    (hg : LipschitzOnWith Kg g U) (hgM : ∀ y ∈ U, |g y| ≤ M) :
    ∃ K, LipschitzWith K (fun y ↦ η y * g y) := by
  obtain ⟨δ, hδ, hδU⟩ := hηc.isCompact.exists_cthickening_subset_open hU hηU
  obtain ⟨Mη, hMη⟩ := hηc.exists_bound_of_continuous hη.continuous
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  set M' := max M 0
  set C : ℝ := Mη * Kg + M' * Kη + Mη * M' / δ
  have hC0 : 0 ≤ C := by positivity
  have hzero : ∀ y, y ∉ tsupport η → η y * g y = 0 := fun y hy ↦ by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  -- the estimate when the first point lies in `tsupport η`
  have key : ∀ x y, x ∈ tsupport η → |η x * g x - η y * g y| ≤ C * dist x y := by
    intro x y hx
    have hxU : x ∈ U := hηU hx
    by_cases hyU : y ∈ U
    · have h1 : |η x| ≤ Mη := by simpa using hMη x
      have h2 : |g x - g y| ≤ Kg * dist x y := by
        simpa [Real.dist_eq] using hg.dist_le_mul x hxU y hyU
      have h3 : |g y| ≤ M' := (hgM y hyU).trans (le_max_left _ _)
      have h4 : |η x - η y| ≤ Kη * dist x y := by
        simpa [Real.dist_eq] using hη.dist_le_mul x y
      calc |η x * g x - η y * g y| = |η x * (g x - g y) + g y * (η x - η y)| := by ring_nf
        _ ≤ |η x| * |g x - g y| + |g y| * |η x - η y| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ Mη * (Kg * dist x y) + M' * (Kη * dist x y) := by gcongr
        _ ≤ C * dist x y := by
          have : 0 ≤ Mη * M' / δ * dist x y := by positivity
          nlinarith
    · have hdist : δ ≤ dist x y := by
        by_contra hlt
        exact hyU (hδU (thickening_subset_cthickening _ _
          (mem_thickening_iff.2 ⟨x, hx, by rw [dist_comm]; exact not_le.1 hlt⟩)))
      have hy0 : η y * g y = 0 := hzero y fun h ↦ hyU (hηU h)
      rw [hy0, sub_zero, abs_mul]
      have h1 : |η x| ≤ Mη := by simpa using hMη x
      have h3 : |g x| ≤ M' := (hgM x hxU).trans (le_max_left _ _)
      calc |η x| * |g x| ≤ Mη * M' := by gcongr
        _ = Mη * M' / δ * δ := by field_simp
        _ ≤ Mη * M' / δ * dist x y := by gcongr
        _ ≤ C * dist x y := by
          have : 0 ≤ (Mη * Kg + M' * Kη) * dist x y := by positivity
          nlinarith
  refine ⟨⟨C, hC0⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq]
  change |η x * g x - η y * g y| ≤ C * dist x y
  by_cases hx : x ∈ tsupport η
  · exact key x y hx
  by_cases hy : y ∈ tsupport η
  · rw [abs_sub_comm, dist_comm]; exact key y x hy
  rw [hzero x hx, hzero y hy, sub_self, abs_zero]
  positivity

/-- `C¹` form of `lipschitzWith_mul_of_tsupport_subset`. -/
theorem exists_lipschitzWith_mul_of_contDiff (hU : IsOpen U) {Kg : ℝ≥0} {M : ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U)
    (hg : LipschitzOnWith Kg g U) (hgM : ∀ y ∈ U, |g y| ≤ M) :
    ∃ K, LipschitzWith K (fun y ↦ η y * g y) := by
  obtain ⟨Kη, hKη⟩ := hη.lipschitzWith_of_hasCompactSupport hηc one_ne_zero
  exact lipschitzWith_mul_of_tsupport_subset hU hKη hηc hηU hg hgM

omit [InnerProductSpace ℝ E] in
/-- A product with a compactly supported cutoff is compactly supported. -/
theorem hasCompactSupport_mul_of_hasCompactSupport (hηc : HasCompactSupport η) (g : E → ℝ) :
    HasCompactSupport (fun y ↦ η y * g y) :=
  hηc.mul_right

omit [InnerProductSpace ℝ E] in
/-- The support of a product with a cutoff lies in the support of the cutoff. -/
theorem tsupport_mul_subset_of_tsupport_subset (hηU : tsupport η ⊆ U) (g : E → ℝ) :
    tsupport (fun y ↦ η y * g y) ⊆ U :=
  tsupport_mul_subset_left.trans hηU

omit [InnerProductSpace ℝ E] in
/-- **Composition on the range.** If `u` is Lipschitz on `U` with values in `[k, M]` and `g` is
`C¹` on `[k, M]`, then `g ∘ u` is Lipschitz on `U`. -/
theorem exists_lipschitzOnWith_comp {u : E → ℝ} {Ku : ℝ≥0} (hu : LipschitzOnWith Ku u U)
    {k M : ℝ} (hkM : ∀ y ∈ U, u y ∈ Icc k M) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc k M)) :
    ∃ K, LipschitzOnWith K (fun y ↦ g (u y)) U := by
  obtain ⟨Kg, hKg⟩ := hg.exists_lipschitzOnWith one_ne_zero (convex_Icc k M) isCompact_Icc
  exact ⟨Kg * Ku, hKg.comp hu hkM⟩

omit [InnerProductSpace ℝ E] in
/-- Real powers of a function Lipschitz on `U` with values in `[k, M]`, `k > 0`, are Lipschitz
on `U`. -/
theorem exists_lipschitzOnWith_rpow {u : E → ℝ} {Ku : ℝ≥0} (hu : LipschitzOnWith Ku u U)
    {k M : ℝ} (hk : 0 < k) (hkM : ∀ y ∈ U, u y ∈ Icc k M) (p : ℝ) :
    ∃ K, LipschitzOnWith K (fun y ↦ u y ^ p) U :=
  exists_lipschitzOnWith_comp hu hkM fun _ ht ↦
    (Real.contDiffAt_rpow_const_of_ne (hk.trans_le ht.1).ne').contDiffWithinAt

omit [InnerProductSpace ℝ E] in
/-- The logarithm of a function Lipschitz on `U` with values in `[k, M]`, `k > 0`, is Lipschitz
on `U`. -/
theorem exists_lipschitzOnWith_log {u : E → ℝ} {Ku : ℝ≥0} (hu : LipschitzOnWith Ku u U)
    {k M : ℝ} (hk : 0 < k) (hkM : ∀ y ∈ U, u y ∈ Icc k M) :
    ∃ K, LipschitzOnWith K (fun y ↦ Real.log (u y)) U :=
  exists_lipschitzOnWith_comp hu hkM <| Real.contDiffOn_log.mono fun _ ht ↦
    (hk.trans_le ht.1).ne'

end Product

/-! ### The weak identity for Lipschitz tests -/

namespace Div

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The standard mollifier radii `1/(n+1) < 2/(n+1)`. -/
private noncomputable def stdBump (n : ℕ) : ContDiffBump (0 : E) where
  rIn := 1 / (n + 1)
  rOut := 2 * (1 / (n + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tendsto_stdBump_rOut :
    Tendsto (fun n ↦ (stdBump (E := E) n).rOut) atTop (𝓝 0) := by
  simpa [stdBump] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem stdBump_rOut_le (n : ℕ) : (stdBump (E := E) n).rOut ≤ 2 := by
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  simp only [stdBump]
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_eq_toDual_symm (φ : E → ℝ) (y : E) :
    ∇ φ y = (toDual ℝ E).symm (fderiv ℝ φ y) := by
  rw [← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]

/-- Dominated convergence for `∫_U ⟪A, Ψₙ⟫` with `A` bounded on `U` and `Ψₙ` uniformly
bounded. -/
private theorem tendsto_setIntegral_inner {U : Set E} (hU : MeasurableSet U)
    [IsFiniteMeasure (volume.restrict U)] {A : E → E}
    (hA : AEStronglyMeasurable A (volume.restrict U)) {M : ℝ} (hAM : ∀ y ∈ U, ‖A y‖ ≤ M)
    {Ψ : ℕ → E → E} {Ψ₀ : E → E} (hΨm : ∀ n, AEStronglyMeasurable (Ψ n) (volume.restrict U))
    {K : ℝ} (hΨK : ∀ n y, ‖Ψ n y‖ ≤ K)
    (hlim : ∀ᵐ y ∂(volume.restrict U), Tendsto (fun n ↦ Ψ n y) atTop (𝓝 (Ψ₀ y))) :
    Tendsto (fun n ↦ ∫ y in U, ⟪A y, Ψ n y⟫) atTop (𝓝 (∫ y in U, ⟪A y, Ψ₀ y⟫)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M * K) (fun n ↦ hA.inner (hΨm n))
    (integrable_const _) (fun n ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem hU] with y hy
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hAM y hy) (hΨK n y) (norm_nonneg _) ((norm_nonneg _).trans (hAM y hy)))
  · filter_upwards [hlim] with y hy
    exact tendsto_const_nhds.inner hy

/-- **The weak identity for Lipschitz tests.** Let `U` be open with finite measure and
`IsWeakEqOn a G f F U U`, with `a F`, `G`, `f` measurable and bounded on `U`. Then for every
Lipschitz `φ` with compact support in `U` and every field `Φ` with `HasGradientAt φ (Φ y) y` for
a.e. `y ∈ U`,
`∫_U ⟪a F, Φ⟫ = ∫_U ⟪G, Φ⟫ + ∫_U f φ`. -/
theorem IsWeakEqOn.integral_eq_of_lipschitzWith {U : Set E} (hU : IsOpen U)
    (hUf : volume U < ⊤) {a : E → E →L[ℝ] E} {G F : E → E} {f : E → ℝ}
    (h : IsWeakEqOn a G f F U U)
    (ha : AEStronglyMeasurable a (volume.restrict U))
    (hF : AEStronglyMeasurable F (volume.restrict U))
    (hG : AEStronglyMeasurable G (volume.restrict U))
    (hf : AEStronglyMeasurable f (volume.restrict U)) {M₁ M₂ M₃ : ℝ}
    (haF : ∀ y ∈ U, ‖a y (F y)‖ ≤ M₁) (hGM : ∀ y ∈ U, ‖G y‖ ≤ M₂) (hfM : ∀ y ∈ U, |f y| ≤ M₃)
    {φ : E → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) {Φ : E → E}
    (hΦ : ∀ᵐ y ∂(volume.restrict U), HasGradientAt φ (Φ y) y) :
    ∫ y in U, ⟪a y (F y), Φ y⟫ = (∫ y in U, ⟪G y, Φ y⟫) + ∫ y in U, f y * φ y := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUf.ne
  -- the mollified tests
  set φn : ℕ → E → ℝ := fun n ↦ (stdBump (E := E) n).normed volume ⋆[lsmul ℝ ℝ, volume] φ with hφn
  -- they are admissible for `n` large
  obtain ⟨δ, hδ, hδU⟩ := hφc.isCompact.exists_cthickening_subset_open hU hφU
  have htest : ∀ᶠ n in atTop, IsTestFn U (φn n) := by
    filter_upwards [(tendsto_stdBump_rOut (E := E)).eventually (gt_mem_nhds hδ)] with n hn
    refine ⟨(contDiff_normed_convolution (stdBump n) hφ.continuous.locallyIntegrable).of_le
      (by exact_mod_cast le_top), hasCompactSupport_normed_convolution (stdBump n) hφc, ?_⟩
    exact (tsupport_normed_convolution_subset (stdBump n) φ).trans
      ((cthickening_mono hn.le _).trans hδU)
  -- uniform gradient bound
  have hgradK : ∀ n y, ‖∇ (φn n) y‖ ≤ K := fun n ↦
    norm_gradient_le_of_lipschitzWith (lipschitzWith_normed_convolution (stdBump n) hφ)
  -- a.e. convergence of the gradients
  have hgradlim : ∀ᵐ y ∂(volume.restrict U), Tendsto (fun n ↦ ∇ (φn n) y) atTop (𝓝 (Φ y)) := by
    filter_upwards [ae_restrict_of_ae (ae_tendsto_fderiv_normed_convolution (μ := volume)
      (C := 2) tendsto_stdBump_rOut (Eventually.of_forall fun n ↦ le_rfl) hφ), hΦ] with y hy hΦy
    rw [← hΦy.gradient, gradient_eq_toDual_symm]
    simp_rw [gradient_eq_toDual_symm]
    exact ((toDual ℝ E).symm.continuous.tendsto _).comp hy
  have hgradm : ∀ n, AEStronglyMeasurable (∇ (φn n)) (volume.restrict U) := fun n ↦
    (measurable_gradient _).aestronglyMeasurable
  have haFm : AEStronglyMeasurable (fun y ↦ a y (F y)) (volume.restrict U) :=
    (ContinuousLinearMap.apply ℝ E).aestronglyMeasurable_comp₂ hF ha
  -- the three terms converge
  have hL := tendsto_setIntegral_inner hU.measurableSet haFm haF hgradm hgradK hgradlim
  have hR1 := tendsto_setIntegral_inner hU.measurableSet hG hGM hgradm hgradK hgradlim
  obtain ⟨Mφ, hMφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hR2 : Tendsto (fun n ↦ ∫ y in U, f y * φn n y) atTop (𝓝 (∫ y in U, f y * φ y)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M₃ * (Mφ + K * 2))
      (fun n ↦ hf.mul (contDiff_normed_convolution (μ := volume) (stdBump n)
        hφ.continuous.locallyIntegrable).continuous.aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ?_) (Eventually.of_forall fun y ↦ ?_)
    · filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
      have h1 : |φn n y| ≤ Mφ + K * 2 := by
        have hd := dist_normed_convolution_le_of_lipschitzWith (μ := volume) (stdBump n) hφ y
        rw [Real.dist_eq] at hd
        have := hMφ y
        rw [Real.norm_eq_abs] at this
        have h2 : (K : ℝ) * (stdBump (E := E) n).rOut ≤ K * 2 :=
          mul_le_mul_of_nonneg_left (stdBump_rOut_le n) K.coe_nonneg
        have := abs_sub_abs_le_abs_sub (φn n y) (φ y)
        linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hfM y hy) h1 (abs_nonneg _) ((abs_nonneg _).trans (hfM y hy))
    · exact tendsto_const_nhds.mul
        (ContDiffBump.convolution_tendsto_right_of_continuous tendsto_stdBump_rOut
          hφ.continuous y)
  have heq : (fun n ↦ ∫ y in U, ⟪a y (F y), ∇ (φn n) y⟫) =ᶠ[atTop]
      fun n ↦ (∫ y in U, ⟪G y, ∇ (φn n) y⟫) + ∫ y in U, f y * φn n y := by
    filter_upwards [htest] with n hn
    exact h (φn n) hn
  exact tendsto_nhds_unique (hL.congr' heq) (hR1.add hR2)

/-- `Div.IsWeakEqOn.integral_eq_of_lipschitzWith` with `Φ = ∇φ` (Rademacher):
`∫_U ⟪a F, ∇φ⟫ = ∫_U ⟪G, ∇φ⟫ + ∫_U f φ` for `φ` Lipschitz with compact support in `U`. -/
theorem IsWeakEqOn.integral_eq_of_lipschitzWith_gradient {U : Set E} (hU : IsOpen U)
    (hUf : volume U < ⊤) {a : E → E →L[ℝ] E} {G F : E → E} {f : E → ℝ}
    (h : IsWeakEqOn a G f F U U)
    (ha : AEStronglyMeasurable a (volume.restrict U))
    (hF : AEStronglyMeasurable F (volume.restrict U))
    (hG : AEStronglyMeasurable G (volume.restrict U))
    (hf : AEStronglyMeasurable f (volume.restrict U)) {M₁ M₂ M₃ : ℝ}
    (haF : ∀ y ∈ U, ‖a y (F y)‖ ≤ M₁) (hGM : ∀ y ∈ U, ‖G y‖ ≤ M₂) (hfM : ∀ y ∈ U, |f y| ≤ M₃)
    {φ : E → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    ∫ y in U, ⟪a y (F y), ∇ φ y⟫ = (∫ y in U, ⟪G y, ∇ φ y⟫) + ∫ y in U, f y * φ y :=
  h.integral_eq_of_lipschitzWith hU hUf ha hF hG hf haF hGM hfM hφ hφc hφU
    (ae_restrict_of_ae (ae_hasGradientAt_of_lipschitzWith hφ))

end Div

end BasicElliptic
