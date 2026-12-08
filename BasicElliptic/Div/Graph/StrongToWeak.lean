/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Div.Boundary.StrongToWeak
public import BasicElliptic.Div.Graph.Flatten
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Strong Dirichlet solutions above a `C¹` graph are weak solutions

Let `S = supergraph e γ` (`γ ∈ C¹` with `‖Dγ‖ ≤ L`), `T = closure S ∩ ball x r`,
`Ω = S ∩ ball x r`.

* `Div.setIntegral_graph_inner_gradient_eq`: the core identity. If `V ∈ C¹(Ω)` agrees on `Ω` with
  `Vb`, `Vb` is continuous on `T`, `-div V = g` in `Ω` with `g` integrable on `closure S ∩ K` for
  compact `K ⊆ ball x r`, then `∫_T ⟪Vb, ∇φ⟫ = ∫_T g φ` for every `φ ∈ C¹_c(ball x r)` vanishing on
  the graph.
* `Div.isGraphDirichletSolOn_of_strong`: `w ∈ C¹(T) ∩ C²(Ω)` with
  `-div (a ∇w - G) = f` in `Ω` and `w = g` on the graph is a weak Dirichlet solution
  (`Div.IsGraphDirichletSolOn e γ a G f g x r w`).
* `Div.isGraphDirichletSolOn_one_of_harmonic`: the harmonic case `a = 1`, `G = 0`, `f = 0`, via
  `divergence_gradient_eq_laplacian` (`div ∇w = Δw` for `w ∈ C²`).

## Proof

As for the half ball (`Div.setIntegral_halfBall_inner_gradient_eq`), with the height
`h = height e γ ∈ C¹` in place of `⟪·, ν⟫`: with the smooth transition `s` and
`χ_ε = s(h / ε - 1)`, `Ψ_ε = χ_ε φ V ∈ C¹_c(E)`, so `∫ div Ψ_ε = 0`, i.e.
`0 = ∫_Ω χ_ε (⟪Vb, ∇φ⟫ - g φ) + ∫_Ω φ s'(h/ε - 1) ε⁻¹ Dh(Vb)`. Both terms converge by dominated
convergence. The first tends to `∫_Ω (⟪Vb, ∇φ⟫ - g φ)`. The second integrand vanishes unless
`ε ≤ h ≤ 2ε`, where `|φ| ≤ Lip(φ) h ≤ 2 Lip(φ) ε` (`φ` vanishes at the foot point
`Graph.foot e γ y`, at distance `h y`), so it is bounded uniformly in `ε` on the bounded set `Ω`
and tends to `0` pointwise. Hence `∫_Ω ⟪Vb, ∇φ⟫ = ∫_Ω g φ`, and `T \ Ω` lies in the graph, a null
set (the image of `flatPart e` under the measure-preserving `Graph.unflatten`). No smoothness of
the boundary beyond `C¹` is used; `‖Dγ‖ ≤ L` only enters through unique differentiability of `T`
(continuity of `gradientWithin w T`).

## References

* [GT] D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  reprint of the 1998 edition, Classics in Mathematics, Springer, 2001, §8.1.
-/

public section

open MeasureTheory Metric Set Filter RealInnerProductSpace InnerProductSpace
open scoped Gradient Topology Laplacian

namespace BasicElliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `div ∇w = Δw` at a point where `w` is `C²`. -/
theorem divergence_gradient_eq_laplacian {w : E → ℝ} {y : E} (hw : ContDiffAt ℝ 2 w y) :
    divergence (∇ w) y = Δ w y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ w) y :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgd : DifferentiableAt ℝ (∇ w) y :=
    ((toDual ℝ E).symm.contDiff.differentiable one_ne_zero).differentiableAt.comp y hd
  set b := stdOrthonormalBasis ℝ E
  rw [divergence, LinearMap.trace_eq_sum_inner _ b,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (fun z ↦ ⟪b i, ∇ w z⟫) = fun z ↦ fderiv ℝ w z (b i) := by
    funext z; rw [real_inner_comm, gradient, toDual_symm_apply]
  have h2 : fderiv ℝ (fun z ↦ ⟪b i, ∇ w z⟫) y (b i) = ⟪b i, fderiv ℝ (∇ w) y (b i)⟫ := by
    have h := (innerSL ℝ (b i)).hasFDerivAt.comp y hgd.hasFDerivAt
    rw [show (fun z ↦ ⟪b i, ∇ w z⟫) = (innerSL ℝ (b i)) ∘ ∇ w from rfl, h.fderiv]
    simp
  have h3 : fderiv ℝ (fun z ↦ fderiv ℝ w z (b i)) y (b i) =
      fderiv ℝ (fderiv ℝ w) y (b i) (b i) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  simp only [ContinuousLinearMap.coe_coe]
  rw [← h2, h1, h3, iteratedFDeriv_two_apply]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

namespace Graph

variable {e : E} {γ : E → ℝ}

/-- The graph of a `C¹` function over `e^⊥` is a null set. -/
theorem volume_graph (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) : volume (graph e γ) = 0 := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hm : MeasurableSet (flatPart e) :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [← image_unflatten_flatPart he, measure_image_unflatten volume he hγ hm]
  exact volume_flatPart he0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `height e γ` is `C¹` when `γ` is. -/
theorem contDiff_height (hγ : ContDiff ℝ 1 γ) : ContDiff ℝ 1 (height e γ) := by
  change ContDiff ℝ 1 (fun y ↦ ⟪y, e⟫ - γ (y - ⟪y, e⟫ • e))
  exact (contDiff_id.inner ℝ contDiff_const).sub
    (hγ.comp (contDiff_id.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_const)))

end Graph

open Graph

/-- **Core identity above a graph.** Let `T = closure S ∩ ball x r`, `Ω = S ∩ ball x r` with
`S = supergraph e γ`, `γ ∈ C¹`. If `V ∈ C¹(Ω)` agrees on `Ω` with `Vb`, `Vb` is continuous on `T`,
and `-div V = g` in `Ω` with `g` integrable on `closure S ∩ K` for compact `K ⊆ ball x r`, then
`∫_T ⟪Vb, ∇φ⟫ = ∫_T g φ` for every `φ ∈ C¹_c(ball x r)` vanishing on the graph. -/
theorem Div.setIntegral_graph_inner_gradient_eq {e x : E} {r : ℝ} {γ : E → ℝ} (he : ‖e‖ = 1)
    (hγ : ContDiff ℝ 1 γ) {V Vb : E → E} {g : E → ℝ}
    (hV : ContDiffOn ℝ 1 V (supergraph e γ ∩ ball x r))
    (hVb : ContinuousOn Vb (closure (supergraph e γ) ∩ ball x r))
    (hVV : ∀ y ∈ supergraph e γ ∩ ball x r, Vb y = V y)
    (hg : ∀ K ⊆ ball x r, IsCompact K → IntegrableOn g (closure (supergraph e γ) ∩ K))
    (hdiv : ∀ y ∈ supergraph e γ ∩ ball x r, -divergence V y = g y)
    {φ : E → ℝ} (hφ : IsTestFn (ball x r) φ) (hφ0 : ∀ y ∈ graph e γ, φ y = 0) :
    ∫ y in closure (supergraph e γ) ∩ ball x r, ⟪Vb y, ∇ φ y⟫ =
      ∫ y in closure (supergraph e γ) ∩ ball x r, g y * φ y := by
  set S := supergraph e γ with hS
  set Ω := S ∩ ball x r with hΩ
  set T := closure S ∩ ball x r with hT
  set h := height e γ with hh
  have hγd : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hhc : ContDiff ℝ 1 h := contDiff_height hγ
  have hΩo : IsOpen Ω := (isOpen_supergraph hγ.continuous).inter isOpen_ball
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hΩT : Ω ⊆ T := fun y hy ↦ ⟨subset_closure hy.1, hy.2⟩
  set K := closure S ∩ tsupport φ with hK
  have hKc : IsCompact K := hφ.2.1.isCompact.inter_left isClosed_closure
  have hKT : K ⊆ T := fun y hy ↦ ⟨hy.1, hφ.2.2 hy.2⟩
  have hφ0' : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hDφ0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y = 0 := fun y hy ↦
    fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  have hoff : ∀ y ∈ Ω \ K, y ∉ tsupport φ := fun y hy hyt ↦ hy.2 ⟨subset_closure hy.1.1, hyt⟩
  have hΩfin : volume Ω < ⊤ :=
    (measure_mono (inter_subset_right.trans ball_subset_closedBall)).trans_lt
      measure_closedBall_lt_top
  set s := Real.smoothTransition with hs
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_deriv_smoothTransition'
  have hsd : ∀ t, HasDerivAt s (deriv s t) t := fun t ↦
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have hsc' : Continuous (deriv s) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hhd : ∀ y, HasFDerivAt h (fderiv ℝ h y) y := fun y ↦
    ((hhc.differentiable one_ne_zero) y).hasFDerivAt
  have hDφ : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv one_ne_zero
  have hDh : Continuous (fderiv ℝ h) := hhc.continuous_fderiv one_ne_zero
  -- bounds on the compact `K`
  obtain ⟨B₁, hB₁⟩ := hKc.exists_bound_of_continuousOn
    ((hDh.continuousOn.clm_apply hVb).mono hKT)
  set B := max B₁ 0 with hB
  obtain ⟨Cφ, hCφ⟩ := hφ.1.lipschitzWith_of_hasCompactSupport hφ.2.1 one_ne_zero
  have hφh : ∀ y, 0 ≤ h y → |φ y| ≤ Cφ * h y := fun y hy ↦ by
    have h1 := hCφ.dist_le_mul y (foot e γ y)
    rwa [hφ0 _ (foot_mem_graph he y), Real.dist_eq, sub_zero, dist_eq_norm, norm_sub_foot he,
      abs_of_nonneg hy] at h1
  -- the bulk integrand
  set P : E → ℝ := fun y ↦ fderiv ℝ φ y (Vb y) - g y * φ y with hP
  have hP1 : IntegrableOn (fun y ↦ fderiv ℝ φ y (Vb y)) Ω :=
    ((hDφ.continuousOn.clm_apply (hVb.mono hKT)).integrableOn_compact hKc).of_forall_sdiff_eq_zero
      hΩm fun y hy ↦ by simp [hDφ0 y (hoff y hy)]
  have hP2 : IntegrableOn (fun y ↦ g y * φ y) Ω :=
    ((hg _ hφ.2.2 hφ.2.1.isCompact).mul_continuousOn hφ.1.continuous.continuousOn
      hKc).of_forall_sdiff_eq_zero hΩm fun y hy ↦ by rw [hφ0' y (hoff y hy), mul_zero]
  have hPi : IntegrableOn P Ω := hP1.sub hP2
  -- the cut-off and the boundary-layer integrand
  set χ : ℝ → E → ℝ := fun ε y ↦ s (ε⁻¹ * h y - 1) with hχ
  have hχc : ∀ ε, ContDiff ℝ 1 (χ ε) := fun ε ↦ Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul hhc).sub contDiff_const)
  set Jf : ℝ → E → ℝ := fun ε y ↦ φ y * (deriv s (ε⁻¹ * h y - 1) * (ε⁻¹ * fderiv ℝ h y (Vb y)))
    with hJf
  have hχ1 : ∀ ε y, ‖χ ε y‖ ≤ 1 := fun ε y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hJ1 : ∀ ε, IntegrableOn (Jf ε) Ω := fun ε ↦
    (ContinuousOn.integrableOn_compact hKc (hφ.1.continuous.continuousOn.mul
        ((hsc'.comp ((continuous_const.mul hhc.continuous).sub continuous_const)).continuousOn.mul
          (continuousOn_const.mul ((hDh.continuousOn.clm_apply hVb).mono hKT)))))
      |>.of_forall_sdiff_eq_zero hΩm fun y hy ↦ by
        change φ y * _ = 0
        rw [hφ0' y (hoff y hy), zero_mul]
  -- `∫ div Ψ_ε = 0`, expanded
  have key : ∀ ε > 0, (∫ y in Ω, χ ε y * P y) + ∫ y in Ω, Jf ε y = 0 := by
    intro ε hε
    have hχd : ∀ y, HasFDerivAt (χ ε) (deriv s (ε⁻¹ * h y - 1) • (ε⁻¹ • fderiv ℝ h y)) y :=
      fun y ↦ (hsd _).comp_hasFDerivAt y (((hhd y).const_mul ε⁻¹).sub_const 1)
    set c : E → ℝ := fun y ↦ χ ε y * φ y with hc
    have hcc : ContDiff ℝ 1 c := (hχc ε).mul hφ.1
    have hcs : tsupport c ⊆ Ω := by
      have hcl : IsClosed {y : E | ε ≤ h y} := isClosed_le continuous_const hhc.continuous
      refine (closure_minimal (fun y hy ↦ ?_) (hcl.inter (isClosed_tsupport φ))).trans ?_
      · have hy' : χ ε y * φ y ≠ 0 := hy
        refine ⟨?_, subset_tsupport φ (right_ne_zero_of_mul hy')⟩
        by_contra hlt
        have hlt' : h y < ε := not_le.1 hlt
        apply left_ne_zero_of_mul hy'
        refine Real.smoothTransition.zero_of_nonpos ?_
        have : ε⁻¹ * h y ≤ ε⁻¹ * ε := by gcongr
        rw [inv_mul_cancel₀ hε.ne'] at this
        linarith
      · rintro y ⟨hy1, hy2⟩
        exact ⟨lt_of_lt_of_le hε hy1, hφ.2.2 hy2⟩
    set Ψ : E → E := fun y ↦ c y • V y with hΨ
    have hΨ0 : ∀ y ∉ Ω, Ψ =ᶠ[𝓝 y] fun _ ↦ 0 := fun y hy ↦
      (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hy (hcs h)).mono fun z hz ↦ by
        change c z • V z = 0
        rw [hz, Pi.zero_apply, zero_smul]
    have hΨc : ContDiff ℝ 1 Ψ := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ Ω
      · exact hcc.contDiffAt.smul (hV.contDiffAt (hΩo.mem_nhds hy))
      · exact contDiffAt_const.congr_of_eventuallyEq (hΨ0 y hy)
    have hΨs : HasCompactSupport Ψ :=
      HasCompactSupport.smul_right (f' := V) (HasCompactSupport.mul_left (f := χ ε) hφ.2.1)
    have hdivΨ : ∀ y ∈ Ω, divergence Ψ y = χ ε y * P y + Jf ε y := by
      intro y hy
      have hVd : DifferentiableAt ℝ V y :=
        (hV.contDiffAt (hΩo.mem_nhds hy)).differentiableAt one_ne_zero
      have hφd : DifferentiableAt ℝ φ y := hφ.1.differentiable one_ne_zero y
      rw [hΨ, divergence_smul (hcc.differentiable one_ne_zero y) hVd, hc,
        fderiv_fun_mul (hχd y).differentiableAt hφd, (hχd y).fderiv]
      have hdv : divergence V y = -g y := by linarith [hdiv y hy]
      rw [hdv]
      simp only [add_apply, smul_apply, smul_eq_mul, hP,
        hJf]
      rw [hVV y hy]
      ring
    have h0 := integral_divergence_eq_zero hΨc hΨs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun y hy ↦ by
      rw [divergence, (hΨ0 y hy).fderiv_eq, fderiv_const_apply]
      simp)] at h0
    have hI1 : IntegrableOn (fun y ↦ χ ε y * P y) Ω :=
      Integrable.bdd_mul (c := 1) hPi (hχc ε).continuous.aestronglyMeasurable
        (Eventually.of_forall (hχ1 ε))
    rw [setIntegral_congr_fun hΩm hdivΨ, integral_add hI1 (hJ1 ε)] at h0
    exact h0
  have hI : Tendsto (fun ε ↦ ∫ y in Ω, χ ε y * P y) (𝓝[>] 0) (𝓝 (∫ y in Ω, P y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖P y‖) ?_ ?_ hPi.norm ?_
    · exact Eventually.of_forall fun ε ↦
        (hχc ε).continuous.aestronglyMeasurable.mul hPi.aestronglyMeasurable
    · exact Eventually.of_forall fun ε ↦ Eventually.of_forall fun y ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 ε y)
    · filter_upwards [ae_restrict_mem hΩm] with y hy
      have hpos : 0 < h y := hy.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < h y / 2 by positivity)] with ε hε
      have h2 : 2 ≤ h y / ε := (le_div_iff₀ hε.1).2 (by linarith [hε.2])
      have h1 : 1 ≤ ε⁻¹ * h y - 1 := by rw [inv_mul_eq_div]; linarith
      change P y = s (ε⁻¹ * h y - 1) * P y
      rw [hs, Real.smoothTransition.one_of_one_le h1, one_mul]
  -- the boundary layer: `|φ| ≤ 2 Lip(φ) ε` where `s'(h/ε - 1) ≠ 0`
  have hJb : ∀ ε > 0, ∀ y ∈ Ω, ‖Jf ε y‖ ≤ 2 * Cφ * C₁ * B := by
    intro ε hε y hy
    have hpos : 0 < h y := hy.1
    have hB0 : 0 ≤ B := le_max_right _ _
    by_cases hφy : y ∉ tsupport φ
    · change ‖φ y * _‖ ≤ _
      rw [hφ0' y hφy, zero_mul, norm_zero]; positivity
    rw [not_not] at hφy
    by_cases ht : ε⁻¹ * h y - 1 < 0 ∨ 1 < ε⁻¹ * h y - 1
    · change ‖φ y * (deriv s (ε⁻¹ * h y - 1) * _)‖ ≤ _
      rw [deriv_smoothTransition_eq_zero ht, zero_mul, mul_zero, norm_zero]; positivity
    push Not at ht
    have hh2 : h y ≤ 2 * ε := by
      have h3 : ε⁻¹ * h y ≤ 2 := by linarith [ht.2]
      rw [inv_mul_le_iff₀ hε] at h3; linarith
    have hb : |fderiv ℝ h y (Vb y)| ≤ B :=
      (Real.norm_eq_abs _ ▸ hB₁ y ⟨subset_closure hy.1, hφy⟩).trans (le_max_left _ _)
    have hφb : |φ y| ≤ Cφ * (2 * ε) := (hφh y hpos.le).trans (by gcongr)
    have hJe : ‖Jf ε y‖ =
        |φ y| * |deriv s (ε⁻¹ * h y - 1)| * ε⁻¹ * |fderiv ℝ h y (Vb y)| := by
      simp only [hJf, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hε]; ring
    rw [hJe]
    calc |φ y| * |deriv s (ε⁻¹ * h y - 1)| * ε⁻¹ * |fderiv ℝ h y (Vb y)|
        ≤ Cφ * (2 * ε) * C₁ * ε⁻¹ * B := by gcongr; exact hC₁ _
      _ = 2 * Cφ * C₁ * B := by field_simp
  have hJ : Tendsto (fun ε ↦ ∫ y in Ω, Jf ε y) (𝓝[>] 0) (𝓝 0) := by
    rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ in Ω, (0 : ℝ)) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * Cφ * C₁ * B) ?_ ?_
      (integrableOn_const hΩfin.ne) ?_
    · exact Eventually.of_forall fun ε ↦ (hJ1 ε).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem hΩm] with y hy
      exact hJb ε hε y hy
    · filter_upwards [ae_restrict_mem hΩm] with y hy
      have hpos : 0 < h y := hy.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < h y / 2 by positivity)] with ε hε
      have h2 : 2 < h y / ε := (lt_div_iff₀ hε.1).2 (by linarith [hε.2])
      have h1 : 1 < ε⁻¹ * h y - 1 := by rw [inv_mul_eq_div]; linarith
      change (0 : ℝ) = φ y * (deriv s (ε⁻¹ * h y - 1) * _)
      rw [deriv_smoothTransition_eq_zero (Or.inr h1), zero_mul, mul_zero]
  have hI0 : Tendsto (fun ε ↦ ∫ y in Ω, χ ε y * P y) (𝓝[>] 0) (𝓝 0) := by
    have := hJ.neg
    rw [neg_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    linarith [key ε hε]
  have hP0 : ∫ y in Ω, P y = 0 := tendsto_nhds_unique hI hI0
  rw [hP, integral_sub hP1 hP2, sub_eq_zero] at hP0
  -- `T \ Ω` lies in the graph, a null set
  have hset : T =ᵐ[volume] Ω := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun y hy ↦ ?_) (volume_graph he hγd), ?_⟩
    · obtain ⟨⟨hyc, hyb⟩, hyn⟩ := hy
      have h0 : 0 ≤ h y := (mem_closure_supergraph_iff he hγ.continuous).1 hyc
      have h1 : ¬ 0 < h y := fun hp ↦ hyn ⟨hp, hyb⟩
      exact le_antisymm (not_lt.1 h1) h0
    · rw [sdiff_eq_empty.2 hΩT, measure_empty]
  rw [setIntegral_congr_set hset, setIntegral_congr_set hset, ← hP0]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

/-- **Strong ⇒ weak**, Dirichlet problem above a `C¹` graph. Let `T = closure S ∩ ball x r` and
`Ω = S ∩ ball x r`, `S = supergraph e γ`, with `γ ∈ C¹`, `‖Dγ‖ ≤ L`. If `w ∈ C¹(T) ∩ C²(Ω)`,
`a, G` are continuous on `T` and `C¹` in `Ω`, `f` is integrable on `closure S ∩ K` for compact
`K ⊆ ball x r`, `-div (a ∇w - G) = f` in `Ω` and `w = g` on the graph, then `w` is a weak Dirichlet
solution (`Div.IsGraphDirichletSolOn e γ a G f g x r w`). -/
theorem Div.isGraphDirichletSolOn_of_strong {e x : E} {r L : ℝ} {γ : E → ℝ}
    {a : E → E →L[ℝ] E} {G : E → E} {f g w : E → ℝ} (he : ‖e‖ = 1) (hγ : ContDiff ℝ 1 γ)
    (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L)
    (hw1 : ContDiffOn ℝ 1 w (closure (supergraph e γ) ∩ ball x r))
    (hw2 : ContDiffOn ℝ 2 w (supergraph e γ ∩ ball x r))
    (ha : ContinuousOn a (closure (supergraph e γ) ∩ ball x r))
    (ha1 : ContDiffOn ℝ 1 a (supergraph e γ ∩ ball x r))
    (hG : ContinuousOn G (closure (supergraph e γ) ∩ ball x r))
    (hG1 : ContDiffOn ℝ 1 G (supergraph e γ ∩ ball x r))
    (hf : ∀ K ⊆ ball x r, IsCompact K → IntegrableOn f (closure (supergraph e γ) ∩ K))
    (heq : ∀ y ∈ supergraph e γ ∩ ball x r, -divergence (fun z ↦ a z (∇ w z) - G z) y = f y)
    (hbd : ∀ y ∈ graph e γ ∩ ball x r, w y = g y) :
    IsGraphDirichletSolOn e γ a G f g x r w := by
  refine ⟨hw1, fun y hy ↦ hbd y ⟨hy.2, hy.1.2⟩, fun φ hφ hφ0 ↦ ?_⟩
  set S := supergraph e γ with hS
  set T := closure S ∩ ball x r with hT
  set gW := gradientWithin w T with hgW
  have hγd : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hΩo : IsOpen (S ∩ ball x r) := (isOpen_supergraph hγ.continuous).inter isOpen_ball
  have hU : UniqueDiffOn ℝ T := fun p hp ↦
    uniqueDiffWithinAt_closure_supergraph_inter he hγd hL isOpen_ball hp
  have hgc : ContinuousOn gW T := (toDual ℝ E).symm.continuous.comp_continuousOn
    (hw1.continuousOn_fderivWithin hU le_rfl)
  have hgrad := contDiffOn_gradient_of_contDiffOn_two hΩo hw2
  have hgΩ : ∀ y ∈ S ∩ ball x r, gW y = ∇ w y := fun y hy ↦ by
    rw [hgW, gradientWithin, gradient, fderivWithin_of_mem_nhds]
    exact mem_of_superset (hΩo.mem_nhds hy) fun z hz ↦ ⟨subset_closure hz.1, hz.2⟩
  have key := Div.setIntegral_graph_inner_gradient_eq he hγ
    (V := fun z ↦ a z (∇ w z) - G z) (Vb := fun y ↦ a y (gW y) - G y) (g := f)
    ((ha1.clm_apply hgrad).sub hG1) ((ha.clm_apply hgc).sub hG)
    (fun y hy ↦ by rw [hgΩ y hy]) hf heq hφ hφ0
  -- integrability on `T`: the integrands vanish off the compact `closure S ∩ tsupport φ`
  have hφc := continuous_gradient_of_isTestFn hφ
  set K := closure S ∩ tsupport φ with hK
  have hKc : IsCompact K := hφ.2.1.isCompact.inter_left isClosed_closure
  have hKT : K ⊆ T := fun y hy ↦ ⟨hy.1, hφ.2.2 hy.2⟩
  have hTm : MeasurableSet T := isClosed_closure.measurableSet.inter isOpen_ball.measurableSet
  have hz : ∀ y ∈ T \ K, ∇ φ y = 0 := fun y hy ↦ by
    have : y ∉ tsupport φ := fun h ↦ hy.2 ⟨hy.1.1, h⟩
    rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) this, map_zero]
  have hi1 : IntegrableOn (fun y ↦ ⟪a y (gW y), ∇ φ y⟫) T :=
    ((((ha.clm_apply hgc).inner hφc.continuousOn).mono hKT).integrableOn_compact
      hKc).of_forall_sdiff_eq_zero hTm fun y hy ↦ by simp [hz y hy]
  have hi2 : IntegrableOn (fun y ↦ ⟪G y, ∇ φ y⟫) T :=
    (((hG.inner hφc.continuousOn).mono hKT).integrableOn_compact
      hKc).of_forall_sdiff_eq_zero hTm fun y hy ↦ by simp [hz y hy]
  simp only [inner_sub_left] at key
  rw [integral_sub hi1 hi2] at key
  linarith

/-- **Strong ⇒ weak**, harmonic case: a function harmonic in `Ω = supergraph e γ ∩ ball x r`,
`C¹` up to the graph, with `w = g` on the graph, is a weak Dirichlet solution of `Δw = 0`
(`a = 1`, `G = 0`, `f = 0`). -/
theorem Div.isGraphDirichletSolOn_one_of_harmonic {e x : E} {r L : ℝ} {γ : E → ℝ}
    {g w : E → ℝ} (he : ‖e‖ = 1) (hγ : ContDiff ℝ 1 γ) (hL : ∀ y, ‖fderiv ℝ γ y‖ ≤ L)
    (hw1 : ContDiffOn ℝ 1 w (closure (supergraph e γ) ∩ ball x r))
    (hw : HarmonicOnNhd w (supergraph e γ ∩ ball x r))
    (hbd : ∀ y ∈ graph e γ ∩ ball x r, w y = g y) :
    IsGraphDirichletSolOn e γ (fun _ ↦ ContinuousLinearMap.id ℝ E) (fun _ ↦ 0) (fun _ ↦ 0) g x r
      w :=
  Div.isGraphDirichletSolOn_of_strong he hγ hL hw1
    (fun y hy ↦ (hw y hy).1.contDiffWithinAt) continuousOn_const contDiffOn_const
    continuousOn_const contDiffOn_const (fun _ _ _ ↦ integrableOn_zero) (fun y hy ↦ by
      simp only [ContinuousLinearMap.id_apply, sub_zero]
      change -divergence (∇ w) y = 0
      rw [divergence_gradient_eq_laplacian (hw y hy).1, (hw y hy).2.self_of_nhds, Pi.zero_apply,
        neg_zero]) hbd

end BasicElliptic
