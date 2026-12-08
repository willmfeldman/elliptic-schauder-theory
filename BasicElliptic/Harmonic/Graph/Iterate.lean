/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Harmonic.Graph.IterateStep

/-!
# Boundary expansion at graph points

Let `E` be a finite-dimensional real inner product space, `e` a unit vector, `f` with
`α`-Hölder derivative (`Mf r^α ≤ K`), `g` with `α`-Hölder derivative, and `u` continuous on the
closed supergraph portion `closure (supergraph e f) ∩ closedBall x₀ r`, harmonic in its interior,
with `u = g` on the graph and oscillation at most `O`.

* `BasicElliptic.Graph.exists_boundary_expansion`: there are `c = c(E, α, K) ∈ (0, 1/8]` and
  `C = C(E, α, K)` such that, with `A = C (O + r Mg' + r^{1+α} Mg) / r^{1+α}`, every graph point
  `y ∈ closedBall x₀ (3r/4)` has a linear map `Λ` with `‖Λ - Dg(y)‖ ≤ C A r^α` and
  `|u z - u y - Λ (z - y)| ≤ A ‖z - y‖^{1+α}` on `closure (supergraph e f) ∩ ball y (c r)`.
  With `‖Dg(y)‖ ≤ Mg'` these are the `hbdry`/`hslope` hypotheses of
  `c1Holder_of_boundary_expansions`.
* `BasicElliptic.Graph.exists_expansion_at`: the same at one graph point, for a given radius and
  normalization.

## Proof

Fix the graph point `y` and its unit normal `ν = unitNormal e f y`, and apply the iteration
`exists_iteration` to `U = supergraph e f`, `w = u - g y - Dg(y) (· - y)` on `closedBall y (c r)`.
The graph geometry (`mem_supergraph_of_lt_inner_unitNormal`,
`neg_le_inner_unitNormal_of_mem_closure`, `abs_inner_unitNormal_le_of_mem_graph`) gives the
flatness with `m = Mf`, Taylor's bound for `g` gives the frontier data with `M = Mg`, and the
oscillation gives `|w| ≤ O + Mg' c r`. Choosing `c` with `c^α K ≤ η` and the normalization
`C (O + r Mg' + r^{1+α} Mg) / r^{1+α}` makes all smallness conditions hold. Finally
`Λ = Dg(y) + B ⟪ν, ·⟫`.

## References

* L. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995 (improvement of
  flatness).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §8.11.
-/

open InnerProductSpace Metric Set Filter Topology
open scoped RealInnerProductSpace NNReal

@[expose] public noncomputable section

namespace BasicElliptic.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The normal functional -/

omit [FiniteDimensional ℝ E] in
/-- The functional `B ⟪·, ν⟫` for a unit vector `ν`, with norm `|B|`. -/
theorem exists_normal_functional (B : ℝ) {ν : E} (hν : ‖ν‖ = 1) :
    ∃ T : E →L[ℝ] ℝ, ‖T‖ = |B| ∧ ∀ v, T v = B * ⟪v, ν⟫ := by
  refine ⟨B • innerSL ℝ ν, ?_, fun v ↦ ?_⟩
  · rw [norm_smul, innerSL_apply_norm, hν, mul_one, Real.norm_eq_abs]
  · rw [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm]

/-! ### Boundary expansion at graph points -/

variable {α : ℝ≥0} {η δ₁ C₁ C₂ : ℝ} {e x₀ y : E} {r r₀ An : ℝ} {f g u : E → ℝ} {Mf Mg : ℝ≥0}
  {Mg' O : ℝ}

/-- **Expansion at one graph point**, at a given radius `r₀` and normalization `An`: if the
iteration bound holds and `Mf r₀^α ≤ η`, `Mg ≤ δ₁ An`, `O + Mg' r₀ ≤ An r₀^{1+α}`, then
`u z - u y` is within `C₂ An ‖z - y‖^{1+α}` of `Dg(y) (z - y) + B ⟪z - y, n_y⟫` on
`closure (supergraph e f) ∩ closedBall y r₀`, with `|B| ≤ C₁ An r₀^α`. -/
theorem exists_expansion_at (hit : IterationBound E α η δ₁ C₁ C₂) (he : ‖e‖ = 1)
    (hf : Differentiable ℝ f) (hHf : HolderWith Mf α (fderiv ℝ f)) (hg : Differentiable ℝ g)
    (hHg : HolderWith Mg α (fderiv ℝ g)) (hDg : ∀ y ∈ closedBall x₀ r, ‖fderiv ℝ g y‖ ≤ Mg')
    (hu : ContinuousOn u (closure (supergraph e f) ∩ closedBall x₀ r))
    (hh : HarmonicOnNhd u (supergraph e f ∩ ball x₀ r))
    (hug : ∀ y ∈ graph e f ∩ ball x₀ r, u y = g y)
    (hO : ∀ z ∈ closure (supergraph e f) ∩ ball x₀ r, ∀ w ∈ closure (supergraph e f) ∩ ball x₀ r,
      |u z - u w| ≤ O)
    (hy : y ∈ graph e f) (hr₀ : 0 < r₀) (hsub : closedBall y r₀ ⊆ ball x₀ r) (hAn : 0 ≤ An)
    (hsmall : (Mf : ℝ) * r₀ ^ (α : ℝ) ≤ η) (hMgA : (Mg : ℝ) ≤ δ₁ * An)
    (hbase : O + Mg' * r₀ ≤ An * r₀ ^ (1 + (α : ℝ))) :
    ∃ B : ℝ, |B| ≤ C₁ * An * r₀ ^ (α : ℝ) ∧ ∀ z ∈ closure (supergraph e f) ∩ closedBall y r₀,
      |u z - u y - (fderiv ℝ g y (z - y) + B * ⟪z - y, unitNormal e f y⟫)| ≤
        C₂ * An * ‖z - y‖ ^ (1 + (α : ℝ)) := by
  have hyb : y ∈ ball x₀ r := hsub (mem_closedBall_self hr₀.le)
  have hycl : y ∈ closure (supergraph e f) := graph_subset_closure_supergraph he hf.continuous hy
  have huy : u y = g y := hug y ⟨hy, hyb⟩
  obtain ⟨w, hw⟩ : ∃ w : E → ℝ, w = fun z ↦ u z - (g y + fderiv ℝ g y (z - y)) := ⟨_, rfl⟩
  have hwz : ∀ z, w z = u z - u y - fderiv ℝ g y (z - y) := fun z ↦ by
    rw [hw]; dsimp only; rw [huy, sub_add_eq_sub_sub]
  have hbase' : ∀ z ∈ closure (supergraph e f) ∩ closedBall y r₀,
      |w z| ≤ An * r₀ ^ (1 + (α : ℝ)) := by
    intro z hz
    have h1 := hO z ⟨hz.1, hsub hz.2⟩ y ⟨hycl, hyb⟩
    have h2 : |fderiv ℝ g y (z - y)| ≤ Mg' * r₀ := by
      rw [← Real.norm_eq_abs]
      have hD := hDg y (ball_subset_closedBall hyb)
      refine ((fderiv ℝ g y).le_opNorm _).trans (mul_le_mul hD ?_ (norm_nonneg _)
        ((norm_nonneg _).trans hD))
      rw [← dist_eq_norm]; exact mem_closedBall.1 hz.2
    rw [hwz]
    linarith [abs_sub (u z - u y) (fderiv ℝ g y (z - y))]
  have hfrw : ∀ z ∈ frontier (supergraph e f) ∩ ball y r₀,
      |w z| ≤ Mg * ‖z - y‖ ^ (1 + (α : ℝ)) := by
    intro z hz
    rw [frontier_supergraph he hf.continuous] at hz
    have huz : u z = g z := hug z ⟨hz.1, hsub (ball_subset_closedBall hz.2)⟩
    have h := abs_sub_sub_fderiv_le hg hHg y (z - y)
    rw [add_sub_cancel] at h
    rwa [hwz, huz, huy]
  have hwc : ContinuousOn w (closure (supergraph e f) ∩ closedBall y r₀) := by
    have hℓ : Continuous fun z ↦ g y + fderiv ℝ g y (z - y) :=
      continuous_const.add ((fderiv ℝ g y).continuous.comp (continuous_id.sub continuous_const))
    rw [hw]
    exact (hu.mono (inter_subset_inter_right _ (hsub.trans ball_subset_closedBall))).sub
      hℓ.continuousOn
  have hwh : HarmonicOnNhd w (supergraph e f ∩ ball y r₀) := by
    intro x hx
    rw [hw]
    exact (hh x ⟨hx.1, hsub (ball_subset_closedBall hx.2)⟩).sub
      (harmonicAt_affine (g y) (fderiv ℝ g y) y x)
  have hwy : w y = 0 := by rw [hwz, sub_self, sub_self, map_zero, sub_zero]
  obtain ⟨B, hB, hexp⟩ := hit (unitNormal e f y) y (supergraph e f) r₀ An Mf Mg w
    (norm_unitNormal he y) (isOpen_supergraph hf.continuous) hr₀ hAn Mf.coe_nonneg
    Mg.coe_nonneg hsmall hMgA
    (fun z _ hz ↦ mem_supergraph_of_lt_inner_unitNormal he hf hHf hy hz)
    (fun z hz ↦ neg_le_inner_unitNormal_of_mem_closure he hf hHf hy hz.1)
    (fun z hz ↦ by
      rw [frontier_supergraph he hf.continuous] at hz
      exact abs_inner_unitNormal_le_of_mem_graph he hf hHf hy hz.1)
    hfrw hwc hwh hwy hbase'
  refine ⟨B, hB, fun z hz ↦ ?_⟩
  have h := hexp z hz
  rwa [hwz, sub_sub] at h

/-- Choice of the radius ratio `c` and the normalization factor `C₀` in
`exists_boundary_expansion`. -/
theorem exists_radius_const (α : ℝ≥0) (hα0 : 0 < α) {η δ₁ K : ℝ} (hη : 0 < η) (hδ₁ : 0 < δ₁)
    (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ c ^ (α : ℝ) * K ≤ η ∧ ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      1 ≤ C₀ * c ^ (1 + (α : ℝ)) ∧ 1 ≤ δ₁ * C₀ := by
  have ha0 : (0 : ℝ) < α := by exact_mod_cast hα0
  set c : ℝ := min (1 / 8) ((η / (K + 1)) ^ (1 / (α : ℝ))) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hcα : c ^ (α : ℝ) * K ≤ η := by
    have h1 : c ^ (α : ℝ) ≤ η / (K + 1) := by
      calc c ^ (α : ℝ) ≤ ((η / (K + 1)) ^ (1 / (α : ℝ))) ^ (α : ℝ) :=
            Real.rpow_le_rpow hc0.le (min_le_right _ _) ha0.le
        _ = η / (K + 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha0.ne', Real.rpow_one]
    have h2 : η / (K + 1) * K ≤ η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    calc c ^ (α : ℝ) * K ≤ η / (K + 1) * K := by gcongr
      _ ≤ η := h2
  have hcpow : 0 < c ^ (1 + (α : ℝ)) := Real.rpow_pos_of_pos hc0 _
  refine ⟨c, hc0, min_le_left _ _, hcα, 1 + (c ^ (1 + (α : ℝ)))⁻¹ + δ₁⁻¹, ?_, ?_, ?_⟩
  · have : 0 ≤ (c ^ (1 + (α : ℝ)))⁻¹ := by positivity
    have : 0 ≤ δ₁⁻¹ := by positivity
    linarith
  · have h : (1 + (c ^ (1 + (α : ℝ)))⁻¹ + δ₁⁻¹) * c ^ (1 + (α : ℝ)) =
        (1 + δ₁⁻¹) * c ^ (1 + (α : ℝ)) + 1 := by field_simp; ring
    have : 0 ≤ (1 + δ₁⁻¹) * c ^ (1 + (α : ℝ)) := by positivity
    linarith
  · have h : δ₁ * (1 + (c ^ (1 + (α : ℝ)))⁻¹ + δ₁⁻¹) =
        δ₁ * (1 + (c ^ (1 + (α : ℝ)))⁻¹) + 1 := by field_simp
    have : 0 ≤ δ₁ * (1 + (c ^ (1 + (α : ℝ)))⁻¹) := by positivity
    linarith

variable (E) in
/-- **Pointwise `C^{1,α}` boundary expansion at graph points.** For `0 < α < 1` and `K ≥ 0`
there are `c ∈ (0, 1/8]` and `C ≥ 0`, depending only on `E`, `α`, `K`, such that the following
holds. Let `f` and `g` have `α`-Hölder derivatives (constants `Mf`, `Mg`, `Mf r^α ≤ K`),
`‖Dg‖ ≤ Mg'` on `closedBall x₀ r`, and let `u` be continuous on the closed supergraph portion,
harmonic in its interior, equal to `g` on the graph and with oscillation at most `O`. With
`A = C (O + r Mg' + r^{1+α} Mg) / r^{1+α}`, every graph point `y ∈ closedBall x₀ (3r/4)` has a
linear map `Λ` with `‖Λ - Dg(y)‖ ≤ C A r^α` and `|u z - u y - Λ (z - y)| ≤ A ‖z - y‖^{1+α}` for
`z ∈ closure (supergraph e f) ∩ ball y (c r)`. -/
theorem exists_boundary_expansion (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α < 1) (K : ℝ) (hK : 0 ≤ K) :
    ∃ c > 0, c ≤ 1 / 8 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (e x₀ : E) (r : ℝ) (f g u : E → ℝ) (Mf Mg : ℝ≥0) (Mg' O : ℝ),
      ‖e‖ = 1 → 0 < r → Differentiable ℝ f → HolderWith Mf α (fderiv ℝ f) →
      (Mf : ℝ) * r ^ (α : ℝ) ≤ K →
      Differentiable ℝ g → HolderWith Mg α (fderiv ℝ g) →
      (∀ y ∈ closedBall x₀ r, ‖fderiv ℝ g y‖ ≤ Mg') → 0 ≤ O →
      ContinuousOn u (closure (supergraph e f) ∩ closedBall x₀ r) →
      HarmonicOnNhd u (supergraph e f ∩ ball x₀ r) →
      (∀ y ∈ graph e f ∩ ball x₀ r, u y = g y) →
      (∀ z ∈ closure (supergraph e f) ∩ ball x₀ r, ∀ w ∈ closure (supergraph e f) ∩ ball x₀ r,
        |u z - u w| ≤ O) →
      let A := C * (O + r * Mg' + r ^ (1 + (α : ℝ)) * Mg) / r ^ (1 + (α : ℝ))
      ∀ y ∈ graph e f ∩ closedBall x₀ (3 * r / 4), ∃ Λ : E →L[ℝ] ℝ,
        ‖Λ - fderiv ℝ g y‖ ≤ C * A * r ^ (α : ℝ) ∧
        ∀ z ∈ closure (supergraph e f) ∩ ball y (c * r),
          |u z - u y - Λ (z - y)| ≤ A * ‖z - y‖ ^ (1 + (α : ℝ)) := by
  obtain ⟨η, hη, δ₁, hδ₁, C₁, hC₁, C₂, hC₂, hit⟩ := exists_iteration E α hα0 hα1
  obtain ⟨c, hc0, hc8, hcα, C₀, hC₀1, hC₀c, hC₀δ⟩ := exists_radius_const α hα0 hη hδ₁ hK
  have ha0 : (0 : ℝ) < α := by exact_mod_cast hα0
  refine ⟨c, hc0, hc8, C₀ * (1 + C₁ + C₂), by positivity, ?_⟩
  intro e x₀ r f g u Mf Mg Mg' O he hr hf hHf hMfK hg hHg hDg hO0 hu hh hug hO A
  have hAdef : A = C₀ * (1 + C₁ + C₂) * (O + r * Mg' + r ^ (1 + (α : ℝ)) * Mg) /
      r ^ (1 + (α : ℝ)) := rfl
  clear_value A
  intro y hy
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = O + r * Mg' + r ^ (1 + (α : ℝ)) * Mg := ⟨_, rfl⟩
  rw [← hQ] at hAdef
  have hMg' : 0 ≤ Mg' := (norm_nonneg _).trans (hDg x₀ (mem_closedBall_self hr.le))
  have hR : 0 < r ^ (1 + (α : ℝ)) := by positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨An, hAn⟩ : ∃ An : ℝ, An = C₀ * Q / r ^ (1 + (α : ℝ)) := ⟨_, rfl⟩
  have hAn0 : 0 ≤ An := by rw [hAn]; positivity
  have hAA : A = (1 + C₁ + C₂) * An := by rw [hAdef, hAn]; ring
  have hr₀0 : 0 < c * r := by positivity
  have hr₀r : c * r ≤ r := by nlinarith
  have hsub : closedBall y (c * r) ⊆ ball x₀ r := fun z hz ↦ by
    rw [mem_ball]
    have h1 := mem_closedBall.1 hz
    have h2 := mem_closedBall.1 hy.2
    have h3 : c * r ≤ r / 8 := by nlinarith
    linarith [dist_triangle z y x₀]
  have hsmall : (Mf : ℝ) * (c * r) ^ (α : ℝ) ≤ η := by
    calc (Mf : ℝ) * (c * r) ^ (α : ℝ) = c ^ (α : ℝ) * (Mf * r ^ (α : ℝ)) := by
          rw [Real.mul_rpow hc0.le hr.le]; ring
      _ ≤ c ^ (α : ℝ) * K := by gcongr
      _ ≤ η := hcα
  have hMgA : (Mg : ℝ) ≤ δ₁ * An := by
    have h1 : (Mg : ℝ) ≤ Q / r ^ (1 + (α : ℝ)) := by
      rw [le_div_iff₀ hR, hQ]
      have : 0 ≤ O + r * Mg' := by positivity
      linarith
    have h2 : δ₁ * An = δ₁ * C₀ * (Q / r ^ (1 + (α : ℝ))) := by rw [hAn]; ring
    have h3 : 0 ≤ Q / r ^ (1 + (α : ℝ)) := by positivity
    rw [h2]
    nlinarith
  have hbase : O + Mg' * (c * r) ≤ An * (c * r) ^ (1 + (α : ℝ)) := by
    have h3 : An * (c * r) ^ (1 + (α : ℝ)) = C₀ * c ^ (1 + (α : ℝ)) * Q := by
      rw [hAn, Real.mul_rpow hc0.le hr.le]; field_simp
    have h4 : Q ≤ C₀ * c ^ (1 + (α : ℝ)) * Q := le_mul_of_one_le_left hQ0 hC₀c
    have h5 : Mg' * (c * r) ≤ r * Mg' := by nlinarith
    have h6 : 0 ≤ r ^ (1 + (α : ℝ)) * Mg := by positivity
    rw [h3]
    linarith
  obtain ⟨B, hB, hexp⟩ := exists_expansion_at hit he hf hHf hg hHg hDg hu hh hug hO hy.1 hr₀0
    hsub hAn0 hsmall hMgA hbase
  obtain ⟨T, hTn, hTz⟩ := exists_normal_functional B (norm_unitNormal (f := f) he y)
  refine ⟨fderiv ℝ g y + T, ?_, fun z hz ↦ ?_⟩
  · rw [add_sub_cancel_left, hTn]
    have hrα : (c * r) ^ (α : ℝ) ≤ r ^ (α : ℝ) := Real.rpow_le_rpow hr₀0.le hr₀r ha0.le
    have hC : C₁ ≤ C₀ * (1 + C₁ + C₂) * (1 + C₁ + C₂) := by
      have h1 : 1 + C₁ + C₂ ≤ C₀ * (1 + C₁ + C₂) := le_mul_of_one_le_left (by positivity) hC₀1
      calc C₁ ≤ 1 * (1 + C₁ + C₂) := by linarith
        _ ≤ C₀ * (1 + C₁ + C₂) * (1 + C₁ + C₂) := by gcongr; linarith
    calc |B| ≤ C₁ * An * (c * r) ^ (α : ℝ) := hB
      _ ≤ C₁ * An * r ^ (α : ℝ) := mul_le_mul_of_nonneg_left hrα (by positivity)
      _ ≤ C₀ * (1 + C₁ + C₂) * (1 + C₁ + C₂) * An * r ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hAn0) (by positivity)
      _ = C₀ * (1 + C₁ + C₂) * A * r ^ (α : ℝ) := by rw [hAA]; ring
  · have h := hexp z ⟨hz.1, ball_subset_closedBall hz.2⟩
    rw [add_apply, hTz]
    refine h.trans ?_
    rw [hAA]
    have : 0 ≤ An * ‖z - y‖ ^ (1 + (α : ℝ)) := by positivity
    nlinarith

end BasicElliptic.Graph
