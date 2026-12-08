/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Harmonic.Graph.Step
public import BasicElliptic.Harmonic.Graph.Glue

/-!
# Iterated improvement of flatness

Let `E` be a finite-dimensional real inner product space, `U ⊆ E` open, `y ∈ E`, `ν` a unit
vector, and suppose `U` is flat at every scale `s ≤ r₀` around `y`: points of `ball y r₀` with
`⟪z - y, ν⟫ > m ‖z - y‖^{1+α}` lie in `U`, points of `closure U ∩ closedBall y r₀` have
`⟪z - y, ν⟫ ≥ -m ‖z - y‖^{1+α}`, and `frontier U` is within `m ‖z - y‖^{1+α}` of the plane.

* `BasicElliptic.Graph.exists_iteration`: for `0 < α < 1` there are `η, δ₁ > 0`, `C₁, C₂ ≥ 0`
  such that (`IterationBound`) if `w` is continuous on `closure U ∩ closedBall y r₀`, harmonic in
  `U ∩ ball y r₀`, `w y = 0`, `|w| ≤ A r₀^{1+α}`, `|w z| ≤ M ‖z - y‖^{1+α}` on the frontier,
  `m r₀^α ≤ η` and `M ≤ δ₁ A`, then `|w z - B ⟪z - y, ν⟫| ≤ C₂ A ‖z - y‖^{1+α}` on
  `closure U ∩ closedBall y r₀` for some `|B| ≤ C₁ A r₀^α`.
* `BasicElliptic.Graph.exists_scaled_improvement`: the one-step improvement of flatness
  (`exists_linear_approx_of_slab`) transported to `closedBall y s`.
* `BasicElliptic.Graph.exists_improvement_closedBall`: the normalized step, with its conclusion
  on a closed ball `closedBall 0 θ`.

## Proof

With `r_k = θ^k r₀`, induction gives `B_k` with `|w - B_k t| ≤ A r_k^{1+α}` on
`closure U ∩ closedBall y r_k`, `t = ⟪· - y, ν⟫`: rescaling `(w - B_k t)(y + r_k ·) / (A r_k^{1+α})`
to the unit ball (an affine homeomorphism), the slab width is `m r_k^α` and the frontier data are
at most `(M + |B_k| m) / A`, both small, so the improvement step gives
`B_{k+1} = B_k + A r_k^α b` with `|b| ≤ C`. The `B_k` converge geometrically to `B_∞` with
`|B_k - B_∞| ≤ C A r_k^α`, and for `r_{k+1} < ‖z - y‖ ≤ r_k` the two estimates combine to
`|w z - B_∞ t z| ≤ C A ‖z - y‖^{1+α}`.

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

/-! ### Auxiliary facts -/

/-- The function `z ↦ B ⟪z - y, ν⟫` is harmonic. -/
theorem harmonicAt_mul_inner_sub (B : ℝ) (ν y x : E) :
    HarmonicAt (fun z ↦ B * ⟪z - y, ν⟫) x := by
  have h := harmonicAt_affine 0 (B • innerSL ℝ ν) y x
  have hfun : (fun z ↦ 0 + (B • innerSL ℝ ν) (z - y)) = fun z ↦ B * ⟪z - y, ν⟫ := by
    funext z
    rw [zero_add, smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm]
  rwa [hfun] at h

/-! ### Improvement of flatness on a closed ball -/

variable (E) in
/-- **Improvement of flatness, closed-ball form.** For `α < 1` there are `θ ∈ (0, 1/32]`,
`δ₀ > 0` and `Cb ≥ 0` such that under the normalized flat-slab hypotheses with `δ ≤ δ₀`, `u` is
within `θ ^ (1 + α)` of some `b ⟪·, ν⟫`, `|b| ≤ Cb`, on `closure D ∩ closedBall 0 θ`. -/
theorem exists_improvement_closedBall (α : ℝ≥0) (hα1 : α < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ (ν : E) (D : Set E) (δ : ℝ) (u : E → ℝ), ‖ν‖ = 1 → IsOpen D → 0 ≤ δ → δ ≤ δ₀ →
      (∀ x ∈ ball (0 : E) 1, δ < ⟪x, ν⟫ → x ∈ D) →
      (∀ x ∈ closure D ∩ closedBall (0 : E) 1, -δ ≤ ⟪x, ν⟫) →
      ContinuousOn u (closure D ∩ closedBall 0 1) → HarmonicOnNhd u (D ∩ ball 0 1) →
      (∀ x ∈ closure D ∩ closedBall (0 : E) 1, |u x| ≤ 1) →
      (∀ x ∈ frontier D ∩ ball (0 : E) 1, |u x| ≤ δ) →
      ∃ b : ℝ, |b| ≤ Cb ∧
        ∀ x ∈ closure D ∩ closedBall (0 : E) θ, |u x - b * ⟪x, ν⟫| ≤ θ ^ (1 + (α : ℝ)) := by
  obtain ⟨C, hC, hmain⟩ := exists_linear_approx_of_slab E
  have hC' : 0 < C + 1 := by linarith
  have ha1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  have ha : 0 < 1 - (α : ℝ) := by
    have : (α : ℝ) < 1 := by exact_mod_cast hα1
    linarith
  set q : ℝ := 1 / (8 * (C + 1)) with hq
  have hq0 : 0 < q := by positivity
  set ρ : ℝ := min (1 / 16) (q ^ (1 / (1 - (α : ℝ)))) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (Real.rpow_pos_of_pos hq0 _)
  have hρ16 : ρ ≤ 1 / 16 := min_le_left _ _
  have hρa : ρ ^ (1 - (α : ℝ)) ≤ q := by
    calc ρ ^ (1 - (α : ℝ)) ≤ (q ^ (1 / (1 - (α : ℝ)))) ^ (1 - (α : ℝ)) :=
          Real.rpow_le_rpow hρ0.le (min_le_right _ _) ha.le
      _ = q := by
          rw [← Real.rpow_mul hq0.le, div_mul_cancel₀ 1 ha.ne', Real.rpow_one]
  set θ : ℝ := ρ / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  set P : ℝ := θ ^ (1 + (α : ℝ)) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hθ0 _
  have hsplit : ρ ^ (1 + (α : ℝ)) * ρ ^ (1 - (α : ℝ)) = ρ ^ 2 := by
    rw [← Real.rpow_add hρ0, show 1 + (α : ℝ) + (1 - α) = 2 by ring, Real.rpow_two]
  have hρP : ρ ^ (1 + (α : ℝ)) ≤ 4 * P := by
    have h := rpow_one_add_mul_le (c := 2) (t := θ) (a := α) (by norm_num) hθ0.le ha1
    rw [show 2 * θ = ρ by rw [hθ]; ring, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
    exact h
  have hρsq : (C + 1) * ρ ^ 2 ≤ P / 2 := by
    rw [← hsplit]
    have h1 : 0 ≤ ρ ^ (1 + (α : ℝ)) := by positivity
    calc (C + 1) * (ρ ^ (1 + (α : ℝ)) * ρ ^ (1 - (α : ℝ)))
        ≤ (C + 1) * (ρ ^ (1 + (α : ℝ)) * q) := by gcongr
      _ = ρ ^ (1 + (α : ℝ)) / 8 := by rw [hq]; field_simp
      _ ≤ P / 2 := by linarith
  refine ⟨θ, hθ0, by linarith, min (1 / 16) (P / (2 * (C + 1))),
    lt_min (by norm_num) (by positivity), C, hC, ?_⟩
  intro ν D δ u hν hD hδ0 hδ hin hout hu hh hbd hfr
  obtain ⟨b, hb, hx⟩ := hmain ν D δ ρ u hν hD hδ0 (hδ.trans (min_le_left _ _)) hρ0
    hρ16 hin hout hu hh hbd hfr
  refine ⟨b, hb, fun x hx' ↦ (hx x ⟨hx'.1, ?_⟩).trans ?_⟩
  · rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.1 hx'.2
    linarith
  have hδ' : (C + 1) * δ ≤ P / 2 := by
    calc (C + 1) * δ ≤ (C + 1) * (P / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_left (hδ.trans (min_le_right _ _)) hC'.le
      _ = P / 2 := by field_simp
  have hsum : 0 ≤ δ + ρ ^ 2 := by positivity
  nlinarith

/-! ### The rescaled step -/

variable (E) in
/-- **Rescaled improvement step.** The constants of `exists_improvement_closedBall`, transported
to `closedBall y s`: if `U` is open and flat to width `s δ` in the direction `ν` on
`closedBall y s`, and `w` is continuous on `closure U ∩ closedBall y s`, harmonic in
`U ∩ ball y s`, with `|w| ≤ a` and `|w| ≤ a δ` on `frontier U ∩ ball y s`, then
`|w z - (a / s) b ⟪z - y, ν⟫| ≤ a θ^{1+α}` on `closure U ∩ closedBall y (θ s)`, `|b| ≤ Cb`. -/
theorem exists_scaled_improvement (α : ℝ≥0) (hα1 : α < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ (ν y : E) (U : Set E) (s a δ : ℝ) (w : E → ℝ), ‖ν‖ = 1 → IsOpen U → 0 < s → 0 < a →
      0 ≤ δ → δ ≤ δ₀ →
      (∀ z ∈ ball y s, s * δ < ⟪z - y, ν⟫ → z ∈ U) →
      (∀ z ∈ closure U ∩ closedBall y s, -(s * δ) ≤ ⟪z - y, ν⟫) →
      ContinuousOn w (closure U ∩ closedBall y s) → HarmonicOnNhd w (U ∩ ball y s) →
      (∀ z ∈ closure U ∩ closedBall y s, |w z| ≤ a) →
      (∀ z ∈ frontier U ∩ ball y s, |w z| ≤ a * δ) →
      ∃ b : ℝ, |b| ≤ Cb ∧ ∀ z ∈ closure U ∩ closedBall y (θ * s),
        |w z - a / s * b * ⟪z - y, ν⟫| ≤ a * θ ^ (1 + (α : ℝ)) := by
  obtain ⟨θ, hθ0, hθ1, δ₀, hδ₀, Cb, hCb, himp⟩ := exists_improvement_closedBall E α hα1
  refine ⟨θ, hθ0, hθ1, δ₀, hδ₀, Cb, hCb, ?_⟩
  intro ν y U s a δ w hν hU hs ha hδ0 hδ hin hout hw hh hbd hfr
  set φ : E ≃ₜ E := (Homeomorph.smulOfNeZero s hs.ne').trans (Homeomorph.addLeft y) with hφ
  have hφx : ∀ x, φ x = y + s • x := fun x ↦ rfl
  have hdist : ∀ x, dist (φ x) y = s * ‖x‖ := fun x ↦ by
    rw [hφx, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
  have hinner : ∀ x, ⟪φ x - y, ν⟫ = s * ⟪x, ν⟫ := fun x ↦ by
    rw [hφx, add_sub_cancel_left, real_inner_smul_left]
  have hcb : ∀ x ∈ closedBall (0 : E) 1, φ x ∈ closedBall y s := fun x hx ↦ by
    rw [mem_closedBall, hdist]
    have := mem_closedBall_zero_iff.1 hx
    nlinarith
  have hob : ∀ x ∈ ball (0 : E) 1, φ x ∈ ball y s := fun x hx ↦ by
    rw [mem_ball, hdist]
    have := mem_ball_zero_iff.1 hx
    nlinarith
  set D : Set E := φ ⁻¹' U with hD
  have hcl : closure D = φ ⁻¹' closure U := (φ.preimage_closure U).symm
  have hfrD : frontier D = φ ⁻¹' frontier U := (φ.preimage_frontier U).symm
  set v : E → ℝ := a⁻¹ • fun x ↦ w (y + s • x) with hv
  have hvx : ∀ x, v x = a⁻¹ * w (φ x) := fun x ↦ rfl
  have hmaps : MapsTo φ (closure D ∩ closedBall 0 1) (closure U ∩ closedBall y s) :=
    fun x hx ↦ ⟨by rw [hcl] at hx; exact hx.1, hcb x hx.2⟩
  have hvc : ContinuousOn v (closure D ∩ closedBall 0 1) :=
    (hw.comp φ.continuous.continuousOn hmaps).const_smul a⁻¹
  have hvh : HarmonicOnNhd v (D ∩ ball 0 1) := fun x hx ↦
    (HarmonicAt.comp_add_smul (hh (φ x) ⟨hx.1, hob x hx.2⟩)).const_smul
  obtain ⟨b, hb, hx⟩ := himp ν D δ v hν (hU.preimage φ.continuous) hδ0 hδ
    (fun x hx hxν ↦ hin (φ x) (hob x hx) (by rw [hinner]; exact mul_lt_mul_of_pos_left hxν hs))
    (fun x hx ↦ by
      have h1 := hout (φ x) (hmaps hx)
      rw [hinner] at h1
      exact le_of_mul_le_mul_left (by linarith) hs)
    hvc hvh
    (fun x hx ↦ by
      rw [hvx, abs_mul, abs_inv, abs_of_pos ha, inv_mul_le_iff₀ ha, mul_one]
      exact hbd _ (hmaps hx))
    (fun x hx ↦ by
      rw [hvx, abs_mul, abs_inv, abs_of_pos ha, inv_mul_le_iff₀ ha]
      rw [hfrD] at hx
      exact hfr _ ⟨hx.1, hob x hx.2⟩)
  refine ⟨b, hb, fun z hz ↦ ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, φ x = z := ⟨φ.symm z, φ.apply_symm_apply z⟩
  have hxD : x ∈ closure D := by rw [hcl]; exact hz.1
  have hxθ : x ∈ closedBall (0 : E) θ := by
    rw [mem_closedBall_zero_iff]
    have h1 := mem_closedBall.1 hz.2
    rw [hdist] at h1
    exact le_of_mul_le_mul_left (by linarith) hs
  have key := hx x ⟨hxD, hxθ⟩
  have hwz : w (φ x) = a * v x := by rw [hvx]; field_simp
  rw [hinner, hwz, show a * v x - a / s * b * (s * ⟪x, ν⟫) = a * (v x - b * ⟪x, ν⟫) by
    field_simp, abs_mul, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left key ha.le

/-! ### The iteration -/

variable (E) in
/-- The conclusion of the abstract iteration, with flatness threshold `η`, data threshold `δ₁`
and output constants `C₁`, `C₂`. Let `U` be open and flat at every scale `s ≤ r₀` around `y` in
the direction `ν`, with width `m s^{1+α}`, let `w` be continuous on `closure U ∩ closedBall y r₀`,
harmonic in `U ∩ ball y r₀`, `w y = 0`, `|w| ≤ A r₀^{1+α}`, and on `frontier U ∩ ball y r₀` let
`|w z| ≤ M ‖z - y‖^{1+α}` and `|⟪z - y, ν⟫| ≤ m ‖z - y‖^{1+α}`. If `m r₀^α ≤ η` and
`M ≤ δ₁ A`, then for some `B` with `|B| ≤ C₁ A r₀^α`,
`|w z - B ⟪z - y, ν⟫| ≤ C₂ A ‖z - y‖^{1+α}` on `closure U ∩ closedBall y r₀`. -/
def IterationBound (α : ℝ≥0) (η δ₁ C₁ C₂ : ℝ) : Prop :=
  ∀ (ν y : E) (U : Set E) (r₀ A m M : ℝ) (w : E → ℝ), ‖ν‖ = 1 → IsOpen U → 0 < r₀ →
    0 ≤ A → 0 ≤ m → 0 ≤ M → m * r₀ ^ (α : ℝ) ≤ η → M ≤ δ₁ * A →
    (∀ z ∈ ball y r₀, m * ‖z - y‖ ^ (1 + (α : ℝ)) < ⟪z - y, ν⟫ → z ∈ U) →
    (∀ z ∈ closure U ∩ closedBall y r₀, -(m * ‖z - y‖ ^ (1 + (α : ℝ))) ≤ ⟪z - y, ν⟫) →
    (∀ z ∈ frontier U ∩ ball y r₀, |⟪z - y, ν⟫| ≤ m * ‖z - y‖ ^ (1 + (α : ℝ))) →
    (∀ z ∈ frontier U ∩ ball y r₀, |w z| ≤ M * ‖z - y‖ ^ (1 + (α : ℝ))) →
    ContinuousOn w (closure U ∩ closedBall y r₀) → HarmonicOnNhd w (U ∩ ball y r₀) →
    w y = 0 → (∀ z ∈ closure U ∩ closedBall y r₀, |w z| ≤ A * r₀ ^ (1 + (α : ℝ))) →
    ∃ B : ℝ, |B| ≤ C₁ * A * r₀ ^ (α : ℝ) ∧ ∀ z ∈ closure U ∩ closedBall y r₀,
      |w z - B * ⟪z - y, ν⟫| ≤ C₂ * A * ‖z - y‖ ^ (1 + (α : ℝ))

variable (E) in
/-- **Iteration of the improvement of flatness** (abstract form): for `0 < α < 1` the bound
`IterationBound E α η δ₁ C₁ C₂` holds for some `η, δ₁ > 0` and `C₁, C₂ ≥ 0`. -/
theorem exists_iteration (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      IterationBound E α η δ₁ C₁ C₂ := by
  obtain ⟨θ, hθ0, hθ1, δ₀, hδ₀, Cb, hCb, hstep⟩ := exists_scaled_improvement E α hα1
  have ha0 : (0 : ℝ) < α := by exact_mod_cast hα0
  have ha1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  set q : ℝ := θ ^ (α : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hθ0 _
  have hq1 : q < 1 := Real.rpow_lt_one hθ0.le (by linarith) ha0
  have h1q : 0 < 1 - q := by linarith
  set η : ℝ := δ₀ * (1 - q) / (4 * (Cb + 1)) with hηdef
  have hη4 : 4 * (Cb + 1) * η = δ₀ * (1 - q) := by rw [hηdef]; field_simp
  have hη0 : 0 < η := by positivity
  have hηδ : η ≤ δ₀ / 4 := by nlinarith
  set K₁ : ℝ := Cb / (1 - q) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨η, hη0, δ₀ / 2, by positivity, K₁, hK₁0, (1 + K₁) / θ ^ 2, by positivity, ?_⟩
  intro ν y U r₀ A m M w hν hU hr₀ hA hm hM hη hMA hin hout hfrν hfrw hwc hwh hwy hbase
  rcases hA.eq_or_lt with hA0 | hApos
  · rw [← hA0] at hbase ⊢
    refine ⟨0, by simp, fun z hz ↦ ?_⟩
    have h := hbase z hz
    rw [zero_mul, abs_nonpos_iff] at h
    simp [h]
  have hsplit : ∀ s : ℝ, 0 < s → s ^ (1 + (α : ℝ)) = s * s ^ (α : ℝ) := fun s hs ↦ by
    rw [Real.rpow_add hs, Real.rpow_one]
  set r : ℕ → ℝ := fun k ↦ θ ^ k * r₀ with hr
  have hr0 : ∀ k, 0 < r k := fun k ↦ by positivity
  have hrle : ∀ k, r k ≤ r₀ := fun k ↦
    mul_le_of_le_one_left hr₀.le (pow_le_one₀ hθ0.le (by linarith))
  have hrsucc : ∀ k, r (k + 1) = θ * r k := fun k ↦ by simp only [hr, pow_succ]; ring
  have hrα : ∀ k, r k ^ (α : ℝ) = r₀ ^ (α : ℝ) * q ^ k := fun k ↦ by
    simp only [hr]
    rw [Real.mul_rpow (by positivity) hr₀.le, hq, Real.rpow_pow_comm hθ0.le]
    ring
  set X : ℝ := K₁ * A * r₀ ^ (α : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hXq : (1 - q) * X = Cb * A * r₀ ^ (α : ℝ) := by rw [hX, hK₁]; field_simp
  set Bmax : ℝ := 2 * X with hBmax
  let P : ℕ → ℝ → Prop := fun k B ↦ ∀ z ∈ closure U ∩ closedBall y (r k),
    |w z - B * ⟪z - y, ν⟫| ≤ A * r k ^ (1 + (α : ℝ))
  -- the step
  have hstep' : ∀ k B, |B| ≤ Bmax → P k B →
      ∃ b, |b| ≤ Cb ∧ P (k + 1) (B + A * r k ^ (α : ℝ) * b) := by
    intro k B hB hP
    have hs := hr0 k
    have hsr := hrle k
    have hsα : m * r k ^ (α : ℝ) ≤ η :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hsr ha0.le) hm).trans hη
    have hBm : |B| * m ≤ A * δ₀ / 2 := by
      have e1 : (1 - q) * (|B| * m) ≤ 2 * Cb * A * η := by
        calc (1 - q) * (|B| * m) ≤ (1 - q) * (Bmax * m) := by gcongr
          _ = 2 * Cb * A * (m * r₀ ^ (α : ℝ)) := by
            rw [hBmax, show (1 - q) * (2 * X * m) = 2 * m * ((1 - q) * X) by ring, hXq]; ring
          _ ≤ 2 * Cb * A * η := by gcongr
      have e2 : (1 - q) * (4 * (Cb + 1) * (|B| * m)) ≤ (1 - q) * (2 * (Cb + 1) * (A * δ₀)) := by
        calc (1 - q) * (4 * (Cb + 1) * (|B| * m)) = 4 * (Cb + 1) * ((1 - q) * (|B| * m)) := by
              ring
          _ ≤ 4 * (Cb + 1) * (2 * Cb * A * η) := by gcongr
          _ = 2 * Cb * A * (4 * (Cb + 1) * η) := by ring
          _ = 2 * Cb * A * (δ₀ * (1 - q)) := by rw [hη4]
          _ ≤ (1 - q) * (2 * (Cb + 1) * (A * δ₀)) := by
              nlinarith [mul_pos (mul_pos h1q hApos) hδ₀]
      have e3 := le_of_mul_le_mul_left e2 h1q
      have e4 : 2 * (Cb + 1) * (2 * (|B| * m)) ≤ 2 * (Cb + 1) * (A * δ₀) := by linarith
      have e5 := le_of_mul_le_mul_left e4 (by positivity)
      linarith
    set δ : ℝ := max (m * r k ^ (α : ℝ)) ((M + |B| * m) / A) with hδdef
    have hδ0 : 0 ≤ δ := le_max_of_le_left (by positivity)
    have hδ : δ ≤ δ₀ := max_le (by linarith) (by
      rw [div_le_iff₀ hApos]
      have : M ≤ δ₀ / 2 * A := hMA
      linarith)
    have hMB : M + |B| * m ≤ δ * A := (div_le_iff₀ hApos).1 (le_max_right _ _)
    have hslab : ∀ z ∈ closedBall y (r k), m * ‖z - y‖ ^ (1 + (α : ℝ)) ≤ r k * δ := by
      intro z hz
      calc m * ‖z - y‖ ^ (1 + (α : ℝ)) ≤ m * r k ^ (1 + (α : ℝ)) := by
            gcongr
            rw [← dist_eq_norm]; exact mem_closedBall.1 hz
        _ = r k * (m * r k ^ (α : ℝ)) := by rw [hsplit _ hs]; ring
        _ ≤ r k * δ := by gcongr; exact le_max_left _ _
    obtain ⟨b, hb, hz⟩ := hstep ν y U (r k) (A * r k ^ (1 + (α : ℝ))) δ
      (fun z ↦ w z - B * ⟪z - y, ν⟫) hν hU hs (by positivity) hδ0 hδ
      (fun z hz h ↦ hin z (ball_subset_ball hsr hz)
        ((hslab z (ball_subset_closedBall hz)).trans_lt h))
      (fun z hz ↦ by
        have h1 := hout z ⟨hz.1, closedBall_subset_closedBall hsr hz.2⟩
        have h2 := hslab z hz.2
        linarith)
      ((hwc.mono (inter_subset_inter_right _ (closedBall_subset_closedBall hsr))).sub
        (Continuous.continuousOn (by fun_prop)))
      (fun x hx ↦ (hwh x ⟨hx.1, ball_subset_ball hsr hx.2⟩).sub
        (harmonicAt_mul_inner_sub B ν y x))
      hP
      (fun z hz ↦ by
        have hz' : z ∈ frontier U ∩ ball y r₀ := ⟨hz.1, ball_subset_ball hsr hz.2⟩
        have h1 := hfrw z hz'
        have h2 := hfrν z hz'
        have hd : ‖z - y‖ ^ (1 + (α : ℝ)) ≤ r k ^ (1 + (α : ℝ)) := by
          gcongr
          rw [← dist_eq_norm]; exact (mem_ball.1 hz.2).le
        calc |w z - B * ⟪z - y, ν⟫| ≤ |w z| + |B| * |⟪z - y, ν⟫| := by
              rw [← abs_mul]; exact abs_sub _ _
          _ ≤ M * ‖z - y‖ ^ (1 + (α : ℝ)) + |B| * (m * ‖z - y‖ ^ (1 + (α : ℝ))) := by
              gcongr
          _ = (M + |B| * m) * ‖z - y‖ ^ (1 + (α : ℝ)) := by ring
          _ ≤ (δ * A) * r k ^ (1 + (α : ℝ)) :=
              mul_le_mul hMB hd (by positivity) (mul_nonneg hδ0 hA)
          _ = A * r k ^ (1 + (α : ℝ)) * δ := by ring)
    refine ⟨b, hb, fun z hz' ↦ ?_⟩
    rw [hrsucc] at hz' ⊢
    have h := hz z hz'
    have e : A * r k ^ (1 + (α : ℝ)) / r k = A * r k ^ (α : ℝ) := by
      rw [hsplit _ hs]; field_simp
    rw [e] at h
    rw [Real.mul_rpow hθ0.le hs.le]
    calc |w z - (B + A * r k ^ (α : ℝ) * b) * ⟪z - y, ν⟫|
        = |w z - B * ⟪z - y, ν⟫ - A * r k ^ (α : ℝ) * b * ⟪z - y, ν⟫| := by ring_nf
      _ ≤ A * r k ^ (1 + (α : ℝ)) * θ ^ (1 + (α : ℝ)) := h
      _ = A * (θ ^ (1 + (α : ℝ)) * r k ^ (1 + (α : ℝ))) := by ring
  -- the sequence
  have hS : ∀ k B, ∃ b, |b| ≤ Cb ∧
      (|B| ≤ Bmax → P k B → P (k + 1) (B + A * r k ^ (α : ℝ) * b)) := by
    intro k B
    by_cases h : |B| ≤ Bmax ∧ P k B
    · obtain ⟨b, hb, h'⟩ := hstep' k B h.1 h.2
      exact ⟨b, hb, fun _ _ ↦ h'⟩
    · exact ⟨0, by simpa using hCb, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose F hFb hF using hS
  let Bs : ℕ → ℝ := fun k ↦
    Nat.rec (motive := fun _ ↦ ℝ) 0 (fun j b ↦ b + A * r j ^ (α : ℝ) * F j b) k
  have hBs0 : Bs 0 = 0 := rfl
  have hBsS : ∀ k, Bs (k + 1) = Bs k + A * r k ^ (α : ℝ) * F k (Bs k) := fun k ↦ rfl
  have hinc : ∀ k, dist (Bs k) (Bs (k + 1)) ≤ Cb * A * r₀ ^ (α : ℝ) * q ^ k := by
    intro k
    rw [hBsS, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_mul, abs_mul, abs_of_pos hApos,
      abs_of_pos (Real.rpow_pos_of_pos (hr0 k) _), hrα]
    calc A * (r₀ ^ (α : ℝ) * q ^ k) * |F k (Bs k)| ≤ A * (r₀ ^ (α : ℝ) * q ^ k) * Cb := by
          gcongr; exact hFb _ _
      _ = _ := by ring
  obtain ⟨Binf, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q _ hq1 hinc)
  have hdist : ∀ k, |Bs k - Binf| ≤ X * q ^ k := fun k ↦ by
    rw [← Real.dist_eq]
    refine (dist_le_of_le_geometric_of_tendsto q _ hq1 hinc hlim k).trans (le_of_eq ?_)
    rw [hX, hK₁]; field_simp
  have hBinf : |Binf| ≤ X := by
    have h := hdist 0
    rwa [hBs0, zero_sub, abs_neg, pow_zero, mul_one] at h
  have hBk : ∀ k, |Bs k| ≤ Bmax := fun k ↦ by
    have h1 := hdist k
    have h2 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have h3 := abs_sub_abs_le_abs_sub (Bs k) Binf
    have h4 : X * q ^ k ≤ X := mul_le_of_le_one_right hX0 h2
    rw [hBmax]; linarith
  have hP : ∀ k, P k (Bs k) := by
    intro k
    induction k with
    | zero =>
      intro z hz
      have hr0' : r 0 = r₀ := by simp [hr]
      rw [hr0'] at hz ⊢
      rw [hBs0, zero_mul, sub_zero]
      exact hbase z hz
    | succ k ih =>
      rw [hBsS]
      exact hF k (Bs k) (hBk k) ih
  -- conclusion
  refine ⟨Binf, by rw [hX] at hBinf; linarith, fun z hz ↦ ?_⟩
  by_cases hzy : z = y
  · rw [hzy, hwy, sub_self, inner_zero_left, mul_zero, sub_zero, abs_zero]
    positivity
  have hd : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy)
  have hdr : ‖z - y‖ ≤ r₀ := by rw [← dist_eq_norm]; exact mem_closedBall.1 hz.2
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (div_pos hd hr₀)
    ((div_le_one hr₀).2 hdr) hθ0 (by linarith)
  have hdk : ‖z - y‖ ≤ r k := by
    rw [div_le_iff₀ hr₀] at hk2; exact hk2
  have hkd : θ * r k < ‖z - y‖ := by
    rw [lt_div_iff₀ hr₀] at hk1; rw [← hrsucc]; exact hk1
  have h1 := hP k z ⟨hz.1, by rw [mem_closedBall, dist_eq_norm]; exact hdk⟩
  have h2 := hdist k
  have hτ : |⟪z - y, ν⟫| ≤ ‖z - y‖ := by
    have := abs_real_inner_le_norm (z - y) ν
    rwa [hν, mul_one] at this
  have hrk := hr0 k
  have hXk : X * q ^ k = K₁ * A * r k ^ (α : ℝ) := by rw [hrα, hX]; ring
  have hrk1 : r k ^ (1 + (α : ℝ)) ≤ (θ ^ 2)⁻¹ * ‖z - y‖ ^ (1 + (α : ℝ)) := by
    have hθi : 1 ≤ θ⁻¹ := one_le_inv₀ hθ0 |>.2 (by linarith)
    have h := rpow_one_add_mul_le (a := α) hθi hd.le ha1
    have hle : r k ≤ θ⁻¹ * ‖z - y‖ := by
      rw [le_inv_mul_iff₀ hθ0]; exact hkd.le
    calc r k ^ (1 + (α : ℝ)) ≤ (θ⁻¹ * ‖z - y‖) ^ (1 + (α : ℝ)) := by gcongr
      _ ≤ θ⁻¹ ^ 2 * ‖z - y‖ ^ (1 + (α : ℝ)) := h
      _ = (θ ^ 2)⁻¹ * ‖z - y‖ ^ (1 + (α : ℝ)) := by rw [inv_pow]
  have hdecomp : w z - Binf * ⟪z - y, ν⟫ =
      (w z - Bs k * ⟪z - y, ν⟫) + (Bs k - Binf) * ⟪z - y, ν⟫ := by ring
  calc |w z - Binf * ⟪z - y, ν⟫|
      ≤ |w z - Bs k * ⟪z - y, ν⟫| + |Bs k - Binf| * |⟪z - y, ν⟫| := by
        rw [hdecomp, ← abs_mul]; exact abs_add_le _ _
    _ ≤ A * r k ^ (1 + (α : ℝ)) + X * q ^ k * r k := by
        gcongr
        exact hτ.trans hdk
    _ = (1 + K₁) * A * r k ^ (1 + (α : ℝ)) := by rw [hXk, hsplit _ hrk]; ring
    _ ≤ (1 + K₁) * A * ((θ ^ 2)⁻¹ * ‖z - y‖ ^ (1 + (α : ℝ))) := by gcongr
    _ = (1 + K₁) / θ ^ 2 * A * ‖z - y‖ ^ (1 + (α : ℝ)) := by ring

end BasicElliptic.Graph
