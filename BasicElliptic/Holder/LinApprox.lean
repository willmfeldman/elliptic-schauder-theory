/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Defs.Holder
public import BasicElliptic.Holder.Algebra
public import BasicElliptic.Poly.Bridge
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# First-order expansions and a corkscrew condition give `C^{1,α}`

Let `S ⊆ T` be sets in a finite-dimensional real normed space `E`, `u : E → ℝ`, and
`Λ : E → (E →L[ℝ] ℝ)`. Suppose that

* (expansion, `BasicElliptic.LinApproxOn α A ρ₀ u Λ S T`) for `p ∈ S`, `q ∈ T`,
  `‖q - p‖ < ρ₀`: `|u q - u p - Λ p (q - p)| ≤ A ‖q - p‖^{1+α}`;
* (corkscrew, `BasicElliptic.CorkscrewIn κ ρ₀ S T`) for `p ∈ S` and `0 < s ≤ ρ₀` there is a
  ball `ball c (κ s) ⊆ T ∩ ball p s`.

Then, for `0 < α ≤ 1`, `A ≥ 0`, `0 < κ`:

* `LinApproxOn.hasFDerivWithinAt`: `HasFDerivWithinAt u (Λ p) T p` for `p ∈ S`;
* `CorkscrewIn.uniqueDiffWithinAt`: `UniqueDiffWithinAt ℝ T p` for `p ∈ S`, hence
  `LinApproxOn.fderivWithin_eq`: `fderivWithin ℝ u T p = Λ p`;
* `LinApproxOn.norm_sub_le`: `‖Λ p - Λ q‖ ≤ 18 / κ * A * ‖p - q‖^α` for `p, q ∈ S`,
  `‖p - q‖ ≤ ρ₀ / 4`;
* `LinApproxOn.holderOnWith`: if also `‖Λ p‖ ≤ B` on `S`, then `Λ` is `α`-Hölder on `S` with
  constant `linApproxHolderConst α A B ρ₀ κ = max (18 / κ * A) (2 B (4 / ρ₀)^α)`;
* `LinApproxOn.fderivWithin_holder`: the packaged form, for the derivative
  `fderivWithin ℝ u T`;
* `contDiffHolderOn_one_of_linApprox`: when `T = S`, `ContDiffHolderOn 1 α u S`, with
  `fderivWithin ℝ u S = Λ` on `S` and `[Du]_{α,S} ≤ linApproxHolderConst α A B ρ₀ κ`.

This is the degree-one analogue of `contDiffOn_two_of_polyApprox`, with convexity replaced by
the corkscrew condition.

## Proof

* Derivative: `hasFDerivWithinAt_of_norm_le_rpow`, since `1 + α > 1`.
* Uniqueness: let `s_n = ρ₀ / (n + 1)` and `ball c_n (κ s_n) ⊆ T ∩ ball p s_n`. The rescaled
  centres `w_n = (c_n - p) / s_n` lie in the closed unit ball, so a subsequence converges to
  some `w`; every `v` with `‖v - w‖ < κ / 2` then has `p + s_n v ∈ T` along that subsequence,
  so `ball w (κ / 2)` lies in the tangent cone of `T` at `p`, whose span is therefore `⊤`.
* Local Hölder: for `d = ‖p - q‖ > 0` take the corkscrew ball `ball c (2 κ d)` at scale `2 d`.
  On it both expansions apply (`‖z - p‖ < 2 d`, `‖z - q‖ < 3 d < ρ₀`), so the affine map
  `z ↦ (u p + Λ p (z - p)) - (u q + Λ q (z - q))` is bounded there by `2 A (3 d)^{1+α}`.
  Evaluating at `c ± κ d v / ‖v‖` gives `|(Λ p - Λ q) v| ≤ 18 / κ · A d^α ‖v‖`.
* Global Hölder: for `‖p - q‖ > ρ₀ / 4`, `‖Λ p - Λ q‖ ≤ 2 B ≤ 2 B (4 ‖p - q‖ / ρ₀)^α`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001 (background on Hölder spaces; the argument here is elementary).
-/

@[expose] public noncomputable section

open Set Metric Filter Topology
open scoped NNReal

namespace BasicElliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform pointwise first-order expansions: at every `p ∈ S`, the affine map
`q ↦ u p + Λ p (q - p)` approximates `u` on `T ∩ ball p ρ₀` to order `1 + α`, with constant `A`. -/
def LinApproxOn (α : ℝ≥0) (A ρ₀ : ℝ) (u : E → ℝ) (Λ : E → E →L[ℝ] ℝ) (S T : Set E) : Prop :=
  ∀ p ∈ S, ∀ q ∈ T, ‖q - p‖ < ρ₀ → |u q - u p - Λ p (q - p)| ≤ A * ‖q - p‖ ^ (1 + (α : ℝ))

/-- Uniform corkscrew condition: at every `p ∈ S` and every scale `0 < s ≤ ρ₀`, the set
`T ∩ ball p s` contains a ball of radius `κ s`. -/
def CorkscrewIn (κ ρ₀ : ℝ) (S T : Set E) : Prop :=
  ∀ p ∈ S, ∀ s, 0 < s → s ≤ ρ₀ → ∃ c, ball c (κ * s) ⊆ T ∩ ball p s

/-- The global Hölder constant `max (18 / κ * A) (2 B (4 / ρ₀)^α)` of
`LinApproxOn.holderOnWith`. -/
def linApproxHolderConst (α : ℝ≥0) (A B ρ₀ κ : ℝ) : ℝ :=
  max (18 / κ * A) (2 * B * (4 / ρ₀) ^ (α : ℝ))

/-- **Uniqueness of derivatives** from the corkscrew condition (`E` finite-dimensional): the
tangent cone of `T` at `p ∈ S` contains a ball, so `UniqueDiffWithinAt ℝ T p`. -/
theorem CorkscrewIn.uniqueDiffWithinAt [FiniteDimensional ℝ E] {κ ρ₀ : ℝ} {S T : Set E}
    (h : CorkscrewIn κ ρ₀ S T) (hκ : 0 < κ) (hρ : 0 < ρ₀) {p : E} (hp : p ∈ S) :
    UniqueDiffWithinAt ℝ T p := by
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ → ℝ, s = fun n : ℕ ↦ ρ₀ / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hs0 : ∀ n, 0 < s n := fun n ↦ by rw [hsdef]; positivity
  have hsρ : ∀ n, s n ≤ ρ₀ := fun n ↦ by
    rw [hsdef]; exact div_le_self hρ.le (by linarith [n.cast_nonneg (α := ℝ)])
  have hstend : Tendsto s atTop (𝓝 0) := by
    rw [hsdef]
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ρ₀
  choose c hc using fun n ↦ h p hp (s n) (hs0 n) (hsρ n)
  set w : ℕ → E := fun n ↦ (s n)⁻¹ • (c n - p) with hwdef
  have hcw : ∀ n, c n = p + s n • w n := fun n ↦ by
    simp only [hwdef, smul_smul, mul_inv_cancel₀ (hs0 n).ne', one_smul]; abel
  have hw : ∀ n, w n ∈ closedBall (0 : E) 1 := by
    intro n
    have hcn : c n ∈ ball p (s n) := by
      have := hc n (mem_ball_self (by have := hs0 n; positivity))
      exact this.2
    rw [mem_closedBall, dist_zero_right, hwdef, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos (hs0 n), inv_mul_le_iff₀ (hs0 n), mul_one, ← dist_eq_norm]
    exact (mem_ball.1 hcn).le
  obtain ⟨w₀, -, φ, hφ, hφt⟩ := (isCompact_closedBall (0 : E) 1).tendsto_subseq hw
  have hball : ball w₀ (κ / 2) ⊆ tangentConeAt ℝ T p := by
    intro v hv
    have hv' : dist v w₀ < κ / 2 := hv
    refine mem_tangentConeAt_of_add_smul_mem (l := atTop) (c := fun n ↦ s (φ n)) ?_ ?_
    · rw [tendsto_nhdsWithin_iff]
      exact ⟨hstend.comp hφ.tendsto_atTop,
        Eventually.of_forall fun n ↦ (hs0 (φ n)).ne'⟩
    · filter_upwards [hφt.eventually (ball_mem_nhds w₀ (half_pos hκ))] with n hn
      have hn' : dist (w (φ n)) w₀ < κ / 2 := hn
      have hlt : ‖v - w (φ n)‖ < κ := by
        rw [← dist_eq_norm]
        linarith [dist_triangle_right v (w (φ n)) w₀]
      refine (hc (φ n) ?_).1
      rw [mem_ball, dist_eq_norm, hcw, show p + s (φ n) • v - (p + s (φ n) • w (φ n)) =
        s (φ n) • (v - w (φ n)) by rw [smul_sub]; abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hs0 _), mul_comm κ]
      exact mul_lt_mul_of_pos_left hlt (hs0 _)
  have hspan : Submodule.span ℝ (tangentConeAt ℝ T p) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨w₀, interior_mono (hball.trans Submodule.subset_span) ?_⟩
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self (half_pos hκ)
  refine ⟨by simp [hspan], mem_closure_of_nonempty_tangentConeAt ⟨w₀, hball ?_⟩⟩
  exact mem_ball_self (half_pos hκ)

/-- `CorkscrewIn κ ρ₀ S S` makes `S` a set of unique differentiability. -/
theorem CorkscrewIn.uniqueDiffOn [FiniteDimensional ℝ E] {κ ρ₀ : ℝ} {S : Set E}
    (h : CorkscrewIn κ ρ₀ S S) (hκ : 0 < κ) (hρ : 0 < ρ₀) : UniqueDiffOn ℝ S :=
  fun _ hp ↦ h.uniqueDiffWithinAt hκ hρ hp

namespace LinApproxOn

variable {α : ℝ≥0} {A ρ₀ : ℝ} {u : E → ℝ} {Λ : E → E →L[ℝ] ℝ} {S T : Set E}

/-- **First derivative.** The expansion gives `HasFDerivWithinAt u (Λ p) T p` at `p ∈ S`. -/
theorem hasFDerivWithinAt (h : LinApproxOn α A ρ₀ u Λ S T) (hα : 0 < α) (hρ : 0 < ρ₀)
    {p : E} (hp : p ∈ S) : HasFDerivWithinAt u (Λ p) T p := by
  refine hasFDerivWithinAt_of_norm_le_rpow (δ := ρ₀ / 2) (K := A) (half_pos hρ)
    (by exact_mod_cast hα) fun q hq hqd ↦ ?_
  rw [Real.norm_eq_abs]
  exact h p hp q hq (by linarith)

/-- With the corkscrew condition, the within-derivative of `u` on `T` at `p ∈ S` is `Λ p`. -/
theorem fderivWithin_eq [FiniteDimensional ℝ E] {κ : ℝ} (h : LinApproxOn α A ρ₀ u Λ S T)
    (hc : CorkscrewIn κ ρ₀ S T) (hα : 0 < α) (hρ : 0 < ρ₀) (hκ : 0 < κ) {p : E} (hp : p ∈ S) :
    fderivWithin ℝ u T p = Λ p :=
  (h.hasFDerivWithinAt hα hρ hp).fderivWithin (hc.uniqueDiffWithinAt hκ hρ hp)

/-- **Local Hölder bound** of the slopes: for `p, q ∈ S` with `‖p - q‖ ≤ ρ₀ / 4`,
`‖Λ p - Λ q‖ ≤ 18 / κ * A * ‖p - q‖^α`. -/
theorem norm_sub_le {κ : ℝ} (h : LinApproxOn α A ρ₀ u Λ S T) (hc : CorkscrewIn κ ρ₀ S T)
    (hα1 : α ≤ 1) (hA : 0 ≤ A) (hκ : 0 < κ) {p q : E} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : ‖p - q‖ ≤ ρ₀ / 4) : ‖Λ p - Λ q‖ ≤ 18 / κ * A * ‖p - q‖ ^ (α : ℝ) := by
  obtain ⟨d, hd⟩ : ∃ d, d = ‖p - q‖ := ⟨_, rfl⟩
  rw [← hd] at hpq ⊢
  rcases (show 0 ≤ d by rw [hd]; positivity).eq_or_lt with h0 | hd0
  · have : p = q := sub_eq_zero.1 (norm_eq_zero.1 (by rw [← hd, ← h0]))
    subst this
    simp only [sub_self, norm_zero]
    positivity
  have hρ : 0 < ρ₀ := by linarith
  obtain ⟨c, hcb⟩ := hc p hp (2 * d) (by positivity) (by linarith)
  have hα1' : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hα0 : (0 : ℝ) ≤ α := α.coe_nonneg
  -- both expansions on the corkscrew ball, with a common bound
  have hpow : (3 * d) ^ (1 + (α : ℝ)) ≤ 9 * d * d ^ (α : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hd0.le, Real.rpow_add hd0, Real.rpow_one]
    have : (3 : ℝ) ^ (1 + (α : ℝ)) ≤ 9 := by
      calc (3 : ℝ) ^ (1 + (α : ℝ)) ≤ 3 ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 9 := by norm_num
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ d * d ^ (α : ℝ))
    linarith
  have hbd : ∀ z ∈ ball c (κ * (2 * d)),
      |u z - u p - Λ p (z - p)| ≤ A * (3 * d) ^ (1 + (α : ℝ)) ∧
        |u z - u q - Λ q (z - q)| ≤ A * (3 * d) ^ (1 + (α : ℝ)) := by
    intro z hz
    obtain ⟨hzT, hzp⟩ := hcb hz
    rw [mem_ball, dist_eq_norm] at hzp
    have hzq : ‖z - q‖ < 3 * d := by
      calc ‖z - q‖ = ‖(z - p) + (p - q)‖ := by congr 1; abel
        _ ≤ ‖z - p‖ + ‖p - q‖ := norm_add_le _ _
        _ < 3 * d := by linarith
    have mono : ∀ x : ℝ, 0 ≤ x → x < 3 * d → x ^ (1 + (α : ℝ)) ≤ (3 * d) ^ (1 + (α : ℝ)) :=
      fun x hx hx3 ↦ Real.rpow_le_rpow hx hx3.le (by linarith)
    refine ⟨(h p hp z hzT (by linarith)).trans ?_, (h q hq z hzT (by linarith)).trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (mono _ (norm_nonneg _) (by linarith)) hA
    · exact mul_le_mul_of_nonneg_left (mono _ (norm_nonneg _) hzq) hA
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  set t := κ * d / ‖v‖ with ht
  have ht0 : 0 < t := by positivity
  have htv : t * ‖v‖ = κ * d := by rw [ht]; field_simp
  have hmem : ∀ σ : ℝ, |σ| = 1 → c + (σ * t) • v ∈ ball c (κ * (2 * d)) := by
    intro σ hσ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hσ,
      abs_of_pos ht0, one_mul, htv]
    nlinarith
  obtain ⟨a1, b1⟩ := hbd _ (hmem 1 (by simp))
  obtain ⟨a2, b2⟩ := hbd _ (hmem (-1) (by simp))
  have key : (2 * t) * ((Λ p - Λ q) v) =
      ((u (c + (1 * t) • v) - u q - Λ q (c + (1 * t) • v - q)) -
        (u (c + (1 * t) • v) - u p - Λ p (c + (1 * t) • v - p))) -
      ((u (c + (-1 * t) • v) - u q - Λ q (c + (-1 * t) • v - q)) -
        (u (c + (-1 * t) • v) - u p - Λ p (c + (-1 * t) • v - p))) := by
    simp only [map_sub, map_add, map_smul, smul_eq_mul, sub_apply]
    ring
  have habs : (2 * t) * |(Λ p - Λ q) v| ≤ 4 * (A * (3 * d) ^ (1 + (α : ℝ))) := by
    rw [← abs_of_pos (by positivity : 0 < 2 * t), ← abs_mul, key, abs_le]
    obtain ⟨a1l, a1r⟩ := abs_le.1 a1
    obtain ⟨b1l, b1r⟩ := abs_le.1 b1
    obtain ⟨a2l, a2r⟩ := abs_le.1 a2
    obtain ⟨b2l, b2r⟩ := abs_le.1 b2
    constructor <;> linarith
  rw [Real.norm_eq_abs]
  have h2t : 2 * t = 2 * κ * d / ‖v‖ := by rw [ht]; ring
  rw [h2t, div_mul_eq_mul_div, div_le_iff₀ hv0] at habs
  -- `2 κ d |ℓ v| ≤ 4 A (3d)^{1+α} ‖v‖ ≤ 36 A d d^α ‖v‖`
  have h36 : 2 * κ * d * |(Λ p - Λ q) v| ≤ 2 * κ * d * (18 / κ * A * d ^ (α : ℝ) * ‖v‖) := by
    calc 2 * κ * d * |(Λ p - Λ q) v| ≤ 4 * (A * (3 * d) ^ (1 + (α : ℝ))) * ‖v‖ := habs
      _ ≤ 4 * (A * (9 * d * d ^ (α : ℝ))) * ‖v‖ := by gcongr
      _ = 2 * κ * d * (18 / κ * A * d ^ (α : ℝ) * ‖v‖) := by field_simp; ring
  exact le_of_mul_le_mul_left h36 (by positivity)

/-- **Global Hölder bound** of the slopes on `S`, given the bound `‖Λ p‖ ≤ B` on `S`:
`Λ` is `α`-Hölder on `S` with constant `linApproxHolderConst α A B ρ₀ κ`. -/
theorem holderOnWith {κ B : ℝ} (h : LinApproxOn α A ρ₀ u Λ S T) (hc : CorkscrewIn κ ρ₀ S T)
    (hα1 : α ≤ 1) (hρ : 0 < ρ₀) (hA : 0 ≤ A) (hκ : 0 < κ) (hB : ∀ p ∈ S, ‖Λ p‖ ≤ B) :
    HolderOnWith (Real.toNNReal (linApproxHolderConst α A B ρ₀ κ)) α Λ S := by
  refine holderOnWith_of_dist_le (le_max_of_le_left (by positivity)) fun p hp q hq ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hα0 : (0 : ℝ) ≤ α := α.coe_nonneg
  rcases le_or_gt ‖p - q‖ (ρ₀ / 4) with hpq | hpq
  · exact (h.norm_sub_le hc hα1 hA hκ hp hq hpq).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p hp)
    have h1 : 1 ≤ (4 / ρ₀) ^ (α : ℝ) * ‖p - q‖ ^ (α : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
      refine Real.one_le_rpow ?_ hα0
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
      linarith
    calc ‖Λ p - Λ q‖ ≤ ‖Λ p‖ + ‖Λ q‖ := _root_.norm_sub_le _ _
      _ ≤ 2 * B := by linarith [hB p hp, hB q hq]
      _ ≤ 2 * B * ((4 / ρ₀) ^ (α : ℝ) * ‖p - q‖ ^ (α : ℝ)) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = 2 * B * (4 / ρ₀) ^ (α : ℝ) * ‖p - q‖ ^ (α : ℝ) := by ring
      _ ≤ linApproxHolderConst α A B ρ₀ κ * ‖p - q‖ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The Hölder seminorm of the slopes on `S` is at most `linApproxHolderConst α A B ρ₀ κ`. -/
theorem holderSeminormOn_le {κ B : ℝ} (h : LinApproxOn α A ρ₀ u Λ S T)
    (hc : CorkscrewIn κ ρ₀ S T) (hα1 : α ≤ 1) (hρ : 0 < ρ₀) (hA : 0 ≤ A) (hκ : 0 < κ)
    (hB : ∀ p ∈ S, ‖Λ p‖ ≤ B) :
    holderSeminormOn α Λ S ≤ linApproxHolderConst α A B ρ₀ κ :=
  (holderSeminormOn_le_of_holderOnWith (h.holderOnWith hc hα1 hρ hA hκ hB)).trans
    (Real.coe_toNNReal _ (le_max_of_le_left (by positivity))).le

/-- **Packaged form.** Under the expansion and corkscrew hypotheses (with
`‖Λ p‖ ≤ B` on `S`), `u` has within-`T` derivative `Λ p` at every `p ∈ S`,
`fderivWithin ℝ u T = Λ` on `S`, and `fderivWithin ℝ u T` is `α`-Hölder (hence continuous) on
`S` with constant `linApproxHolderConst α A B ρ₀ κ`. -/
theorem fderivWithin_holder [FiniteDimensional ℝ E] {κ B : ℝ} (h : LinApproxOn α A ρ₀ u Λ S T)
    (hc : CorkscrewIn κ ρ₀ S T) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ₀) (hA : 0 ≤ A)
    (hκ : 0 < κ) (hB : ∀ p ∈ S, ‖Λ p‖ ≤ B) :
    (∀ p ∈ S, HasFDerivWithinAt u (Λ p) T p) ∧ EqOn (fderivWithin ℝ u T) Λ S ∧
      HolderOnWith (Real.toNNReal (linApproxHolderConst α A B ρ₀ κ)) α
        (fderivWithin ℝ u T) S ∧
      holderSeminormOn α (fderivWithin ℝ u T) S ≤ linApproxHolderConst α A B ρ₀ κ ∧
      ContinuousOn (fderivWithin ℝ u T) S := by
  have heq : EqOn (fderivWithin ℝ u T) Λ S := fun p hp ↦ h.fderivWithin_eq hc hα0 hρ hκ hp
  have hΛ := h.holderOnWith hc hα1 hρ hA hκ hB
  have hH : HolderOnWith (Real.toNNReal (linApproxHolderConst α A B ρ₀ κ)) α
      (fderivWithin ℝ u T) S := fun x hx y hy ↦ by
    rw [heq hx, heq hy]; exact hΛ x hx y hy
  refine ⟨fun p hp ↦ h.hasFDerivWithinAt hα0 hρ hp, heq, hH, ?_, hH.continuousOn hα0⟩
  exact (holderSeminormOn_le_of_holderOnWith hH).trans
    (Real.coe_toNNReal _ (le_max_of_le_left (by positivity))).le

end LinApproxOn

/-- **The first-order bridge.** If `u` has uniform pointwise first-order expansions of order
`1 + α` within `S`, `S` satisfies the corkscrew condition in itself, and the slopes are bounded
by `B` on `S`, then `u` is `C^{1,α}` on `S` (derivatives within `S`), `fderivWithin ℝ u S = Λ`
on `S`, and `[Du]_{α,S} ≤ linApproxHolderConst α A B ρ₀ κ`. -/
theorem contDiffHolderOn_one_of_linApprox [FiniteDimensional ℝ E] {S : Set E} {u : E → ℝ}
    {Λ : E → E →L[ℝ] ℝ} {α : ℝ≥0} {A B ρ₀ κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ₀)
    (hA : 0 ≤ A) (hκ : 0 < κ) (h : LinApproxOn α A ρ₀ u Λ S S) (hc : CorkscrewIn κ ρ₀ S S)
    (hB : ∀ p ∈ S, ‖Λ p‖ ≤ B) :
    ContDiffHolderOn 1 α u S ∧ EqOn (fderivWithin ℝ u S) Λ S ∧
      holderSeminormOn α (fderivWithin ℝ u S) S ≤ linApproxHolderConst α A B ρ₀ κ := by
  have hU : UniqueDiffOn ℝ S := hc.uniqueDiffOn hκ hρ
  obtain ⟨hd, heq, hH, hsn, hcont⟩ := h.fderivWithin_holder hc hα0 hα1 hρ hA hκ hB
  have hC1 : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) u S := by
    rw [show ((1 : ℕ) : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderivWithin hU]
    exact ⟨fun p hp ↦ (hd p hp).differentiableWithinAt, by simp, contDiffOn_zero.2 hcont⟩
  refine ⟨⟨hC1, (linApproxHolderConst α A B ρ₀ κ).toNNReal,
    holderOnWith_iff_dist_le.2 fun p hp q hq ↦ ?_⟩, heq, hsn⟩
  calc dist (iteratedFDerivWithin ℝ 1 u S p) (iteratedFDerivWithin ℝ 1 u S q)
      ≤ dist (fderivWithin ℝ u S p) (fderivWithin ℝ u S q) := by
        rw [dist_eq_norm, dist_eq_norm]
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
        rw [sub_apply, iteratedFDerivWithin_one_apply (hU p hp),
          iteratedFDerivWithin_one_apply (hU q hq), Fin.prod_univ_one,
          ← sub_apply]
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := hH.dist_le hp hq

end BasicElliptic
