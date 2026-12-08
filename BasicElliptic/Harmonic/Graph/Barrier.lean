/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Harmonic.MaxPrinciple

/-!
# The flat-slab barrier

Let `E` be a finite-dimensional real inner product space, `d = dim E`, and `ν` a unit vector. Let
`D ⊆ E` be open, and suppose that near `c`, the closure of `D` lies above the slab
`{⟪· - c, ν⟫ ≥ -δ R}`. A function `u`, continuous on `closure D ∩ closedBall c R`, harmonic in
`D ∩ ball c R`, with `|u| ≤ M` and `|u| ≤ δ M` on `frontier D ∩ ball c R`, grows at most
linearly away from the slab:

* `BasicElliptic.Graph.abs_le_of_slab_ball`: for `x ∈ closure D ∩ ball c (R / 2)`,
  `|u x| ≤ slabConst E * (max ⟪x - c, ν⟫ 0 / R + δ) * M`.
* `BasicElliptic.Graph.abs_le_of_slab`: the normalized case `c = 0`, `R = 1`, `M = 1`.
* `BasicElliptic.Graph.slabConst`: the constant `8 d + 4`.
* `BasicElliptic.Graph.laplacian_quadratic_inner`: `Δ` of a quadratic polynomial in `⟪ν, ·⟫`.

Only the outer containment `closure D ⊆ {⟪· - c, ν⟫ ≥ -δ R}` is needed: no inner containment
`{⟪· - c, ν⟫ > δ R} ⊆ D` and no smallness of `δ`.

## Proof

Fix `x`, write `s = ⟪x - c, ν⟫` and take the foot point `z = x - s ν`, so `‖z - c‖ < R / 2` and
`ball z (R / 2) ⊆ ball c R`. With `τ(w) = ⟪w - c, ν⟫ / R` the quadratic
`ψ(w) = (1 + 8d) δ + 4 d τ(w) + 4 ‖w - z‖² / R² - 4 d τ(w)²` has `Δψ = 8d / R² - 8d / R² = 0`.
On `closure D ∩ closedBall c R` we have `-δ ≤ τ ≤ 1`, hence `8δ + 4τ - 4τ² ≥ 0` and
`ψ ≥ δ + 4 ‖· - z‖² / R²`. So `|u| ≤ M ψ` on `frontier (D ∩ ball z (R / 2))`: on the spherical
part `ψ ≥ 1`, and elsewhere the point lies on `frontier D` where `|u| ≤ δ M ≤ M ψ`. The maximum
principle (`le_of_harmonic_boundary`) applied to `±u` gives `|u x| ≤ M ψ(x)`, and
`ψ(x) = (1 + 8d) δ + 4 d σ + 4 (1 - d) σ² ≤ (8d + 4) (max σ 0 + δ)` with `σ = s / R`.
If `x ∉ D` then `x ∈ frontier D` and the bound is immediate.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §2.8 (barriers) and §8.11.
* L. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995 (flat-boundary
  barriers).
-/

open InnerProductSpace Metric Module Set Filter Topology
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public noncomputable section

namespace BasicElliptic.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The Laplacian of the barrier -/

/-- `Δ (a + b (⟪ν, ·⟫ - m) + e (⟪ν, ·⟫ - m)²) = 2 e ‖ν‖²`. -/
theorem laplacian_quadratic_inner (ν : E) (a b e m : ℝ) (x : E) :
    Δ (fun w : E ↦ a + b * (⟪ν, w⟫ - m) + e * (⟪ν, w⟫ - m) ^ 2) x = 2 * e * ‖ν‖ ^ 2 := by
  set ℓ : E →L[ℝ] ℝ := innerSL ℝ ν with hℓ
  have hℓw : ∀ w, ℓ w = ⟪ν, w⟫ := fun w ↦ rfl
  set g : E → ℝ := fun w ↦ a + b * (⟪ν, w⟫ - m) + e * (⟪ν, w⟫ - m) ^ 2 with hg
  have h1 : ∀ y, HasFDerivAt (fun w ↦ ⟪ν, w⟫ - m) ℓ y := fun y ↦ ℓ.hasFDerivAt.sub_const m
  have hD : ∀ y, HasFDerivAt g ((b + 2 * e * (⟪ν, y⟫ - m)) • ℓ) y := by
    intro y
    convert ((hasFDerivAt_const a y).add ((h1 y).const_mul b)).add
      (((h1 y).pow 2).const_mul e) using 1
    ext v
    simp [hℓw]
    ring
  have hgd : fderiv ℝ g = fun y ↦ (b + 2 * e * (⟪ν, y⟫ - m)) • ℓ :=
    funext fun y ↦ (hD y).fderiv
  have hcd : ContDiff ℝ 2 g := by
    have hp : ContDiff ℝ 2 fun w ↦ ⟪ν, w⟫ - m := ℓ.contDiff.sub contDiff_const
    exact (contDiff_const.add (contDiff_const.mul hp)).add (contDiff_const.mul (hp.pow 2))
  rw [ViscositySolns.Analysis.laplacian_eq_sum_fderiv_fderiv (stdOrthonormalBasis ℝ E) hcd x]
  have hD2 : ∀ v : E, HasFDerivAt (fun y ↦ fderiv ℝ g y v) ((2 * e * ℓ v) • ℓ) x := by
    intro v
    simp only [hgd, smul_apply, smul_eq_mul]
    convert ((((h1 x).const_mul (2 * e)).const_add b).mul_const (ℓ v)) using 1
    ext w
    simp [hℓw]
    ring
  simp_rw [fun v ↦ (hD2 v).fderiv, smul_apply, smul_eq_mul, hℓw]
  rw [show ∑ i, 2 * e * ⟪ν, stdOrthonormalBasis ℝ E i⟫ * ⟪ν, stdOrthonormalBasis ℝ E i⟫ =
      2 * e * ∑ i, ⟪ν, stdOrthonormalBasis ℝ E i⟫ ^ 2 by
    rw [Finset.mul_sum]; congr 1; ext i; ring]
  rw [OrthonormalBasis.sum_sq_inner_left]

/-- The flat-slab barrier
`ψ(w) = (1 + 8d) δ + 4 d τ + 4 ‖w - z‖² / R² - 4 d τ²`, `τ = ⟪w - c, ν⟫ / R`. -/
private def slabBarrier (ν c z : E) (R δ : ℝ) (w : E) : ℝ :=
  (1 + 8 * finrank ℝ E) * δ + 4 * finrank ℝ E * (⟪w - c, ν⟫ / R) + 4 * ‖w - z‖ ^ 2 / R ^ 2 -
    4 * finrank ℝ E * (⟪w - c, ν⟫ / R) ^ 2

omit [FiniteDimensional ℝ E] in
private theorem continuous_slabBarrier (ν c z : E) (R δ : ℝ) :
    Continuous (slabBarrier ν c z R δ) := by
  unfold slabBarrier
  fun_prop

private theorem harmonicOnNhd_slabBarrier {ν : E} (hν : ‖ν‖ = 1) (c z : E) {R : ℝ}
    (hR : R ≠ 0) (δ : ℝ) (s : Set E) : HarmonicOnNhd (slabBarrier ν c z R δ) s := by
  set d : ℝ := (finrank ℝ E : ℝ) with hd
  set g : E → ℝ := fun w ↦ (1 + 8 * d) * δ + 4 * d / R * (⟪ν, w⟫ - ⟪ν, c⟫) +
    (-(4 * d / R ^ 2)) * (⟪ν, w⟫ - ⟪ν, c⟫) ^ 2 with hg
  set q : E → ℝ := fun w ↦ ‖w - z‖ ^ 2 with hq
  have he : slabBarrier ν c z R δ = g + (4 / R ^ 2) • q := by
    funext w
    simp only [slabBarrier, hg, hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hd,
      real_inner_comm ν, inner_sub_right]
    field_simp
    ring
  have hgc : ContDiff ℝ 2 g := by
    have hp : ContDiff ℝ 2 fun w ↦ ⟪ν, w⟫ - ⟪ν, c⟫ :=
      (innerSL ℝ ν).contDiff.sub contDiff_const
    exact (contDiff_const.add (contDiff_const.mul hp)).add (contDiff_const.mul (hp.pow 2))
  have hqc : ContDiff ℝ 2 q := (contDiff_norm_sub_sq z).of_le (by norm_cast)
  have hc : ContDiff ℝ 2 (g + (4 / R ^ 2) • q) := hgc.add (hqc.const_smul (4 / R ^ 2))
  have hΔ : ∀ x, Δ (g + (4 / R ^ 2) • q) x = 0 := by
    intro x
    have hq2 : ContDiffAt ℝ 2 ((4 / R ^ 2) • q) x := hqc.contDiffAt.const_smul (4 / R ^ 2)
    rw [hgc.contDiffAt.laplacian_add hq2,
      laplacian_smul _ hqc.contDiffAt, hg, laplacian_quadratic_inner, hq,
      laplacian_norm_sub_sq, hν, smul_eq_mul]
    field_simp
    ring
  rw [he]
  intro x _
  exact ⟨hc.contDiffAt, Filter.Eventually.of_forall hΔ⟩

/-! ### The slab estimate -/

/-- The constant `8 dim E + 4` of the flat-slab estimate. -/
def slabConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  8 * finrank ℝ E + 4

omit [FiniteDimensional ℝ E] in
/-- `slabConst E` is nonnegative. -/
theorem slabConst_nonneg : 0 ≤ slabConst E := by
  unfold slabConst; positivity

/-- **Flat-slab boundary estimate.** Let `ν` be a unit vector, `D` open with
`closure D ∩ closedBall c R ⊆ {⟪· - c, ν⟫ ≥ -δ R}`, and `u` continuous on
`closure D ∩ closedBall c R`, harmonic in `D ∩ ball c R`, with `|u| ≤ M` there and `|u| ≤ δ M`
on `frontier D ∩ ball c R`. Then on `closure D ∩ ball c (R / 2)`,
`|u| ≤ slabConst E * (max ⟪· - c, ν⟫ 0 / R + δ) * M`. -/
theorem abs_le_of_slab_ball {ν : E} (hν : ‖ν‖ = 1) {c : E} {R : ℝ} (hR : 0 < R) {D : Set E}
    (hD : IsOpen D) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hout : ∀ x ∈ closure D ∩ closedBall c R, -(δ * R) ≤ ⟪x - c, ν⟫)
    {u : E → ℝ} {M : ℝ} (hu : ContinuousOn u (closure D ∩ closedBall c R))
    (hh : HarmonicOnNhd u (D ∩ ball c R))
    (hbd : ∀ x ∈ closure D ∩ closedBall c R, |u x| ≤ M)
    (hfr : ∀ x ∈ frontier D ∩ ball c R, |u x| ≤ δ * M) :
    ∀ x ∈ closure D ∩ ball c (R / 2),
      |u x| ≤ slabConst E * (max ⟪x - c, ν⟫ 0 / R + δ) * M := by
  intro x hx
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hν
  have : Nontrivial E := nontrivial_of_ne ν 0 hν0
  set d : ℝ := (finrank ℝ E : ℝ) with hd
  have hd1 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast finrank_pos
  have hxc : ‖x - c‖ < R / 2 := mem_ball_iff_norm.1 hx.2
  have hxR : x ∈ closure D ∩ closedBall c R :=
    ⟨hx.1, ball_subset_closedBall (ball_subset_ball (half_le_self hR.le) hx.2)⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbd x hxR)
  set s : ℝ := ⟪x - c, ν⟫ with hs
  set z : E := x - s • ν with hz
  have hsν : ‖s • ν‖ = |s| := by rw [norm_smul, hν, Real.norm_eq_abs, mul_one]
  have hsabs : |s| ≤ ‖x - c‖ := by
    simpa [hν] using abs_real_inner_le_norm (x - c) ν
  -- the foot point is in `ball c (R / 2)`
  have hzc : ‖z - c‖ < R / 2 := by
    have e1 : z - c = (x - c) - s • ν := by rw [hz]; abel
    have e2 : ‖z - c‖ ^ 2 = ‖x - c‖ ^ 2 - s ^ 2 := by
      rw [e1, norm_sub_sq_real, real_inner_smul_right, hsν, sq_abs, ← hs]; ring
    by_contra hcon
    push Not at hcon
    nlinarith [norm_nonneg (z - c), norm_nonneg (x - c), sq_nonneg s]
  have hballs : closedBall z (R / 2) ⊆ ball c R := by
    intro w hw
    rw [mem_closedBall_iff_norm] at hw
    rw [mem_ball_iff_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub w z c]
  -- the comparison domain
  set Ω : Set E := D ∩ ball z (R / 2) with hΩ
  have hΩo : IsOpen Ω := hD.inter isOpen_ball
  have hΩb : Bornology.IsBounded Ω := isBounded_ball.subset inter_subset_right
  have hclΩ : closure Ω ⊆ closure D ∩ closedBall z (R / 2) :=
    (closure_inter_subset_inter_closure _ _).trans
      (inter_subset_inter_right _ closure_ball_subset_closedBall)
  have hclΩ' : closure Ω ⊆ closure D ∩ closedBall c R := fun w hw ↦
    ⟨(hclΩ hw).1, ball_subset_closedBall (hballs (hclΩ hw).2)⟩
  have hΩD : Ω ⊆ D ∩ ball c R := fun w hw ↦ ⟨hw.1, hballs (ball_subset_closedBall hw.2)⟩
  set ψ : E → ℝ := slabBarrier ν c z R δ with hψ
  -- the barrier dominates `δ + 4 ‖· - z‖² / R²` on the closed region
  have hψlow : ∀ w ∈ closure D ∩ closedBall c R, δ + 4 * ‖w - z‖ ^ 2 / R ^ 2 ≤ ψ w := by
    intro w hw
    set τ : ℝ := ⟪w - c, ν⟫ / R with hτ
    have hwc : ‖w - c‖ ≤ R := mem_closedBall_iff_norm.1 hw.2
    have habs : |⟪w - c, ν⟫| ≤ R := by
      have := abs_real_inner_le_norm (w - c) ν
      rw [hν, mul_one] at this
      linarith
    have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one hR]; exact (abs_le.1 habs).2
    have hτm1 : -1 ≤ τ := by rw [hτ, le_div_iff₀ hR]; linarith [(abs_le.1 habs).1]
    have hτδ : -δ ≤ τ := by rw [hτ, le_div_iff₀ hR]; linarith [hout w hw]
    have hQ : 0 ≤ 8 * δ + 4 * τ - 4 * τ ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ τ + δ) (by linarith : 0 ≤ 1 - τ),
        mul_nonneg hδ0 (by linarith : 0 ≤ τ + 1)]
    have : ψ w = δ + 4 * ‖w - z‖ ^ 2 / R ^ 2 + d * (8 * δ + 4 * τ - 4 * τ ^ 2) := by
      simp only [hψ, slabBarrier, ← hd, ← hτ]; ring
    rw [this]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hQ]
  -- the boundary comparison on `frontier Ω`
  have hfrΩ : ∀ w ∈ frontier Ω, |u w| ≤ M * ψ w := by
    intro w hw
    rw [hΩo.frontier_eq] at hw
    obtain ⟨hwcl, hwΩ⟩ := hw
    have hwR := hclΩ' hwcl
    have hlow := hψlow w hwR
    by_cases hwz : w ∈ ball z (R / 2)
    · have hwD : w ∉ D := fun h ↦ hwΩ ⟨h, hwz⟩
      have hwfr : w ∈ frontier D := by rw [hD.frontier_eq]; exact ⟨hwR.1, hwD⟩
      have := hfr w ⟨hwfr, hballs (ball_subset_closedBall hwz)⟩
      nlinarith [mul_nonneg hM (by positivity : (0 : ℝ) ≤ 4 * ‖w - z‖ ^ 2 / R ^ 2)]
    · have hwz' : ‖w - z‖ = R / 2 := by
        have h1 := mem_closedBall_iff_norm.1 (hclΩ hwcl).2
        have h2 : ¬ ‖w - z‖ < R / 2 := by rwa [mem_ball_iff_norm] at hwz
        linarith [not_lt.1 h2]
      have h4 : 4 * ‖w - z‖ ^ 2 / R ^ 2 = 1 := by rw [hwz']; field_simp; ring
      rw [h4] at hlow
      have := hbd w hwR
      nlinarith [mul_nonneg hM hδ0]
  have hψh : HarmonicOnNhd (M • ψ) Ω :=
    (harmonicOnNhd_slabBarrier hν c z hR.ne' δ Ω).const_smul
  have hψc : ContinuousOn (M • ψ) (closure Ω) :=
    ((continuous_slabBarrier ν c z R δ).const_smul M).continuousOn
  have hcmp₁ := le_of_harmonic_boundary hΩo hΩb (hh.mono hΩD) hψh (hu.mono hclΩ') hψc
    (fun w hw ↦ (le_abs_self _).trans (hfrΩ w hw))
  have hcmp₂ := le_of_harmonic_boundary hΩo hΩb ((hh.mono hΩD).neg) hψh
    ((hu.mono hclΩ').neg) hψc (fun w hw ↦ (neg_le_abs _).trans (hfrΩ w hw))
  -- evaluate at `x`
  have hC : slabConst E = 8 * d + 4 := rfl
  have hm0 : 0 ≤ max s 0 / R := div_nonneg (le_max_right _ _) hR.le
  by_cases hxD : x ∈ D
  · have hxΩ : x ∈ closure Ω := by
      refine subset_closure ⟨hxD, ?_⟩
      rw [mem_ball_iff_norm, hz, sub_sub_cancel, hsν]
      linarith
    have hux : |u x| ≤ M * ψ x := abs_le.2
      ⟨by have := hcmp₂ x hxΩ; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this
          linarith,
       by simpa only [Pi.smul_apply, smul_eq_mul] using hcmp₁ x hxΩ⟩
    set σ : ℝ := s / R with hσ
    have hψx : ψ x = (1 + 8 * d) * δ + 4 * d * σ + 4 * (1 - d) * σ ^ 2 := by
      have hxz : ‖x - z‖ = |s| := by rw [hz, sub_sub_cancel, hsν]
      simp only [hψ, slabBarrier, ← hd, ← hs, hxz, hσ, sq_abs]
      field_simp
      ring
    have hσm : σ ≤ max s 0 / R := div_le_div_of_nonneg_right (le_max_left _ _) hR.le
    have hψb : ψ x ≤ slabConst E * (max s 0 / R + δ) := by
      rw [hψx, hC]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d - 1) (sq_nonneg σ),
        mul_le_mul_of_nonneg_left hσm (by linarith : (0 : ℝ) ≤ 4 * d),
        mul_nonneg (by linarith : (0 : ℝ) ≤ d) hm0]
    calc |u x| ≤ M * ψ x := hux
      _ ≤ M * (slabConst E * (max s 0 / R + δ)) := mul_le_mul_of_nonneg_left hψb hM
      _ = slabConst E * (max s 0 / R + δ) * M := by ring
  · have hxfr : x ∈ frontier D := by rw [hD.frontier_eq]; exact ⟨hx.1, hxD⟩
    have := hfr x ⟨hxfr, ball_subset_ball (half_le_self hR.le) hx.2⟩
    rw [hC]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 8 * d + 3) hδ0) hM,
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 8 * d + 4) hm0) hM]

/-- **Flat-slab boundary estimate, normalized** (`c = 0`, `R = 1`, `M = 1`). If `ν` is a unit
vector, `D` is open, `closure D ∩ closedBall 0 1 ⊆ {⟪·, ν⟫ ≥ -δ}`, and `u` is continuous on
`closure D ∩ closedBall 0 1`, harmonic in `D ∩ ball 0 1`, with `|u| ≤ 1` there and `|u| ≤ δ` on
`frontier D ∩ ball 0 1`, then `|u x| ≤ slabConst E * (max ⟪x, ν⟫ 0 + δ)` on
`closure D ∩ ball 0 (1 / 2)`. -/
theorem abs_le_of_slab {ν : E} (hν : ‖ν‖ = 1) {D : Set E} (hD : IsOpen D) {δ : ℝ}
    (hδ0 : 0 ≤ δ)
    (hout : ∀ x ∈ closure D ∩ closedBall (0 : E) 1, -δ ≤ ⟪x, ν⟫)
    {u : E → ℝ} (hu : ContinuousOn u (closure D ∩ closedBall 0 1))
    (hh : HarmonicOnNhd u (D ∩ ball 0 1))
    (hbd : ∀ x ∈ closure D ∩ closedBall (0 : E) 1, |u x| ≤ 1)
    (hfr : ∀ x ∈ frontier D ∩ ball (0 : E) 1, |u x| ≤ δ) :
    ∀ x ∈ closure D ∩ ball (0 : E) (1 / 2), |u x| ≤ slabConst E * (max ⟪x, ν⟫ 0 + δ) := by
  intro x hx
  have := abs_le_of_slab_ball hν (c := 0) one_pos hD hδ0
    (fun w hw ↦ by simpa using hout w hw) hu hh hbd (fun w hw ↦ by simpa using hfr w hw) x hx
  simpa using this

end BasicElliptic.Graph
